#!/usr/bin/env python3
"""Check this repository's proofs against the statements in formal-conjectures.

Usage: python3 scripts/check_upstream.py <formal-conjectures checkout>

The checkout must be at the commit named in upstream-check.json, with the upstream modules
listed there already built (`lake exe cache get && lake build <module>`). For each entry, the
proof module is copied to a temporary file, its imports of this repository's statement copies
are replaced by an import of the upstream file, and the lines in "append" are added: one
`example : type_of% @<upstream> := @<ours>` per statement and `#print axioms`. The copy is
compiled with `lake env lean` inside the checkout. Nothing in the checkout is modified.
"""
import json, os, re, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    fc = Path(sys.argv[1]).resolve()
    cfg = json.loads((ROOT / "upstream-check.json").read_text(encoding="utf-8"))
    head = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True,
                          text=True).stdout.strip()
    if head != cfg["commit"]:
        print(f"FAIL: formal-conjectures checkout is at {head or '?'}, expected {cfg['commit']}")
        return 1
    dirty = subprocess.run(["git", "-C", str(fc), "status", "--porcelain", "--untracked-files=no"],
                           capture_output=True, text=True).stdout.strip()
    if dirty:
        print("FAIL: tracked files in the formal-conjectures checkout are modified")
        return 1
    print(f"formal-conjectures {head}: clean")
    failures = 0
    for chk in cfg["checks"]:
        src = (ROOT / chk["file"]).read_text(encoding="utf-8")
        for imp in chk["drop_imports"]:
            line = f"public import {imp}\n"
            if line not in src:
                print(f"FAIL {chk['file']}: expected import line for {imp}")
                return 1
            src = src.replace(line, "")
        src = src.replace("module\n\n", "module\n\n" + "".join(
            f"public import {i}\n" for i in chk["add_imports"]), 1)
        for old, new in chk.get("replace", []):
            if old not in src:
                print(f"FAIL {chk['file']}: expected text {old!r}")
                return 1
            src = src.replace(old, new)
        src = src.rstrip() + "\n\n" + "\n".join(chk["append"]) + "\n"
        with tempfile.TemporaryDirectory() as td:
            f = Path(td) / "UpstreamCheck.lean"
            f.write_text(src, encoding="utf-8")
            r = subprocess.run(["lake", "env", "lean", str(f)], cwd=fc, capture_output=True,
                               text=True, timeout=1800)
        out = r.stdout + r.stderr
        errors = [l for l in out.splitlines() if ": error" in l or l.startswith("error")]
        axioms = re.findall(r"^'(.+)' depends on axioms: \[([^\]]*)\]", out, re.M)
        axioms += [(d, "") for d in
                   re.findall(r"^'(.+)' does not depend on any axioms", out, re.M)]
        bad_ax = [(d, a) for d, a in axioms
                  if not {x.strip() for x in a.split(",") if x.strip()} <= ALLOWED]
        no_ax = [d for d in chk["axioms_of"] if d not in {x for x, _ in axioms}]
        sorry = "declaration uses 'sorry'" in out or "declaration uses `sorry`" in out
        ok = r.returncode == 0 and not errors and not bad_ax and not no_ax and not sorry
        print(f"{'PASS' if ok else 'FAIL'} {chk['file']}: rc={r.returncode}")
        for d, a in axioms:
            print(f"  #print axioms {d}: [{a}]")
        for e in chk["append"]:
            if e.startswith("example"):
                print(f"  checked: {e}")
        if not ok:
            failures += 1
            print("\n".join(errors[:20]) or out[-3000:])
    print("UPSTREAM CHECK PASS" if failures == 0 else "UPSTREAM CHECK FAIL")
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
