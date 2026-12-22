# Verification output (2026-12-22, WSL2, Lean v4.36.0, Mathlib v4.36.0)

Commands from README.md, run on this repository's tree; formal-conjectures checkout at
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a`.

```text
$ python3 scripts/check-lean-sources.py
$ wc -l (all .lean files)
    6 ./Erdos216Lean.lean
   28 ./Erdos216Lean/FCApi.lean
   28 ./Solution.lean
   99 ./Erdos216Lean/Defs.lean
  124 ./Challenge.lean
  515 ./Erdos216Lean/G4.lean
 1074 ./Erdos216Lean/Horton.lean
 1874 total
$ formalization.yaml against the formalization.yaml v0.4 JSON schema
schema errors: 0
$ lake build
warning: Challenge.lean:112:8: declaration uses `sorry`
warning: Challenge.lean:117:8: declaration uses `sorry`
warning: Challenge.lean:121:8: declaration uses `sorry`
Build completed successfully (18266 jobs).
$ ./scripts/verify-comparator.sh
con-ron kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
exit 0
$ python3 scripts/check_upstream.py <formal-conjectures>
formal-conjectures f7c94ead8e854bbbda427bf4d1238d3a6074a66a: clean
PASS Erdos216Lean/G4.lean: rc=0
  #print axioms Erdos216.erdos_216_variants_g4_proof: [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos216.erdos_216.variants.g4 := @Erdos216.erdos_216_variants_g4_proof
PASS Erdos216Lean/Horton.lean: rc=0
  #print axioms Erdos216.Horton.erdos_216_variants_horton_proof: [propext, Classical.choice, Quot.sound]
  #print axioms Erdos216.Horton.erdos_216_proof: [propext, Classical.choice, Quot.sound]
  checked: example : type_of% @Erdos216.erdos_216.variants.horton := @Erdos216.Horton.erdos_216_variants_horton_proof
  checked: example : type_of% @Erdos216.erdos_216 := @Erdos216.Horton.erdos_216_proof
UPSTREAM CHECK PASS
```
