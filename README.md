# Erdős Problem 216 in Lean: Horton sets and g(4) = 5


Lean 4 proofs of three statements of
[Erdős Problem 216](https://www.erdosproblems.com/216) as stated in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/ErdosProblems/216.lean)
(commit `f7c94ead`):

| formal-conjectures declaration | statement | proof here |
|---|---|---|
| `Erdos216.erdos_216` | `¬ ((∀ k ≥ 3, (cardSet k).Nonempty))` | `Erdos216.Horton.erdos_216_proof` (`Erdos216Lean/Horton.lean`) |
| `Erdos216.erdos_216.variants.horton` | `∀ n ≥ 7, cardSet n = ∅` | `Erdos216.Horton.erdos_216_variants_horton_proof` (`Erdos216Lean/Horton.lean`) |
| `Erdos216.erdos_216.variants.g4` | `(cardSet 4).Nonempty ∧ g 4 = 5` | `Erdos216.erdos_216_variants_g4_proof` (`Erdos216Lean/G4.lean`) |

`cardSet k` is the set of `N` such that every `N` points of `ℝ²`, no three collinear, contain an
empty convex `k`-gon, and `g k = sInf (cardSet k)`.

The Horton part follows Horton, *Sets with no empty convex 7-gons*, Canad. Math. Bull. 26 (1983)
482-484, in the exposition of Matoušek, *Lectures on Discrete Geometry*, §3.2. The `g(4) = 5`
part (observed by Erdős; the convex, non-empty version is Esther Klein's observation) is proved by
a kernel-checked finite check (`decide +kernel`) over orientation sign patterns of five points.

What this repository adds is narrow: proofs of all three statements exactly as merged in
formal-conjectures, at the pinned commit `f7c94ead`, in one package. Neither the results nor
their Lean proofs are new.

## Earlier Lean work

Our proofs were developed independently; we found afterwards that others had already
formalized these results in Lean. No code is shared.

- [CollinYuanjieRen/awards](https://github.com/CollinYuanjieRen/awards/tree/b8bb4f7803f921a7970abc880291ad9372111360/submissions/jsp-000198-smallk-cyr)
  (2026-09-16): `forces_empty_quadrilateral_iff` (`ForcesEmptyKGon 4 n ↔ 5 ≤ n`, i.e. h(4) = 5,
  in `EmptyPentagon/SmallHoles.lean`), submitted for the Justin Sun Prize problem JSP-000198,
  with its own definitions, not the formal-conjectures declaration; reused under MIT in
  [competemath/tengoku](https://github.com/competemath/tengoku) (2026-11-19).
- [IamMikeHelsel/lean-erdos-proofs](https://github.com/IamMikeHelsel/lean-erdos-proofs)
  (2026-10-18): Horton's theorem, `erdos_216.variants.horton`, and `erdos_216` in the wording of
  formal-conjectures PR #6775 before it was merged (`… ↔ False` rather than `¬ …`).
- [star7js/erdos-lean](https://github.com/star7js/erdos-lean) (2026-11-21): Horton's theorem
  and the `cardSet` forms of `erdos_216` and `erdos_216.variants.horton`.
- [WSGMReallyAi/lean-small-problems](https://github.com/WSGMReallyAi/lean-small-problems)
  (2026-11-30; also `WSGMReallyAi/erdos-216-horton`): Horton's theorem, `cardSet_eq_empty` and
  `erdos_216`.
- [GurdjieffTrader/lean-aportes](https://github.com/GurdjieffTrader/lean-aportes) (2026-12-18)
  and [TomaszHoogendijk/lean-proofs](https://github.com/TomaszHoogendijk/lean-proofs)
  (2026-12-19): `erdos_216.variants.g4`.
- [EmptyHexagonLean](https://github.com/bsubercaseaux/EmptyHexagonLean) (Subercaseaux et al.,
  ITP 2024): the empty hexagon number h(6) = 30, with the CNF unsatisfiability checked outside
  the Lean kernel; its own definitions, not those of formal-conjectures.

Dates are the first public commit of the relevant proof.

## Layout

- `Challenge.lean`: definitions copied verbatim from formal-conjectures and the three
  statements (with `sorry`).
- `Solution.lean`: the same three statements, proved.
- `Erdos216Lean/Defs.lean`: the same definitions as `Challenge.lean`;
  `Erdos216Lean/FCApi.lean`: one lemma copied from formal-conjectures;
  `Erdos216Lean/G4.lean`, `Erdos216Lean/Horton.lean`: the proofs.
- `comparator.json`, `formalization.yaml`, `upstream-check.json`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statements
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.ErdosProblems.«216»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles each proof module inside the formal-conjectures checkout with this
repository's statement copies replaced by the upstream file, and checks
`example : type_of% @<upstream declaration> := @<our proof>` and `#print axioms`.

## Verification output

See `VERIFICATION.md` (axioms: `propext`, `Classical.choice`, `Quot.sound` only).

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of
the statements with formal-conjectures was checked mechanically; Jingze Liu reviewed the proof
repository and the verification results but did not audit the statements line by line by hand,
and is responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions and statements are from formal-conjectures
(Apache-2.0, The Formal Conjectures Authors).

To submit to Palomar, use the [submission form](https://submit.palomar-registry.org/).
