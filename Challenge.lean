/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Erdős Problem 216: statements

The definitions below are verbatim copies of the formal-conjectures definitions used by
`FormalConjectures/ErdosProblems/216.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`, and the three
theorem statements are verbatim copies of `erdos_216`, `erdos_216.variants.horton` and
`erdos_216.variants.g4` there. Reference: <https://www.erdosproblems.com/216>.
-/

@[expose] public section

/-! ## Definitions

Copied verbatim from google-deepmind/formal-conjectures at commit
`f7c94ead8e854bbbda427bf4d1238d3a6074a66a` (Apache-2.0, Copyright 2025-2026 The Formal
Conjectures Authors): `Set.Triplewise` from `FormalConjecturesForMathlib/Data/Set/Triplewise.lean`;
the `ℝ²` notation, the two instances, `NonTrilinear`, `ConvexIndep` and `HasEmptyConvexNGon` from
`FormalConjecturesForMathlib/Geometry/2d.lean`; `cardSet` and `g` from
`FormalConjectures/ErdosProblems/216.lean`. Only declarations needed by the statements are kept.
-/

namespace Set

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry Finset

/-- Oriented angles make sense in 2d.

Note: this can't blindly be added to mathlib as it creates an "instance diamond"
with an instance for modules satisfying `is_empty`. -/
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

/-- Two dimensional euclidean space is two-dimensional. -/
instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

open scoped EuclideanGeometry

open scoped Real

namespace EuclideanGeometry

variable {V P : Type*} {n : ℕ}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

variable [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)] {p : Fin n → P}

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `ConvexIndep S` means that `S` consists of extremal points of its convex hull,
i.e., the point set encloses a convex shape.
Also known as a "convex-independent set". -/
def ConvexIndep (S : Set ℝ²) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ (S \ {a})

/-- The set `P` contains an empty convex `n`-gon: `n` points of `P` in convex position
whose convex hull has no point of `P` in its interior. -/
def HasEmptyConvexNGon (n : ℕ) (P : Set ℝ²) : Prop :=
  ∃ S : Finset ℝ², S.card = n ∧ ↑S ⊆ P ∧ ConvexIndep (S : Set ℝ²) ∧
    ∀ p ∈ P, p ∉ interior (convexHull ℝ (S : Set ℝ²))

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos216

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain an empty convex $k$-gon. -/
def cardSet (k : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
    HasEmptyConvexNGon k pts }

/-- The function $g(k)$ specified in `erdos_216`, when the infimum is taken in `ℕ`.
This is a genuine Ramsey number only when `cardSet k` is nonempty; otherwise
`g k = 0` by the convention `sInf ∅ = 0`. -/
noncomputable def g (k : ℕ) : ℕ :=
  sInf (cardSet k)

end Erdos216

namespace Erdos216

/--
Let $g(k)$ be the smallest integer (if any such exists) such that any $g(k)$ points in
$\mathbb{R}^2$ contains an empty convex $k$-gon (i.e. with no point in the interior).
Does $g(k)$ exist? The answer is no for $k \ge 7$ (Horton 1983), so not every $g(k)$ exists.
Statement copied from formal-conjectures `FormalConjectures/ErdosProblems/216.lean` (`erdos_216`).
-/
theorem erdos_216 : ¬ ((∀ k ≥ 3, (cardSet k).Nonempty)) := by
  sorry

/-- Horton [Ho83]: for $n \ge 7$ no $N$ forces an empty convex $n$-gon among $N$ points in
general position (`erdos_216.variants.horton` in formal-conjectures). -/
theorem erdos_216.variants.horton : ∀ n ≥ 7, cardSet n = ∅ := by
  sorry

/-- Esther Klein / Erdős: $g(4) = 5$ (`erdos_216.variants.g4` in formal-conjectures). -/
theorem erdos_216.variants.g4 : (cardSet 4).Nonempty ∧ g 4 = 5 := by
  sorry

end Erdos216
