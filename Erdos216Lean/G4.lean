/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos216Lean.Defs
public import Erdos216Lean.FCApi

/-!
A proof of `Erdos216.erdos_216.variants.g4` (`g 4 = 5`).

Part 1 (namespace `Erdos216.Klein`) is Esther Klein's lemma `5 ∈ cardSet 4`. Part 2 is the lower bound
(`N < 5 → N ∉ cardSet 4`) and the assembly.

Method: an orientation determinant `det3`, two separation lemmas (a point strictly beyond a line
is outside the hull, a point on a supporting line is not interior), a criterion turning four
sign conditions into an empty convex quadrilateral, and a finite check over all sign patterns of
five labelled points that satisfy the three-term Grassmann-Plücker relations.
-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.Klein

/-- A point of `ℝ²` from its coordinates. -/
noncomputable abbrev pt (x y : ℝ) : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Twice the signed area of the triangle `p q r`. -/
noncomputable def det3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)

@[simp] lemma det3_self_first (p q : ℝ²) : det3 p q p = 0 := by unfold det3; ring
@[simp] lemma det3_self_second (p q : ℝ²) : det3 p q q = 0 := by unfold det3; ring
lemma det3_swap12 (p q r : ℝ²) : det3 q p r = -det3 p q r := by unfold det3; ring
lemma det3_swap23 (p q r : ℝ²) : det3 p r q = -det3 p q r := by unfold det3; ring

lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simpa

lemma collinear_of_det3_eq_zero {p q r : ℝ²} (h : det3 p q r = 0) :
    Collinear ℝ ({p, q, r} : Set ℝ²) := by
  by_cases hpq : p = q
  · subst hpq; simp [collinear_pair]
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  refine ⟨q -ᵥ p, ?_⟩
  have hne : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hpq (ext2 (by linarith [hc.1]) (by linarith [hc.2]))
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx | hx <;> rw [hx]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · unfold det3 at h
    rcases hne with h0 | h1
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ext2 ?_ ?_⟩
      · simp; field_simp; ring
      · simp; field_simp; linear_combination h
    · refine ⟨(r 1 - p 1) / (q 1 - p 1), ext2 ?_ ?_⟩
      · simp; field_simp; linear_combination -h
      · simp; field_simp; ring

lemma det3_ne_zero {p q r : ℝ²} (h : ¬ Collinear ℝ ({p, q, r} : Set ℝ²)) : det3 p q r ≠ 0 :=
  fun h0 => h (collinear_of_det3_eq_zero h0)

lemma convex_det3_ge (p q : ℝ²) (c k : ℝ) : Convex ℝ {x | k ≤ det3 p q x * c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have e : det3 p q (a • x + b • y) = a * det3 p q x + b * det3 p q y := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  calc k = a * k + b * k := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (det3 p q x * c) + b * (det3 p q y * c) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

/-- A point strictly on the other side of a line from `T` is outside the hull of `T`. -/
lemma not_mem_hull_of_sep {T : Set ℝ²} {a p q : ℝ²} {c : ℝ}
    (hT : ∀ t ∈ T, 0 ≤ det3 p q t * c) (ha : det3 p q a * c < 0) : a ∉ convexHull ℝ T :=
  fun h => absurd (convexHull_min (t := {x | 0 ≤ det3 p q x * c}) (fun t ht => hT t ht)
    (convex_det3_ge p q c 0) h) (not_le.mpr ha)

/-- A point on a supporting line of `S` is not in the interior of the hull of `S`. -/
lemma not_mem_interior_hull {S : Set ℝ²} {a p q : ℝ²} {c : ℝ} (hpq : p ≠ q) (hc : c ≠ 0)
    (hS : ∀ s ∈ S, det3 p q a * c ≤ det3 p q s * c) : a ∉ interior (convexHull ℝ S) := by
  intro ha
  have hsub : convexHull ℝ S ⊆ {x | det3 p q a * c ≤ det3 p q x * c} :=
    convexHull_min (fun s hs => hS s hs) (convex_det3_ge p q c _)
  have hn : {x | det3 p q a * c ≤ det3 p q x * c} ∈ 𝓝 a :=
    mem_interior_iff_mem_nhds.mp (interior_mono hsub ha)
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ², n = pt (c * (q 1 - p 1)) (-(c * (q 0 - p 0))) := ⟨_, rfl⟩
  have hcont : Continuous (fun t : ℝ => a + t • n) := by fun_prop
  have hpre := hcont.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have key := hball ht
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at key
  have hN : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    have h1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]
    exact hpq (ext2 (by linarith) (by linarith))
  have hexp : det3 p q (a + (ε / 2) • n) * c =
      det3 p q a * c - ε / 2 * c ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    simp only [det3, hn_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have : 0 < ε / 2 * c ^ 2 * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) :=
    mul_pos (mul_pos (by linarith) hc2) hN
  linarith

/-- If `a` and `b` lie strictly on opposite sides of the line `pq`, then `a` is outside the
triangle `p q b`, and `a` is not interior to the hull of `{a, p, q, b}`. -/
lemma vtx (a p q b : ℝ²) (hpq : p ≠ q) (h : det3 p q a * det3 p q b < 0) :
    a ∉ convexHull ℝ ({p, q, b} : Set ℝ²) ∧
      a ∉ interior (convexHull ℝ ({a, p, q, b} : Set ℝ²)) := by
  have hc : det3 p q b ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact lt_irrefl _ h
  constructor
  · refine not_mem_hull_of_sep (p := p) (q := q) (c := det3 p q b) ?_ h
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · simp
    · simp
    · exact mul_self_nonneg _
  · refine not_mem_interior_hull (p := p) (q := q) (c := det3 p q b) hpq hc ?_
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact le_rfl
    · simp; linarith
    · simp; linarith
    · linarith [mul_self_nonneg (det3 p q t)]

/-- Four sign conditions give an empty convex quadrilateral `u v w z` (in cyclic order) when
every point of `P` other than these four is `e`. -/
theorem quad_good {P : Set ℝ²} {u v w z e : ℝ²}
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) (hz : z ∈ P)
    (hP : ∀ x ∈ P, x = u ∨ x = v ∨ x = w ∨ x = z ∨ x = e)
    (h1 : det3 v z u * det3 v z w < 0) (h2 : det3 u w v * det3 u w z < 0)
    (h3 : det3 u v e * det3 u v w < 0) (h4 : 0 < det3 u v w * det3 u v z) :
    HasEmptyConvexNGon 4 P := by
  classical
  refine ⟨{u, v, w, z}, ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem, huv, huw, huz, hvw, hvz, hwz]
  · intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro a ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha ⊢
    rcases ha with h | h | h | h <;> rw [h] <;> intro hm
    · refine (vtx u v z w hvz h1).1 (convexHull_mono ?_ hm)
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx v u w z huw h2).1 (convexHull_mono ?_ hm)
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx w v z u hvz (by rw [mul_comm]; exact h1)).1 (convexHull_mono ?_ hm)
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx z u w v huw (by rw [mul_comm]; exact h2)).1 (convexHull_mono ?_ hm)
      intro t ht
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rcases hP x hx with h | h | h | h | h <;> rw [h] <;> intro hm
    · refine (vtx u v z w hvz h1).2 (interior_mono (convexHull_mono ?_) hm)
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx v u w z huw h2).2 (interior_mono (convexHull_mono ?_) hm)
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx w v z u hvz (by rw [mul_comm]; exact h1)).2
        (interior_mono (convexHull_mono ?_) hm)
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine (vtx z u w v huw (by rw [mul_comm]; exact h2)).2
        (interior_mono (convexHull_mono ?_) hm)
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
      tauto
    · refine not_mem_hull_of_sep (p := u) (q := v) (c := det3 u v w) ?_ h3 (interior_subset hm)
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact mul_self_nonneg _
      · linarith [mul_comm (det3 u v w) (det3 u v t)]

/- ### Sign patterns -/

/-- Position of the sorted triple `i < j < k` of `Fin 5` among the ten triples. -/
def idx (i j k : Fin 5) : Fin 10 :=
  ⟨(k.val * (k.val - 1) * (k.val - 2) / 6 + j.val * (j.val - 1) / 2 + i.val) % 10,
    Nat.mod_lt _ (by norm_num)⟩

/-- The orientation of an ordered triple, read off the orientations `b` of the sorted triples. -/
def triB (b : Fin 10 → Bool) (i j k : Fin 5) : Bool :=
  if i < j then
    (if j < k then b (idx i j k) else if i < k then !b (idx i k j) else b (idx k i j))
  else
    (if i < k then !b (idx j i k) else if j < k then b (idx j k i) else !b (idx k j i))

/-- The vector of sorted-triple orientations of a ternary Boolean function. -/
abbrev bvOf (s : Fin 5 → Fin 5 → Fin 5 → Bool) : Fin 10 → Bool :=
  ![s 0 1 2, s 0 1 3, s 0 2 3, s 1 2 3, s 0 1 4, s 0 2 4, s 1 2 4, s 0 3 4, s 1 3 4, s 2 3 4]

lemma bvOf_idx (s : Fin 5 → Fin 5 → Fin 5 → Bool) (a b c : Fin 5) (h1 : a < b) (h2 : b < c) :
    bvOf s (idx a b c) = s a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h1 h2 <;> rfl

lemma triB_bvOf (s : Fin 5 → Fin 5 → Fin 5 → Bool)
    (h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k)
    (h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k)
    (i j k : Fin 5) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triB (bvOf s) i j k = s i j k := by
  unfold triB
  by_cases a : i < j
  · rw [ite_eq_left a]
    by_cases b : j < k
    · rw [ite_eq_left b, bvOf_idx s i j k a b]
    · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
      rw [ite_eq_right b]
      by_cases c : i < k
      · rw [ite_eq_left c, bvOf_idx s i k j c kj, h23 i j k hij hjk hik, Bool.not_not]
      · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
        rw [ite_eq_right c, bvOf_idx s k i j ki a, h12 i k j hik (Ne.symm hjk) hij,
          h23 i j k hij hjk hik, Bool.not_not]
  · have ji : j < i := lt_of_le_of_ne (not_lt.mp a) (Ne.symm hij)
    rw [ite_eq_right a]
    by_cases c : i < k
    · rw [ite_eq_left c, bvOf_idx s j i k ji c, h12 i j k hij hjk hik, Bool.not_not]
    · have ki : k < i := lt_of_le_of_ne (not_lt.mp c) (Ne.symm hik)
      rw [ite_eq_right c]
      by_cases b : j < k
      · rw [ite_eq_left b, bvOf_idx s j k i b ki, h23 j i k (Ne.symm hij) hik hjk,
          h12 i j k hij hjk hik, Bool.not_not]
      · have kj : k < j := lt_of_le_of_ne (not_lt.mp b) (Ne.symm hjk)
        rw [ite_eq_right b, bvOf_idx s k j i kj ji, h12 j k i hjk (Ne.symm hik) (Ne.symm hij),
          h23 j i k (Ne.symm hij) hik hjk, h12 i j k hij hjk hik]
        simp

/-- Sign form of the relation `[xab][xcd] - [xac][xbd] + [xad][xbc] = 0`. -/
def gpc (A B C D E F : Bool) : Bool :=
  !((A == B) && !(C == D) && (E == F)) && !(!(A == B) && (C == D) && !(E == F))

/-- All five three-term Grassmann-Plücker sign conditions. -/
def GPb (b : Fin 10 → Bool) : Bool :=
  gpc (triB b 0 1 2) (triB b 0 3 4) (triB b 0 1 3) (triB b 0 2 4) (triB b 0 1 4) (triB b 0 2 3) &&
  gpc (triB b 1 0 2) (triB b 1 3 4) (triB b 1 0 3) (triB b 1 2 4) (triB b 1 0 4) (triB b 1 2 3) &&
  gpc (triB b 2 0 1) (triB b 2 3 4) (triB b 2 0 3) (triB b 2 1 4) (triB b 2 0 4) (triB b 2 1 3) &&
  gpc (triB b 3 0 1) (triB b 3 2 4) (triB b 3 0 2) (triB b 3 1 4) (triB b 3 0 4) (triB b 3 1 2) &&
  gpc (triB b 4 0 1) (triB b 4 2 3) (triB b 4 0 2) (triB b 4 1 3) (triB b 4 0 3) (triB b 4 1 2)

/-- `u v w z` is a convex quadrilateral in cyclic order and `e` lies beyond its edge `uv`. -/
def condB (b : Fin 10 → Bool) (u v w z e : Fin 5) : Bool :=
  (triB b v z u != triB b v z w) && (triB b u w v != triB b u w z) &&
    (triB b u v e != triB b u v w) && (triB b u v w == triB b u v z)

/-- Thirty labellings that cover every sign pattern (found by a greedy search). -/
def perms : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 2, 4), (0, 1, 3, 4, 2), (0, 1, 4, 2, 3),
   (0, 1, 4, 3, 2), (2, 3, 0, 4, 1), (2, 3, 1, 4, 0), (2, 3, 4, 0, 1), (2, 3, 4, 1, 0),
   (2, 4, 3, 0, 1), (2, 4, 3, 1, 0), (0, 2, 1, 3, 4), (0, 2, 1, 4, 3), (0, 3, 1, 4, 2),
   (2, 3, 0, 1, 4), (2, 3, 1, 0, 4), (0, 4, 2, 3, 1), (0, 4, 3, 2, 1), (2, 4, 0, 1, 3),
   (3, 4, 0, 1, 2), (0, 2, 4, 1, 3), (0, 2, 4, 3, 1), (0, 3, 1, 2, 4), (0, 3, 4, 1, 2),
   (0, 4, 1, 2, 3), (0, 4, 1, 3, 2), (1, 2, 3, 4, 0), (1, 2, 4, 3, 0), (1, 3, 2, 4, 0)]

def Goodb (b : Fin 10 → Bool) : Bool :=
  perms.any fun π => condB b π.1 π.2.1 π.2.2.1 π.2.2.2.1 π.2.2.2.2

lemma perms_spec : ∀ π ∈ perms,
    (π.1 ≠ π.2.1 ∧ π.1 ≠ π.2.2.1 ∧ π.1 ≠ π.2.2.2.1 ∧ π.1 ≠ π.2.2.2.2 ∧
      π.2.1 ≠ π.2.2.1 ∧ π.2.1 ≠ π.2.2.2.1 ∧ π.2.1 ≠ π.2.2.2.2 ∧
      π.2.2.1 ≠ π.2.2.2.1 ∧ π.2.2.1 ≠ π.2.2.2.2 ∧ π.2.2.2.1 ≠ π.2.2.2.2) ∧
    ∀ i : Fin 5, i = π.1 ∨ i = π.2.1 ∨ i = π.2.2.1 ∨ i = π.2.2.2.1 ∨ i = π.2.2.2.2 := by
  decide

/-- The finite check: every sign pattern obeying the Grassmann-Plücker conditions has a good
labelling. -/
theorem check : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    GPb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true →
      Goodb ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] = true := by
  decide +kernel

/- ### From real points to sign patterns -/

lemma neg_dec {x : ℝ} (hx : x ≠ 0) : decide (0 < -x) = !decide (0 < x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : 0 < -x := by linarith
    simp [h1, (lt_asymm h)]
  · have h1 : ¬ 0 < -x := by linarith
    simp [h1, h]

lemma beq_dec {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0) :
    (decide (0 < α) == decide (0 < β)) = decide (0 < α * β) := by
  rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb
  · simp [(lt_asymm ha), (lt_asymm hb), mul_pos_of_neg_of_neg ha hb]
  · simp [(lt_asymm ha), hb, (lt_asymm (mul_neg_of_neg_of_pos ha hb))]
  · simp [ha, (lt_asymm hb), (lt_asymm (mul_neg_of_pos_of_neg ha hb))]
  · simp [ha, hb, mul_pos ha hb]

lemma bne_real {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0)
    (h : (decide (0 < α) != decide (0 < β)) = true) : α * β < 0 := by
  rcases lt_or_gt_of_ne h1 with ha | ha <;> rcases lt_or_gt_of_ne h2 with hb | hb <;>
    simp [ha, hb, (lt_asymm ha), (lt_asymm hb)] at h <;> nlinarith

lemma beq_real {α β : ℝ} (h1 : α ≠ 0) (h2 : β ≠ 0)
    (h : (decide (0 < α) == decide (0 < β)) = true) : 0 < α * β := by
  rw [beq_dec h1 h2] at h
  simpa using h

lemma gp_real (x a b c d : ℝ²) (h1 : det3 x a b ≠ 0) (h2 : det3 x c d ≠ 0)
    (h3 : det3 x a c ≠ 0) (h4 : det3 x b d ≠ 0) (h5 : det3 x a d ≠ 0) (h6 : det3 x b c ≠ 0) :
    gpc (decide (0 < det3 x a b)) (decide (0 < det3 x c d)) (decide (0 < det3 x a c))
      (decide (0 < det3 x b d)) (decide (0 < det3 x a d)) (decide (0 < det3 x b c)) = true := by
  have hid : det3 x a b * det3 x c d - det3 x a c * det3 x b d + det3 x a d * det3 x b c = 0 := by
    unfold det3; ring
  unfold gpc
  rw [beq_dec h1 h2, beq_dec h3 h4, beq_dec h5 h6]
  by_cases hp : 0 < det3 x a b * det3 x c d <;> by_cases hq : 0 < det3 x a c * det3 x b d <;>
    by_cases hr : 0 < det3 x a d * det3 x b c <;> simp [hp, hq, hr]
  · linarith
  · have : det3 x a b * det3 x c d ≠ 0 := mul_ne_zero h1 h2
    have : det3 x a c * det3 x b d ≠ 0 := mul_ne_zero h3 h4
    have : det3 x a d * det3 x b c ≠ 0 := mul_ne_zero h5 h6
    have hp' : det3 x a b * det3 x c d < 0 := lt_of_le_of_ne (not_lt.mp hp) ‹_›
    have hr' : det3 x a d * det3 x b c < 0 := lt_of_le_of_ne (not_lt.mp hr) ‹_›
    linarith

/-- Esther Klein: five points in general position contain an empty convex quadrilateral. -/
theorem five_mem : 5 ∈ cardSet 4 := by
  classical
  intro pts hcard hnt
  let p : Fin 5 → ℝ² := fun i => (pts.equivFin.symm (Fin.cast hcard.symm i) : ℝ²)
  have hpmem : ∀ i, p i ∈ pts := fun i => (pts.equivFin.symm _).2
  have hinj : Function.Injective p := by
    intro i j h
    exact Fin.cast_injective _ (pts.equivFin.symm.injective (Subtype.ext h))
  have hcov : ∀ x ∈ pts, ∃ i, p i = x := by
    intro x hx
    refine ⟨Fin.cast hcard (pts.equivFin ⟨x, hx⟩), ?_⟩
    simp [p]
  have hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk hik
    exact det3_ne_zero (hnt (hpmem i) (hpmem j) (hpmem k) (hinj.ne hij) (hinj.ne hjk)
      (hinj.ne hik))
  let s : Fin 5 → Fin 5 → Fin 5 → Bool := fun i j k => decide (0 < det3 (p i) (p j) (p k))
  have h12 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s j i k = !s i j k := by
    intro i j k hij hjk hik
    simp only [s]
    rw [det3_swap12]
    exact neg_dec (hD i j k hij hjk hik)
  have h23 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k j = !s i j k := by
    intro i j k hij hjk hik
    simp only [s]
    rw [det3_swap23]
    exact neg_dec (hD i j k hij hjk hik)
  have hlink := triB_bvOf s h12 h23
  have hGP : GPb (bvOf s) = true := by
    simp (disch := decide) only [GPb, hlink]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact gp_real _ _ _ _ _ (hD _ _ _ (by decide) (by decide) (by decide))
        (hD _ _ _ (by decide) (by decide) (by decide)) (hD _ _ _ (by decide) (by decide) (by decide))
        (hD _ _ _ (by decide) (by decide) (by decide)) (hD _ _ _ (by decide) (by decide) (by decide))
        (hD _ _ _ (by decide) (by decide) (by decide))
  have hG := check _ _ _ _ _ _ _ _ _ _ hGP
  unfold Goodb at hG
  obtain ⟨⟨u, v, w, z, e⟩, hmem, hc⟩ := List.any_eq_true.mp hG
  obtain ⟨⟨huv, huw, huz, hue, hvw, hvz, hve, hwz, hwe, hze⟩, hall⟩ := perms_spec _ hmem
  dsimp only at huv huw huz hue hvw hvz hve hwz hwe hze hall hc
  simp (disch := first | assumption | exact Ne.symm (by assumption)) only [condB, hlink] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have nz : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → det3 (p i) (p j) (p k) ≠ 0 := hD
  refine quad_good (P := (pts : Set ℝ²)) (e := p e) (hinj.ne huv) (hinj.ne huw) (hinj.ne huz)
    (hinj.ne hvw) (hinj.ne hvz) (hinj.ne hwz) (hpmem u) (hpmem v) (hpmem w) (hpmem z) ?_
    (bne_real (nz _ _ _ hvz (Ne.symm huz) (Ne.symm huv)) (nz _ _ _ hvz hwz.symm hvw) c1)
    (bne_real (nz _ _ _ huw (Ne.symm hvw) huv) (nz _ _ _ huw hwz huz) c2)
    (bne_real (nz _ _ _ huv hve hue) (nz _ _ _ huv hvw huw) c3)
    (beq_real (nz _ _ _ huv hvw huw) (nz _ _ _ huv hvz huz) c4)
  intro x hx
  obtain ⟨i, rfl⟩ := hcov x (by exact_mod_cast hx)
  rcases hall i with rfl | rfl | rfl | rfl | rfl <;> simp

end Erdos216.Klein

/- ### Lower bound and assembly -/

namespace Erdos216

/-- A point of `ℝ²` from its coordinates. -/
private noncomputable abbrev pt (x y : ℝ) : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

private lemma pt_ne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) : pt a b ≠ pt c d := by
  intro e
  have h0 := congrArg (fun p : ℝ² => p 0) e
  have h1 := congrArg (fun p : ℝ² => p 1) e
  simp at h0 h1
  tauto

/-- Three points with a nonzero determinant are not collinear. -/
private lemma not_collinear_pt {a b c d e f : ℝ}
    (h : (c - a) * (f - b) - (e - a) * (d - b) ≠ 0) :
    ¬ Collinear ℝ ({pt a b, pt c d, pt e f} : Set ℝ²) := by
  rw [collinear_iff_of_mem (p₀ := pt a b) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (pt c d) (by simp)
  obtain ⟨s, hs⟩ := hv (pt e f) (by simp)
  have h1 := congrArg (fun p : ℝ² => p 0) hr
  have h2 := congrArg (fun p : ℝ² => p 1) hr
  have h3 := congrArg (fun p : ℝ² => p 0) hs
  have h4 := congrArg (fun p : ℝ² => p 1) hs
  simp at h1 h2 h3 h4
  apply h
  rw [h1, h2, h3, h4]
  ring

private noncomputable def P4 : Finset ℝ² := {pt 0 0, pt 4 0, pt 0 4, pt 1 1}

private lemma P4_card : P4.card = 4 := by
  have h12 : pt 0 0 ≠ pt 4 0 := pt_ne (by norm_num)
  have h13 : pt 0 0 ≠ pt 0 4 := pt_ne (by norm_num)
  have h14 : pt 0 0 ≠ pt 1 1 := pt_ne (by norm_num)
  have h23 : pt 4 0 ≠ pt 0 4 := pt_ne (by norm_num)
  have h24 : pt 4 0 ≠ pt 1 1 := pt_ne (by norm_num)
  have h34 : pt 0 4 ≠ pt 1 1 := pt_ne (by norm_num)
  simp [P4, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]

private lemma P4_nonTrilinear : NonTrilinear (P4 : Set ℝ²) := by
  have k1 : ¬ Collinear ℝ ({pt 0 0, pt 4 0, pt 0 4} : Set ℝ²) := not_collinear_pt (by norm_num)
  have k2 : ¬ Collinear ℝ ({pt 0 0, pt 4 0, pt 1 1} : Set ℝ²) := not_collinear_pt (by norm_num)
  have k3 : ¬ Collinear ℝ ({pt 0 0, pt 0 4, pt 1 1} : Set ℝ²) := not_collinear_pt (by norm_num)
  have k4 : ¬ Collinear ℝ ({pt 4 0, pt 0 4, pt 1 1} : Set ℝ²) := not_collinear_pt (by norm_num)
  intro x hx y hy z hz hxy hyz hxz
  simp only [P4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | (first | exact k1 | exact k2 | exact k3 | exact k4)
    | (rw [Set.insert_comm]; first | exact k1 | exact k2 | exact k3 | exact k4)
    | (rw [Set.pair_comm]; first | exact k1 | exact k2 | exact k3 | exact k4)
    | (rw [Set.insert_comm, Set.pair_comm]; first | exact k1 | exact k2 | exact k3 | exact k4)
    | (rw [Set.pair_comm, Set.insert_comm]; first | exact k1 | exact k2 | exact k3 | exact k4)
    | (rw [Set.insert_comm, Set.pair_comm, Set.insert_comm]
       first | exact k1 | exact k2 | exact k3 | exact k4)

/-- The interior point `(1,1)` lies in the convex hull of the triangle. -/
private lemma P4_not_convexIndep : ¬ ConvexIndep (P4 : Set ℝ²) := by
  intro h
  apply h (pt 1 1) (by simp [P4])
  set s := (P4 : Set ℝ²) \ {pt 1 1}
  have hc := convex_convexHull ℝ s
  have hA : pt 0 0 ∈ convexHull ℝ s :=
    subset_convexHull ℝ s ⟨by simp [P4], by simp⟩
  have hB : pt 4 0 ∈ convexHull ℝ s :=
    subset_convexHull ℝ s ⟨by simp [P4], by simp⟩
  have hC : pt 0 4 ∈ convexHull ℝ s :=
    subset_convexHull ℝ s ⟨by simp [P4], by simp⟩
  have hM : pt 2 2 ∈ convexHull ℝ s := by
    have := hc hB hC (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    ext i; fin_cases i <;> simp <;> norm_num
  have := hc hA hM (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert this using 1
  ext i; fin_cases i <;> simp

/-- No `N < 5` belongs to `cardSet 4`. -/
theorem not_mem_cardSet_four_of_lt_five {N : ℕ} (hN : N < 5) : N ∉ cardSet 4 := by
  intro hmem
  obtain ⟨T, hTP, hT⟩ := Finset.exists_subset_card_eq (s := P4) (n := N) (by rw [P4_card]; omega)
  have hnt : NonTrilinear (T : Set ℝ²) := P4_nonTrilinear.mono (by exact_mod_cast hTP)
  obtain ⟨S, hS, hST, hSc, -⟩ := hmem T hT hnt
  have hST' : S ⊆ T := by exact_mod_cast hST
  have hSP : S = P4 := Finset.eq_of_subset_of_card_le (hST'.trans hTP) (by rw [P4_card, hS])
  exact P4_not_convexIndep (hSP ▸ hSc)

/-- `erdos_216.variants.g4` reduces to `5 ∈ cardSet 4`. -/
theorem g4_of_five_mem (h5 : 5 ∈ cardSet 4) : (cardSet 4).Nonempty ∧ g 4 = 5 := by
  refine ⟨⟨5, h5⟩, le_antisymm (Nat.sInf_le h5) ?_⟩
  by_contra hlt
  exact not_mem_cardSet_four_of_lt_five (not_le.mp hlt) (Nat.sInf_mem ⟨5, h5⟩)

/-- `erdos_216.variants.g4`, proved. -/
theorem erdos_216_variants_g4_proof : (cardSet 4).Nonempty ∧ g 4 = 5 :=
  g4_of_five_mem Klein.five_mem

end Erdos216
