/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos216Lean.Defs

/-!
# Assembly: `Erdos216.erdos_216.variants.horton` (Horton 1983: no empty convex 7-gon)

Statement fixed by upstream formal-conjectures `f7c94ead`:
`theorem erdos_216.variants.horton : ∀ n ≥ 7, cardSet n = ∅`.

Proof plan (Horton 1983; Matoušek, *Lectures on Discrete Geometry*, §3.2), orientation-only:
* points are `ℝ²`; `det3 a b z > 0` means `z` lies strictly above the line `ab` when `a 0 < b 0`.
* A list `l` sorted by `x` is split into `evens` (positions 0,2,4,…) and `odds` (1,3,5,…).
  `IsHorton l`: both parts are Horton and `odds` lies high above `evens`.
* `horton n`: an explicit Horton list of `n` points (odds shifted up by a large height).
* Key geometric step (`chord_point_interior`): in a hole `S` meeting both parts, a point of the
  lower part strictly above a chord of `S ∩ evens` is interior to `conv S`. Hence `S ∩ evens` is an
  open cup in `evens` and `S ∩ odds` an open cap in `odds`; one has ≥ 4 points, contradicting
  `no_open_four_cup` / `no_open_four_cap` (4-closedness of Horton sets).

-/

@[expose] public section

open EuclideanGeometry Topology

namespace Erdos216.Horton

/-! ## Basic orientation API (copied from the proved `Erdos216G4.lean`) -/

/-- A point of `ℝ²` from its coordinates. -/
noncomputable abbrev pt (x y : ℝ) : ℝ² := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Twice the signed area of the triangle `p q r`. -/
noncomputable def det3 (p q r : ℝ²) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)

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

/-! ## Definitions -/

/-- Split a list into the elements at even positions and at odd positions. -/
def split2 {α : Type*} : List α → List α × List α
  | [] => ([], [])
  | a :: l => (a :: (split2 l).2, (split2 l).1)

/-- Elements at positions 0, 2, 4, … -/
def evens {α : Type*} (l : List α) : List α := (split2 l).1
/-- Elements at positions 1, 3, 5, … -/
def odds {α : Type*} (l : List α) : List α := (split2 l).2

/-- Strictly increasing `x`-coordinates. -/
def XSorted (l : List ℝ²) : Prop := l.Pairwise (fun p q => p 0 < q 0)

/-- `A` lies high above `B`: every line through two points of `A` passes strictly above every
point of `B`, and every line through two points of `B` passes strictly below every point of `A`. -/
def HighAbove (A B : List ℝ²) : Prop :=
  (∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ 0 < a₂ 0 → ∀ b ∈ B, det3 a₁ a₂ b < 0) ∧
  (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ 0 < b₂ 0 → ∀ a ∈ A, 0 < det3 b₁ b₂ a)

/-- Horton lists (odd positions always high above even positions). -/
inductive IsHorton : List ℝ² → Prop
  | nil : IsHorton []
  | single (p : ℝ²) : IsHorton [p]
  | step (l : List ℝ²) (h2 : 2 ≤ l.length) (h0 : IsHorton (evens l)) (h1 : IsHorton (odds l))
      (hh : HighAbove (odds l) (evens l)) : IsHorton l

/-- `C` is a cup: every point of `C` strictly between two others in `x` lies strictly below their
chord. -/
def IsCupSet (C : Finset ℝ²) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ C, a 0 < z 0 → z 0 < b 0 → det3 a b z < 0

/-- `C` is a cap: every point strictly between two others lies strictly above their chord. -/
def IsCapSet (C : Finset ℝ²) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ C, a 0 < z 0 → z 0 < b 0 → 0 < det3 a b z

/-- No point of `X` lies strictly above a chord of `C` within the chord's `x`-range. -/
def OpenAbove (X : List ℝ²) (C : Finset ℝ²) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ X, a 0 < z 0 → z 0 < b 0 → det3 a b z ≤ 0

/-- No point of `X` lies strictly below a chord of `C` within the chord's `x`-range. -/
def OpenBelow (X : List ℝ²) (C : Finset ℝ²) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ z ∈ X, a 0 < z 0 → z 0 < b 0 → 0 ≤ det3 a b z

/-! ## List combinatorics -/

-- W2 helpers
lemma w2_evens_cons {α : Type*} (a : α) (l : List α) : evens (a :: l) = a :: odds l := rfl

lemma w2_odds_cons {α : Type*} (a : α) (l : List α) : odds (a :: l) = evens l := rfl

lemma w2_evens_nil {α : Type*} : evens ([] : List α) = [] := rfl

lemma w2_odds_nil {α : Type*} : odds ([] : List α) = [] := rfl

lemma w2_parts_sublist {α : Type*} (l : List α) : List.Sublist (evens l) l ∧ List.Sublist (odds l) l := by
  induction l with
  | nil => simp [w2_evens_nil, w2_odds_nil]
  | cons a t ih =>
    rw [w2_evens_cons, w2_odds_cons]
    exact ⟨List.Sublist.cons_cons a ih.2, List.Sublist.cons a ih.1⟩

lemma w2_mem_of_mem_evens {l : List ℝ²} {x : ℝ²} (h : x ∈ evens l) : x ∈ l :=
  (w2_parts_sublist l).1.subset h

lemma w2_mem_of_mem_odds {l : List ℝ²} {x : ℝ²} (h : x ∈ odds l) : x ∈ l :=
  (w2_parts_sublist l).2.subset h

lemma w2_xs_lt_or_gt {l : List ℝ²} (hl : XSorted l) {a b : ℝ²} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : a 0 < b 0 ∨ b 0 < a 0 := by
  induction l with
  | nil => simp at ha
  | cons c t ih =>
    simp only [XSorted, List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (hl.1 b hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (hl.1 a ha')
      · exact ih hl.2 ha' hb'

/-- The two parts partition the list. -/
lemma split2_perm (l : List ℝ²) : (evens l ++ odds l).Perm l := by
  induction l with
  | nil => simp [w2_evens_nil, w2_odds_nil]
  | cons a t ih =>
    rw [w2_evens_cons, w2_odds_cons, List.cons_append]
    exact (List.perm_append_comm.trans ih).cons a

lemma w2_mem_odds_of_not_evens {l : List ℝ²} {x : ℝ²} (h : x ∈ l) (h' : x ∉ evens l) :
    x ∈ odds l := by
  rcases List.mem_append.mp ((split2_perm l).mem_iff.2 h) with h1 | h1
  · exact absurd h1 h'
  · exact h1

lemma w2_mem_evens_of_not_odds {l : List ℝ²} {x : ℝ²} (h : x ∈ l) (h' : x ∉ odds l) :
    x ∈ evens l := by
  rcases List.mem_append.mp ((split2_perm l).mem_iff.2 h) with h1 | h1
  · exact h1
  · exact absurd h1 h'

/-- Between two even-position points of an `x`-sorted list there is an odd-position point in `x`;
between two odd-position points there is an even-position point. -/
lemma between_parts {l : List ℝ²} (hl : XSorted l) :
    (∀ a ∈ evens l, ∀ b ∈ evens l, a 0 < b 0 → ∃ z ∈ odds l, a 0 < z 0 ∧ z 0 < b 0) ∧
    (∀ a ∈ odds l, ∀ b ∈ odds l, a 0 < b 0 → ∃ z ∈ evens l, a 0 < z 0 ∧ z 0 < b 0) := by
  induction l with
  | nil => simp [w2_evens_nil, w2_odds_nil]
  | cons c t ih =>
    have hl' : (∀ x ∈ t, c 0 < x 0) ∧ XSorted t := by
      simpa only [XSorted, List.pairwise_cons] using hl
    obtain ⟨hc, hct⟩ := hl'
    obtain ⟨ih1, ih2⟩ := ih hct
    rw [w2_evens_cons, w2_odds_cons]
    constructor
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hab (lt_irrefl _)
        · cases t with
          | nil => simp [w2_odds_nil] at hb'
          | cons d t' =>
            rw [w2_odds_cons] at hb'
            have hd : (∀ x ∈ t', d 0 < x 0) ∧ XSorted t' := by
              simpa only [XSorted, List.pairwise_cons] using hct
            refine ⟨d, by simp [w2_evens_cons], hc d (by simp), ?_⟩
            exact hd.1 b (w2_mem_of_mem_evens hb')
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := hc a (w2_mem_of_mem_odds ha')
          exact absurd hab (not_lt.mpr this.le)
        · exact ih2 a ha' b hb' hab
    · intro a ha b hb hab
      obtain ⟨z, hz, h1, h2⟩ := ih1 a ha b hb hab
      exact ⟨z, List.mem_cons_of_mem _ hz, h1, h2⟩

lemma xsorted_parts {l : List ℝ²} (hl : XSorted l) : XSorted (evens l) ∧ XSorted (odds l) :=
  ⟨List.Pairwise.sublist (w2_parts_sublist l).1 hl, List.Pairwise.sublist (w2_parts_sublist l).2 hl⟩

/-! ## General position -/

/-- Converse direction: collinear points have zero signed area. -/
lemma det3_eq_zero_of_collinear {p q r : ℝ²} (h : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    det3 p q r = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs⟩ := hv q (by simp)
  obtain ⟨t, ht⟩ := hv r (by simp)
  have hq0 : q 0 = s * v 0 + p 0 := by rw [hs]; simp
  have hq1 : q 1 = s * v 1 + p 1 := by rw [hs]; simp
  have hr0 : r 0 = t * v 0 + p 0 := by rw [ht]; simp
  have hr1 : r 1 = t * v 1 + p 1 := by rw [ht]; simp
  unfold det3
  rw [hq0, hq1, hr0, hr1]
  ring

lemma w2_mem_parts {l : List ℝ²} {x : ℝ²} (h : x ∈ l) : x ∈ evens l ∨ x ∈ odds l :=
  List.mem_append.mp ((split2_perm l).mem_iff.2 h)

theorem w2_det3_ne_aux : ∀ {l : List ℝ²}, IsHorton l → XSorted l → ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l,
    a 0 < b 0 → b 0 < c 0 → det3 a b c ≠ 0 := by
  intro l h
  induction h with
  | nil => intro _ a ha; simp at ha
  | single p =>
    intro _ a ha b hb c _ hab _
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact absurd hab (lt_irrefl _)
  | step l _ _ _ hh ih0 ih1 =>
    intro hl a ha b hb c hc hab hbc
    obtain ⟨hhA, hhB⟩ := hh
    obtain ⟨hs0, hs1⟩ := xsorted_parts hl
    have hac : a 0 < c 0 := hab.trans hbc
    have e1 : det3 a b c = - det3 a c b := by unfold det3; ring
    have e2 : det3 a b c = det3 b c a := by unfold det3; ring
    rcases w2_mem_parts ha with ha' | ha' <;> rcases w2_mem_parts hb with hb' | hb' <;>
      rcases w2_mem_parts hc with hc' | hc'
    · exact ih0 hs0 a ha' b hb' c hc' hab hbc
    · exact (hhB a ha' b hb' hab c hc').ne'
    · have := hhB a ha' c hc' hac b hb'
      intro h0; linarith
    · have := hhA b hb' c hc' hbc a ha'
      intro h0; linarith
    · have := hhB b hb' c hc' hbc a ha'
      intro h0; linarith
    · have := hhA a ha' c hc' hac b hb'
      intro h0; linarith
    · exact (hhA a ha' b hb' hab c hc').ne
    · exact ih1 hs1 a ha' b hb' c hc' hab hbc

/-- Horton lists are in general position. Mixed triples are non-collinear by `HighAbove`;
triples inside one part by induction. -/
lemma nonTrilinear_of_isHorton {l : List ℝ²} (h : IsHorton l) (hl : XSorted l) :
    NonTrilinear {p | p ∈ l} := by
  intro x hx y hy z hz hxy hyz hxz hcol
  have hx' : x ∈ l := hx
  have hy' : y ∈ l := hy
  have hz' : z ∈ l := hz
  have h0 := det3_eq_zero_of_collinear hcol
  have key := w2_det3_ne_aux h hl
  rcases w2_xs_lt_or_gt hl hx' hy' hxy with h1 | h1 <;>
  rcases w2_xs_lt_or_gt hl hx' hz' hxz with h2 | h2 <;>
  rcases w2_xs_lt_or_gt hl hy' hz' hyz with h3 | h3 <;>
  first
  | linarith
  | exact key x hx' y hy' z hz' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)
  | exact key x hx' z hz' y hy' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)
  | exact key y hy' x hx' z hz' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)
  | exact key y hy' z hz' x hx' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)
  | exact key z hz' x hx' y hy' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)
  | exact key z hz' y hy' x hx' (by linarith) (by linarith)
      (by unfold det3 at h0 ⊢; first | linear_combination h0 | linear_combination -h0)

/-! ## 4-closedness -/

lemma w2_card_small {l : List ℝ²} (hl : l = [] ∨ ∃ p, l = [p]) (C : Finset ℝ²)
    (hC : C.card = 4) (hCl : ∀ c ∈ C, c ∈ l) : False := by
  have : C.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    have h1 := hCl a ha
    have h2 := hCl b hb
    rcases hl with rfl | ⟨p, rfl⟩
    · simp at h1
    · simp only [List.mem_singleton] at h1 h2; rw [h1, h2]
  omega

theorem w2_cup_aux : ∀ {l : List ℝ²}, IsHorton l → ∀ (C : Finset ℝ²), XSorted l → C.card = 4 →
    (∀ c ∈ C, c ∈ l) → IsCupSet C → ¬ OpenAbove l C := by
  intro l h
  induction h with
  | nil => intro C _ hC hCl _ _; exact w2_card_small (Or.inl rfl) C hC hCl
  | single p => intro C _ hC hCl _ _; exact w2_card_small (Or.inr ⟨p, rfl⟩) C hC hCl
  | step l _ _ _ hh _ ih1 =>
    classical
    intro C hl hC hCl hcup hopen
    obtain ⟨hhA, hhB⟩ := hh
    obtain ⟨_, hs1⟩ := xsorted_parts hl
    obtain ⟨E, hEdef⟩ : ∃ E, E = C.filter (· ∈ evens l) := ⟨_, rfl⟩
    obtain ⟨O, hOdef⟩ : ∃ O, O = C.filter (fun c => ¬ c ∈ evens l) := ⟨_, rfl⟩
    have hcard : E.card + O.card = 4 := by
      rw [← hC, hEdef, hOdef]; exact Finset.card_filter_add_card_filter_not _
    rcases (by omega : E.card = 0 ∨ E.card = 1 ∨ 2 ≤ E.card) with hE0 | hE1 | hE2
    · -- the cup lies inside `odds l`
      have hall : ∀ c ∈ C, c ∈ odds l := by
        intro c hc
        by_cases hce : c ∈ evens l
        · have hmem : c ∈ E := by rw [hEdef]; exact Finset.mem_filter.mpr ⟨hc, hce⟩
          rw [Finset.card_eq_zero.mp hE0] at hmem; simp at hmem
        · exact w2_mem_odds_of_not_evens (hCl c hc) hce
      exact ih1 C hs1 hC hall hcup
        (fun a ha b hb z hz => hopen a ha b hb z (w2_mem_of_mem_odds hz))
    · -- exactly one point `d` of the cup lies in `evens l`
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hE1
      have hdmem : d ∈ C ∧ d ∈ evens l := by
        have : d ∈ E := by rw [hd]; exact Finset.mem_singleton_self d
        rw [hEdef, Finset.mem_filter] at this; exact this
      have two_side : ∀ p q, p ∈ C → p ∈ odds l → q ∈ C → q ∈ odds l → p 0 < q 0 →
          (d 0 < p 0 ∨ q 0 < d 0) → False := by
        intro p q hpC hpo hqC hqo hpq hside
        have hA := hhA p hpo q hqo hpq d hdmem.2
        rcases hside with hs | hs
        · have h1 := hcup d hdmem.1 q hqC p hpC hs hpq
          have e : det3 d q p = - det3 p q d := by unfold det3; ring
          linarith
        · have h1 := hcup p hpC d hdmem.1 q hqC hpq hs
          have e : det3 p d q = - det3 p q d := by unfold det3; ring
          linarith
      obtain ⟨R, hRdef⟩ : ∃ R, R = O.filter (fun c => d 0 < c 0) := ⟨_, rfl⟩
      obtain ⟨L, hLdef⟩ : ∃ L, L = O.filter (fun c => c 0 < d 0) := ⟨_, rfl⟩
      have hsub : O ⊆ R ∪ L := by
        intro c hc
        have hc' : c ∈ C ∧ ¬ c ∈ evens l := by rw [hOdef, Finset.mem_filter] at hc; exact hc
        have hne : c ≠ d := fun h => hc'.2 (h ▸ hdmem.2)
        rcases w2_xs_lt_or_gt hl (hCl c hc'.1) (hCl d hdmem.1) hne with h | h
        · exact Finset.mem_union_right _ (by rw [hLdef]; exact Finset.mem_filter.mpr ⟨hc, h⟩)
        · exact Finset.mem_union_left _ (by rw [hRdef]; exact Finset.mem_filter.mpr ⟨hc, h⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hOmem : ∀ c ∈ O, c ∈ C ∧ c ∈ odds l := by
        intro c hc
        rw [hOdef, Finset.mem_filter] at hc
        exact ⟨hc.1, w2_mem_odds_of_not_evens (hCl c hc.1) hc.2⟩
      rcases (by omega : 2 ≤ R.card ∨ 2 ≤ L.card) with hR | hL
      · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        rw [hRdef, Finset.mem_filter] at hp hq
        have hp' := hOmem p hp.1
        have hq' := hOmem q hq.1
        rcases w2_xs_lt_or_gt hl (hCl p hp'.1) (hCl q hq'.1) hpq with h' | h'
        · exact two_side p q hp'.1 hp'.2 hq'.1 hq'.2 h' (Or.inl hp.2)
        · exact two_side q p hq'.1 hq'.2 hp'.1 hp'.2 h' (Or.inl hq.2)
      · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
        rw [hLdef, Finset.mem_filter] at hp hq
        have hp' := hOmem p hp.1
        have hq' := hOmem q hq.1
        rcases w2_xs_lt_or_gt hl (hCl p hp'.1) (hCl q hq'.1) hpq with h' | h'
        · exact two_side p q hp'.1 hp'.2 hq'.1 hq'.2 h' (Or.inr hq.2)
        · exact two_side q p hq'.1 hq'.2 hp'.1 hp'.2 h' (Or.inr hp.2)
    · -- two points of the cup in `evens l`: an `odds l` point between them is above their chord
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      rw [hEdef, Finset.mem_filter] at ha hb
      have key : ∀ a b, a ∈ C → a ∈ evens l → b ∈ C → b ∈ evens l → a 0 < b 0 → False := by
        intro a b haC hae hbC hbe hlt
        obtain ⟨z, hz, h1, h2⟩ := (between_parts hl).1 a hae b hbe hlt
        have hpos := hhB a hae b hbe hlt z hz
        have hle := hopen a haC b hbC z (w2_mem_of_mem_odds hz) h1 h2
        linarith
      rcases w2_xs_lt_or_gt hl (hCl a ha.1) (hCl b hb.1) hab with hlt | hlt
      · exact key a b ha.1 ha.2 hb.1 hb.2 hlt
      · exact key b a hb.1 hb.2 ha.1 ha.2 hlt

/-- A Horton list has no 4-cup that is open from above. Cases: two points of the cup in `evens`
(an `odds` point between them is above their chord); cup inside `odds` (induction); exactly one
`evens` point `d` (two `odds` points lie on one side of `d`, contradicting `HighAbove`). -/
lemma no_open_four_cup {l : List ℝ²} (h : IsHorton l) (hl : XSorted l) (C : Finset ℝ²)
    (hC : C.card = 4) (hCl : ∀ c ∈ C, c ∈ l) (hcup : IsCupSet C) : ¬ OpenAbove l C :=
  w2_cup_aux h C hl hC hCl hcup

theorem w2_cap_aux : ∀ {l : List ℝ²}, IsHorton l → ∀ (C : Finset ℝ²), XSorted l → C.card = 4 →
    (∀ c ∈ C, c ∈ l) → IsCapSet C → ¬ OpenBelow l C := by
  intro l h
  induction h with
  | nil => intro C _ hC hCl _ _; exact w2_card_small (Or.inl rfl) C hC hCl
  | single p => intro C _ hC hCl _ _; exact w2_card_small (Or.inr ⟨p, rfl⟩) C hC hCl
  | step l _ _ _ hh ih0 _ =>
    classical
    intro C hl hC hCl hcap hopen
    obtain ⟨hhA, hhB⟩ := hh
    obtain ⟨hs0, _⟩ := xsorted_parts hl
    obtain ⟨E, hEdef⟩ : ∃ E, E = C.filter (· ∈ odds l) := ⟨_, rfl⟩
    obtain ⟨O, hOdef⟩ : ∃ O, O = C.filter (fun c => ¬ c ∈ odds l) := ⟨_, rfl⟩
    have hcard : E.card + O.card = 4 := by
      rw [← hC, hEdef, hOdef]; exact Finset.card_filter_add_card_filter_not _
    rcases (by omega : E.card = 0 ∨ E.card = 1 ∨ 2 ≤ E.card) with hE0 | hE1 | hE2
    · -- the cap lies inside `evens l`
      have hall : ∀ c ∈ C, c ∈ evens l := by
        intro c hc
        by_cases hce : c ∈ odds l
        · have hmem : c ∈ E := by rw [hEdef]; exact Finset.mem_filter.mpr ⟨hc, hce⟩
          rw [Finset.card_eq_zero.mp hE0] at hmem; simp at hmem
        · exact w2_mem_evens_of_not_odds (hCl c hc) hce
      exact ih0 C hs0 hC hall hcap
        (fun a ha b hb z hz => hopen a ha b hb z (w2_mem_of_mem_evens hz))
    · -- exactly one point `u` of the cap lies in `odds l`
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hE1
      have humem : u ∈ C ∧ u ∈ odds l := by
        have : u ∈ E := by rw [hu]; exact Finset.mem_singleton_self u
        rw [hEdef, Finset.mem_filter] at this; exact this
      have two_side : ∀ p q, p ∈ C → p ∈ evens l → q ∈ C → q ∈ evens l → p 0 < q 0 →
          (u 0 < p 0 ∨ q 0 < u 0) → False := by
        intro p q hpC hpe hqC hqe hpq hside
        have hB := hhB p hpe q hqe hpq u humem.2
        rcases hside with hs | hs
        · have h1 := hcap u humem.1 q hqC p hpC hs hpq
          have e : det3 u q p = - det3 p q u := by unfold det3; ring
          linarith
        · have h1 := hcap p hpC u humem.1 q hqC hpq hs
          have e : det3 p u q = - det3 p q u := by unfold det3; ring
          linarith
      obtain ⟨R, hRdef⟩ : ∃ R, R = O.filter (fun c => u 0 < c 0) := ⟨_, rfl⟩
      obtain ⟨L, hLdef⟩ : ∃ L, L = O.filter (fun c => c 0 < u 0) := ⟨_, rfl⟩
      have hsub : O ⊆ R ∪ L := by
        intro c hc
        have hc' : c ∈ C ∧ ¬ c ∈ odds l := by rw [hOdef, Finset.mem_filter] at hc; exact hc
        have hne : c ≠ u := fun h => hc'.2 (h ▸ humem.2)
        rcases w2_xs_lt_or_gt hl (hCl c hc'.1) (hCl u humem.1) hne with h | h
        · exact Finset.mem_union_right _ (by rw [hLdef]; exact Finset.mem_filter.mpr ⟨hc, h⟩)
        · exact Finset.mem_union_left _ (by rw [hRdef]; exact Finset.mem_filter.mpr ⟨hc, h⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hOmem : ∀ c ∈ O, c ∈ C ∧ c ∈ evens l := by
        intro c hc
        rw [hOdef, Finset.mem_filter] at hc
        exact ⟨hc.1, w2_mem_evens_of_not_odds (hCl c hc.1) hc.2⟩
      rcases (by omega : 2 ≤ R.card ∨ 2 ≤ L.card) with hR | hL
      · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        rw [hRdef, Finset.mem_filter] at hp hq
        have hp' := hOmem p hp.1
        have hq' := hOmem q hq.1
        rcases w2_xs_lt_or_gt hl (hCl p hp'.1) (hCl q hq'.1) hpq with h' | h'
        · exact two_side p q hp'.1 hp'.2 hq'.1 hq'.2 h' (Or.inl hp.2)
        · exact two_side q p hq'.1 hq'.2 hp'.1 hp'.2 h' (Or.inl hq.2)
      · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
        rw [hLdef, Finset.mem_filter] at hp hq
        have hp' := hOmem p hp.1
        have hq' := hOmem q hq.1
        rcases w2_xs_lt_or_gt hl (hCl p hp'.1) (hCl q hq'.1) hpq with h' | h'
        · exact two_side p q hp'.1 hp'.2 hq'.1 hq'.2 h' (Or.inr hq.2)
        · exact two_side q p hq'.1 hq'.2 hp'.1 hp'.2 h' (Or.inr hp.2)
    · -- two points of the cap in `odds l`: an `evens l` point between them is below their chord
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      rw [hEdef, Finset.mem_filter] at ha hb
      have key : ∀ a b, a ∈ C → a ∈ odds l → b ∈ C → b ∈ odds l → a 0 < b 0 → False := by
        intro a b haC hao hbC hbo hlt
        obtain ⟨z, hz, h1, h2⟩ := (between_parts hl).2 a hao b hbo hlt
        have hneg := hhA a hao b hbo hlt z hz
        have hle := hopen a haC b hbC z (w2_mem_of_mem_evens hz) h1 h2
        linarith
      rcases w2_xs_lt_or_gt hl (hCl a ha.1) (hCl b hb.1) hab with hlt | hlt
      · exact key a b ha.1 ha.2 hb.1 hb.2 hlt
      · exact key b a hb.1 hb.2 ha.1 ha.2 hlt

/-- Mirror image of `no_open_four_cup`: a Horton list has no 4-cap open from below (cases: two
cap points in `odds`; cap inside `evens` by induction; exactly one `odds` point). -/
lemma no_open_four_cap {l : List ℝ²} (h : IsHorton l) (hl : XSorted l) (C : Finset ℝ²)
    (hC : C.card = 4) (hCl : ∀ c ∈ C, c ∈ l) (hcap : IsCapSet C) : ¬ OpenBelow l C :=
  w2_cap_aux h C hl hC hCl hcap

/-! ## Geometry of a hole meeting both parts -/

lemma ext2' {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simpa

lemma continuous_det3 (a b : ℝ²) : Continuous fun w : ℝ² => det3 a b w := by
  unfold det3
  have h0 : Continuous fun w : ℝ² => w 0 := by fun_prop
  have h1 : Continuous fun w : ℝ² => w 1 := by fun_prop
  fun_prop

/-- Points strictly inside the triangle `a b k` lie in its convex hull (barycentric coordinates). -/
lemma mem_convexHull_of_det3_pos {S : Set ℝ²} {a b k w : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (hk : k ∈ S) (h1 : 0 < det3 a b w) (h2 : 0 < det3 b k w) (h3 : 0 < det3 k a w) :
    w ∈ convexHull ℝ S := by
  set D := det3 a b k with hD
  have hsum : det3 a b w + det3 b k w + det3 k a w = D := by
    rw [hD]; unfold det3; ring
  have hDpos : 0 < D := by linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hconv := convex_convexHull ℝ S
  have hmem : (det3 b k w / D) • a + (det3 k a w / D) • b + (det3 a b w / D) • k
      ∈ convexHull ℝ S := by
    have := hconv.sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![det3 b k w / D, det3 k a w / D, det3 a b w / D]) (z := ![a, b, k])
      (by intro i _; fin_cases i <;> simp <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp; linarith)
      (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
    simpa [Fin.sum_univ_three] using this
  convert hmem using 1
  have key0 : det3 b k w * a 0 + det3 k a w * b 0 + det3 a b w * k 0 = D * w 0 := by
    rw [hD]; unfold det3; ring
  have key1 : det3 b k w * a 1 + det3 k a w * b 1 + det3 a b w * k 1 = D * w 1 := by
    rw [hD]; unfold det3; ring
  apply ext2'
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -key0
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -key1

/-- A point strictly inside a triangle (all three orientations positive) is in the interior of
the convex hull of any set containing the triangle's vertices. -/
lemma mem_interior_triangle {S : Set ℝ²} {a b k z : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hk : k ∈ S)
    (h1 : 0 < det3 a b z) (h2 : 0 < det3 b k z) (h3 : 0 < det3 k a z) :
    z ∈ interior (convexHull ℝ S) := by
  rw [mem_interior]
  refine ⟨{w | 0 < det3 a b w} ∩ {w | 0 < det3 b k w} ∩ {w | 0 < det3 k a w}, ?_, ?_, ?_⟩
  · rintro w ⟨⟨hw1, hw2⟩, hw3⟩
    exact mem_convexHull_of_det3_pos ha hb hk hw1 hw2 hw3
  · exact ((isOpen_lt continuous_const (continuous_det3 a b)).inter
      (isOpen_lt continuous_const (continuous_det3 b k))).inter
      (isOpen_lt continuous_const (continuous_det3 k a))
  · exact ⟨⟨h1, h2⟩, h3⟩

/-- Lower part: if `a z b` are lower-part points with `a 0 < z 0 < b 0`, `z` strictly above the
chord `ab`, and `k` is an upper-part point of `S` (so `k` is above the lines `az` and `zb`), then
`z ∈ interior (conv S)`. Upper part: the mirror statement with `z` below the chord. -/
lemma chord_point_interior {A B : List ℝ²} (hAB : HighAbove A B) {S : Set ℝ²} {a b z k : ℝ²} :
    ((a ∈ B → b ∈ B → z ∈ B → k ∈ A → a ∈ S → b ∈ S → k ∈ S →
        a 0 < z 0 → z 0 < b 0 → 0 < det3 a b z → z ∈ interior (convexHull ℝ S)) ∧
     (a ∈ A → b ∈ A → z ∈ A → k ∈ B → a ∈ S → b ∈ S → k ∈ S →
        a 0 < z 0 → z 0 < b 0 → det3 a b z < 0 → z ∈ interior (convexHull ℝ S))) := by
  constructor
  · intro ha hb hz hk haS hbS hkS haz hzb habz
    have e1 : 0 < det3 a z k := hAB.2 a ha z hz haz k hk
    have e2 : 0 < det3 z b k := hAB.2 z hz b hb hzb k hk
    have c1 : det3 b k z = det3 z b k := by unfold det3; ring
    have c2 : det3 k a z = det3 a z k := by unfold det3; ring
    exact mem_interior_triangle haS hbS hkS habz (by linarith) (by linarith)
  · intro ha hb hz hk haS hbS hkS haz hzb habz
    have e1 : det3 a z k < 0 := hAB.1 a ha z hz haz k hk
    have e2 : det3 z b k < 0 := hAB.1 z hz b hb hzb k hk
    have c0 : det3 b a z = - det3 a b z := by unfold det3; ring
    have c1 : det3 a k z = - det3 a z k := by unfold det3; ring
    have c2 : det3 k b z = - det3 z b k := by unfold det3; ring
    exact mem_interior_triangle hbS haS hkS (by linarith) (by linarith) (by linarith)

/-- In a hole `S` of `l` meeting both parts, `S ∩ evens` is a cup open from above in `evens l`
and `S ∩ odds` is a cap open from below in `odds l`. -/
lemma hole_parts {l : List ℝ²} (h2 : 2 ≤ l.length) (hl : XSorted l) (hnt : NonTrilinear {p | p ∈ l})
    (hh : HighAbove (odds l) (evens l)) (S : Finset ℝ²) (hSl : ∀ s ∈ S, s ∈ l)
    (hemp : ∀ p ∈ l, p ∉ interior (convexHull ℝ (S : Set ℝ²)))
    (h0 : ∃ s ∈ S, s ∈ evens l) (h1 : ∃ s ∈ S, s ∈ odds l) :
    (IsCupSet (S.filter (· ∈ evens l)) ∧ OpenAbove (evens l) (S.filter (· ∈ evens l))) ∧
    (IsCapSet (S.filter (· ∈ odds l)) ∧ OpenBelow (odds l) (S.filter (· ∈ odds l))) := by
  obtain ⟨k0, hk0S, hk0⟩ := h0
  obtain ⟨k1, hk1S, hk1⟩ := h1
  have hnc : ∀ a b z, a ∈ l → b ∈ l → z ∈ l → a 0 < z 0 → z 0 < b 0 → det3 a b z ≠ 0 := by
    intro a b z ha hb hz haz hzb hdet
    have hab : a ≠ b := fun e => by subst e; linarith
    have hbz : b ≠ z := fun e => by subst e; linarith
    have haz : a ≠ z := fun e => by subst e; linarith
    exact hnt ha hb hz hab hbz haz (collinear_of_det3_eq_zero hdet)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a ha b hb z hz haz hzb
    rw [Finset.mem_filter] at ha hb hz
    rcases lt_trichotomy (det3 a b z) 0 with hlt | heq | hgt
    · exact hlt
    · exact absurd heq (hnc a b z (hSl a ha.1) (hSl b hb.1) (hSl z hz.1) haz hzb)
    · exact absurd ((chord_point_interior hh (S := (S : Set ℝ²)) (a := a) (b := b) (z := z)
        (k := k1)).1 ha.2 hb.2 hz.2 hk1 ha.1 hb.1 hk1S haz hzb hgt) (hemp z (hSl z hz.1))
  · intro a ha b hb z hz haz hzb
    rw [Finset.mem_filter] at ha hb
    by_contra hgt
    exact hemp z (w2_mem_of_mem_evens hz) ((chord_point_interior hh (S := (S : Set ℝ²)) (a := a)
      (b := b) (z := z) (k := k1)).1 ha.2 hb.2 hz hk1 ha.1 hb.1 hk1S haz hzb (not_le.mp hgt))
  · intro a ha b hb z hz haz hzb
    rw [Finset.mem_filter] at ha hb hz
    rcases lt_trichotomy (det3 a b z) 0 with hlt | heq | hgt
    · exact absurd ((chord_point_interior hh (S := (S : Set ℝ²)) (a := a) (b := b) (z := z)
        (k := k0)).2 ha.2 hb.2 hz.2 hk0 ha.1 hb.1 hk0S haz hzb hlt) (hemp z (hSl z hz.1))
    · exact absurd heq (hnc a b z (hSl a ha.1) (hSl b hb.1) (hSl z hz.1) haz hzb)
    · exact hgt
  · intro a ha b hb z hz haz hzb
    rw [Finset.mem_filter] at ha hb
    by_contra hlt
    exact hemp z (w2_mem_of_mem_odds hz) ((chord_point_interior hh (S := (S : Set ℝ²)) (a := a)
      (b := b) (z := z) (k := k0)).2 ha.2 hb.2 hz hk0 ha.1 hb.1 hk0S haz hzb (not_le.mp hlt))

/-- Subsets of open cups (caps) are open cups (caps). -/
lemma sub_cup {X : List ℝ²} {C D : Finset ℝ²} (hDC : D ⊆ C) :
    (IsCupSet C → IsCupSet D) ∧ (OpenAbove X C → OpenAbove X D) ∧
    (IsCapSet C → IsCapSet D) ∧ (OpenBelow X C → OpenBelow X D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h a ha b hb z hz; exact h a (hDC ha) b (hDC hb) z (hDC hz)
  · intro h a ha b hb z hz; exact h a (hDC ha) b (hDC hb) z hz
  · intro h a ha b hb z hz; exact h a (hDC ha) b (hDC hb) z (hDC hz)
  · intro h a ha b hb z hz; exact h a (hDC ha) b (hDC hb) z hz

/-- `no_hole` from its dependency nodes (each hypothesis is the frozen statement of one node). -/
theorem no_hole_core
    (Hperm : ∀ l : List ℝ², (evens l ++ odds l).Perm l)
    (Hxs : ∀ {l : List ℝ²}, XSorted l → XSorted (evens l) ∧ XSorted (odds l))
    (Hnt : ∀ {l : List ℝ²}, IsHorton l → XSorted l → NonTrilinear {p | p ∈ l})
    (Hcup : ∀ {l : List ℝ²}, IsHorton l → XSorted l → ∀ (C : Finset ℝ²),
      C.card = 4 → (∀ c ∈ C, c ∈ l) → IsCupSet C → ¬ OpenAbove l C)
    (Hcap : ∀ {l : List ℝ²}, IsHorton l → XSorted l → ∀ (C : Finset ℝ²),
      C.card = 4 → (∀ c ∈ C, c ∈ l) → IsCapSet C → ¬ OpenBelow l C)
    (Hhole : ∀ {l : List ℝ²}, 2 ≤ l.length → XSorted l → NonTrilinear {p | p ∈ l} →
      HighAbove (odds l) (evens l) → ∀ (S : Finset ℝ²), (∀ s ∈ S, s ∈ l) →
      (∀ p ∈ l, p ∉ interior (convexHull ℝ (S : Set ℝ²))) →
      (∃ s ∈ S, s ∈ evens l) → (∃ s ∈ S, s ∈ odds l) →
      (IsCupSet (S.filter (· ∈ evens l)) ∧ OpenAbove (evens l) (S.filter (· ∈ evens l))) ∧
      (IsCapSet (S.filter (· ∈ odds l)) ∧ OpenBelow (odds l) (S.filter (· ∈ odds l))))
    (Hsub : ∀ {X : List ℝ²} {C D : Finset ℝ²}, D ⊆ C →
      (IsCupSet C → IsCupSet D) ∧ (OpenAbove X C → OpenAbove X D) ∧
      (IsCapSet C → IsCapSet D) ∧ (OpenBelow X C → OpenBelow X D))
    {l : List ℝ²} (h : IsHorton l) (hl : XSorted l) {m : ℕ} (hm : 7 ≤ m) :
    ¬ HasEmptyConvexNGon m {p | p ∈ l} := by
  have hmem : ∀ {l : List ℝ²} {x : ℝ²}, x ∈ l → x ∈ evens l ∨ x ∈ odds l := by
    intro l x hx
    exact List.mem_append.mp ((Hperm l).mem_iff.mpr hx)
  have hmemE : ∀ {l : List ℝ²} {x : ℝ²}, x ∈ evens l → x ∈ l := fun hx =>
    (Hperm _).mem_iff.mp (List.mem_append_left _ hx)
  have hmemO : ∀ {l : List ℝ²} {x : ℝ²}, x ∈ odds l → x ∈ l := fun hx =>
    (Hperm _).mem_iff.mp (List.mem_append_right _ hx)
  revert hl
  induction h with
  | nil =>
    intro _ ⟨S, hcard, hsub, _, _⟩
    have : S = ∅ := by
      ext x; constructor
      · intro hx; have := hsub hx; simp at this
      · intro hx; simp at hx
    subst this; simp at hcard; omega
  | single p =>
    intro _ ⟨S, hcard, hsub, _, _⟩
    have : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      have h1 : a ∈ [p] := hsub ha
      have h2 : b ∈ [p] := hsub hb
      simp only [List.mem_singleton] at h1 h2; rw [h1, h2]
    omega
  | step l h2 h0 h1 hh ih0 ih1 =>
    intro hl ⟨S, hcard, hsub, hconv, hemp⟩
    have hSl : ∀ s ∈ S, s ∈ l := fun s hs => hsub hs
    have hemp' : ∀ p ∈ l, p ∉ interior (convexHull ℝ (S : Set ℝ²)) := fun p hp => hemp p hp
    by_cases hE : ∃ s ∈ S, s ∈ evens l
    · by_cases hO : ∃ s ∈ S, s ∈ odds l
      · -- the hole meets both parts
        obtain ⟨⟨cupE, openE⟩, ⟨capO, openO⟩⟩ :=
          Hhole h2 hl (Hnt (IsHorton.step l h2 h0 h1 hh) hl) hh S hSl hemp' hE hO
        have hcov : S ⊆ S.filter (· ∈ evens l) ∪ S.filter (· ∈ odds l) := by
          intro s hs
          rcases hmem (hSl s hs) with he | ho
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, he⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, ho⟩)
        have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        rcases (by omega : 4 ≤ (S.filter (· ∈ evens l)).card ∨
            4 ≤ (S.filter (· ∈ odds l)).card) with h4 | h4
        · obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq h4
          have hDs := Hsub (X := evens l) hD
          refine Hcup h0 (Hxs hl).1 D hDc ?_ (hDs.1 cupE) (hDs.2.1 openE)
          intro c hc
          exact (Finset.mem_filter.mp (hD hc)).2
        · obtain ⟨D, hD, hDc⟩ := Finset.exists_subset_card_eq h4
          have hDs := Hsub (X := odds l) hD
          refine Hcap h1 (Hxs hl).2 D hDc ?_ (hDs.2.2.1 capO) (hDs.2.2.2 openO)
          intro c hc
          exact (Finset.mem_filter.mp (hD hc)).2
      · -- the hole lies inside `evens l`
        push Not at hO
        refine ih0 (Hxs hl).1 ⟨S, hcard, ?_, hconv, ?_⟩
        · intro s hs
          rcases hmem (hSl s hs) with he | ho
          · exact he
          · exact absurd ho (hO s hs)
        · intro p hp; exact hemp' p (hmemE hp)
    · -- the hole lies inside `odds l`
      push Not at hE
      refine ih1 (Hxs hl).2 ⟨S, hcard, ?_, hconv, ?_⟩
      · intro s hs
        rcases hmem (hSl s hs) with he | ho
        · exact absurd he (hE s hs)
        · exact ho
      · intro p hp; exact hemp' p (hmemO hp)

/-- A Horton list has no empty convex `m`-gon for `m ≥ 7` (induction on `IsHorton`: a hole inside
one part is a hole of that part; otherwise one of the two parts of the hole has ≥ 4 points). -/
theorem no_hole {l : List ℝ²} (h : IsHorton l) (hl : XSorted l) {m : ℕ} (hm : 7 ≤ m) :
    ¬ HasEmptyConvexNGon m {p | p ∈ l} :=
  no_hole_core split2_perm xsorted_parts nonTrilinear_of_isHorton no_open_four_cup
    no_open_four_cap hole_parts sub_cup h hl hm

/-! ## The construction -/

/-- Interleave two lists, starting with the first. -/
def interleave {α : Type*} : List α → List α → List α
  | [], l => l
  | a :: l, m => a :: interleave m l
termination_by l m => l.length + m.length

/-- Largest `y`-coordinate in a list of natural points. -/
def ymax (l : List (ℕ × ℕ)) : ℕ := (l.map Prod.snd).foldr max 0

/-- Integer Horton points: evens from `hortonN ⌈n/2⌉` at even `x`, odds from `hortonN ⌊n/2⌋`
at odd `x`, shifted up by a height exceeding every chord through the lower part. -/
def hortonN : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => [(0, 0)]
  | n + 2 =>
    let E := hortonN ((n + 3) / 2)
    let O := hortonN ((n + 2) / 2)
    let h := (4 * (n + 2) + 4) * (ymax E + ymax O + 1)
    interleave (E.map fun p => (2 * p.1, p.2)) (O.map fun p => (2 * p.1 + 1, p.2 + h))
decreasing_by all_goals omega

/-- The Horton list of `n` points in `ℝ²`. -/
noncomputable def horton (n : ℕ) : List ℝ² := (hortonN n).map fun p => pt p.1 p.2

/-! ### Helpers (W3) -/
lemma pt_zero (x y : ℝ) : (pt x y) 0 = x := by simp [pt]

lemma pt_one (x y : ℝ) : (pt x y) 1 = y := by simp [pt]

lemma interleave_nil_left {α : Type*} (l : List α) : interleave [] l = l := by
  rw [interleave]

lemma interleave_cons {α : Type*} (a : α) (l m : List α) :
    interleave (a :: l) m = a :: interleave m l := by
  rw [interleave]

lemma map_interleave {α β : Type*} (f : α → β) :
    ∀ (k : ℕ) (l m : List α), l.length + m.length = k →
      (interleave l m).map f = interleave (l.map f) (m.map f) := by
  intro k
  induction k with
  | zero =>
    intro l m h
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl; subst hm; simp [interleave_nil_left]
  | succ k ih =>
    intro l m h
    cases l with
    | nil => simp [interleave_nil_left]
    | cons a l =>
      rw [interleave_cons, List.map_cons, List.map_cons, interleave_cons,
        ih m l (by simp at h; omega)]

lemma map_range'_two (c : ℕ) : ∀ (k s : ℕ),
    (List.range' s k).map (fun i => 2 * i + c) = List.range' (2 * s + c) k 2 := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    rw [List.range'_succ, List.map_cons, ih, List.range'_succ]
    have : 2 * (s + 1) + c = 2 * s + c + 2 := by omega
    rw [this]

lemma interleave_range' : ∀ (m a b s : ℕ), (a = b ∨ a = b + 1) → a + b = m →
    interleave (List.range' s a 2) (List.range' (s + 1) b 2) = List.range' s m := by
  intro m
  induction m with
  | zero =>
    intro a b s _ h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [interleave_nil_left]
  | succ m ih =>
    intro a b s hab h
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [List.range'_succ, interleave_cons, List.range'_succ]
    have := ih b a (s + 1) (by omega) (by omega)
    rw [show s + 1 + 1 = s + 2 by omega] at this
    rw [this]

lemma hortonN_fst (n : ℕ) : (hortonN n).map Prod.fst = List.range n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [hortonN]; rfl
    · rw [hortonN]; rfl
    · rw [hortonN]
      set k := (n + 3) / 2 with hk
      set j := (n + 2) / 2 with hj
      have hE := ih k (by omega)
      have hO := ih j (by omega)
      rw [map_interleave Prod.fst _ _ _ rfl]
      have e1 : ((hortonN k).map fun p => (2 * p.1, p.2)).map Prod.fst =
          ((hortonN k).map Prod.fst).map (fun i => 2 * i + 0) := by
        simp [List.map_map, Function.comp_def]
      have e2 : ((hortonN j).map fun p => (2 * p.1 + 1, p.2 + (4 * (n + 2) + 4) *
            (ymax (hortonN k) + ymax (hortonN j) + 1))).map Prod.fst =
          ((hortonN j).map Prod.fst).map (fun i => 2 * i + 1) := by
        simp [List.map_map, Function.comp_def]
      rw [e1, e2, hE, hO, List.range_eq_range', List.range_eq_range', map_range'_two,
        map_range'_two, List.range_eq_range']
      simpa using interleave_range' (n + 2) k j 0 (by omega) (by omega)

/-! ### Frozen statement -/
/-- The `x`-coordinates of `hortonN n` are exactly `0, 1, …, n-1` in order; hence length,
`x`-sortedness and distinctness of the construction. -/
lemma horton_basic (n : ℕ) :
    (hortonN n).map Prod.fst = List.range n ∧
    (horton n).length = n ∧ XSorted (horton n) ∧ (horton n).Nodup := by
  have h1 := hortonN_fst n
  have hlen : (hortonN n).length = n := by
    have := congrArg List.length h1
    simpa using this
  have hsort : XSorted (horton n) := by
    have hp : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
    rw [← h1, List.pairwise_map] at hp
    unfold XSorted horton
    rw [List.pairwise_map]
    refine hp.imp ?_
    intro a b hab
    simp only [pt_zero]
    exact_mod_cast hab
  refine ⟨h1, by simp [horton, hlen], hsort, ?_⟩
  refine (hsort : List.Pairwise _ _).imp ?_
  intro a b hab hEq
  rw [hEq] at hab
  exact lt_irrefl _ hab

/-! ### Helpers for `isHorton_horton` (W3) -/
lemma split2_cons {α : Type*} (a : α) (l : List α) :
    split2 (a :: l) = (a :: (split2 l).2, (split2 l).1) := rfl

lemma split2_interleave {α : Type*} : ∀ (k : ℕ) (l m : List α), l.length + m.length = k →
    (l.length = m.length ∨ l.length = m.length + 1) → split2 (interleave l m) = (l, m) := by
  intro k
  induction k with
  | zero =>
    intro l m h _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl; subst hm; rw [interleave_nil_left]; rfl
  | succ k ih =>
    intro l m h hlm
    cases l with
    | nil =>
      simp at hlm
      have hm : m = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hm; rw [interleave_nil_left]; rfl
    | cons a l =>
      simp only [List.length_cons] at h hlm
      rw [interleave_cons, split2_cons, ih m l (by omega) (by omega)]

lemma split2_map {α β : Type*} (f : α → β) (l : List α) :
    split2 (l.map f) = ((split2 l).1.map f, (split2 l).2.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, split2_cons, ih, split2_cons]; rfl

lemma evens_map {α β : Type*} (f : α → β) (l : List α) : evens (l.map f) = (evens l).map f := by
  unfold evens; rw [split2_map]

lemma odds_map {α β : Type*} (f : α → β) (l : List α) : odds (l.map f) = (odds l).map f := by
  unfold odds; rw [split2_map]

lemma isHorton_map (f : ℝ² → ℝ²) (hx : ∀ a b, f a 0 < f b 0 ↔ a 0 < b 0)
    (hd : ∀ a b c, det3 (f a) (f b) (f c) = 2 * det3 a b c) {l : List ℝ²} (h : IsHorton l) :
    IsHorton (l.map f) := by
  induction h with
  | nil => exact IsHorton.nil
  | single p => exact IsHorton.single (f p)
  | step l h2 h0 h1 hh ih0 ih1 =>
    refine IsHorton.step _ (by simpa using h2) (by rw [evens_map]; exact ih0)
      (by rw [odds_map]; exact ih1) ?_
    rw [evens_map, odds_map]
    constructor
    · intro a1 ha1 a2 ha2 hlt b hb
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp ha1
      obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp ha2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      rw [hd]
      have := hh.1 x1 hx1 x2 hx2 ((hx _ _).mp hlt) y hy
      linarith
    · intro b1 hb1 b2 hb2 hlt a ha
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hb1
      obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hb2
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      rw [hd]
      have := hh.2 x1 hx1 x2 hx2 ((hx _ _).mp hlt) y hy
      linarith

lemma le_ymax {p : ℕ × ℕ} : ∀ {l : List (ℕ × ℕ)}, p ∈ l → p.2 ≤ ymax l
  | [], h => by simp at h
  | a :: l, h => by
    have e : ymax (a :: l) = max a.2 (ymax l) := rfl
    rw [e]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_ymax h)

lemma fst_lt_of_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ hortonN n) : p.1 < n := by
  have : p.1 ∈ (hortonN n).map Prod.fst := List.mem_map_of_mem hp
  rw [hortonN_fst] at this
  simpa using this

lemma length_hortonN (n : ℕ) : (hortonN n).length = n := by
  simpa using congrArg List.length (hortonN_fst n)

/-- The core inequality: `D * U - s * t < 0` when `D ≥ 1`, `U ≤ c ≤ ...`, `|s| ≤ N`, `|t| ≤ Y`. -/
lemma key_ineq (D U s t N Y c : ℝ) (hD : 1 ≤ D) (hU0 : U ≤ 0) (hUc : U ≤ c) (hs : |s| ≤ N)
    (ht : |t| ≤ Y) (hc : c + N * Y < 0) : D * U - s * t < 0 := by
  have h1 : D * U ≤ U := by nlinarith
  have h2 : |s * t| ≤ N * Y := by
    rw [abs_mul]; exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg s).trans hs)
  have h3 := neg_abs_le (s * t)
  linarith

lemma horton_ss (n : ℕ) : horton (n + 2) =
    interleave ((hortonN ((n + 3) / 2)).map fun p => pt (2 * (p.1 : ℝ)) (p.2 : ℝ))
      ((hortonN ((n + 2) / 2)).map fun p => pt (2 * (p.1 : ℝ) + 1) ((p.2 : ℝ) +
        (((4 * (n + 2) + 4) * (ymax (hortonN ((n + 3) / 2)) + ymax (hortonN ((n + 2) / 2)) + 1) :
          ℕ) : ℝ))) := by
  unfold horton
  rw [hortonN]
  rw [map_interleave _ _ _ _ rfl, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left; intro p _; simp
  · apply List.map_congr_left; intro p _; simp

/-! ### Frozen statement -/
/-- The construction is Horton: `evens (horton (n+2))` / `odds` are affine images
`(x, y) ↦ (2x, y)` / `(2x+1, y+h)` of smaller Horton lists (affine maps of this form preserve
`IsHorton`, since `det3` scales by `2`), and the height `h` makes odds high above evens. -/
lemma isHorton_horton (n : ℕ) : IsHorton (horton n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | n
  · unfold horton; rw [hortonN]; exact IsHorton.nil
  · unfold horton; rw [hortonN]; exact IsHorton.single _
  · set k := (n + 3) / 2 with hk
    set j := (n + 2) / 2 with hj
    set Hn : ℕ := (4 * (n + 2) + 4) * (ymax (hortonN k) + ymax (hortonN j) + 1) with hHn
    set LE := (hortonN k).map fun p => pt (2 * (p.1 : ℝ)) (p.2 : ℝ) with hLE
    set LO := (hortonN j).map fun p => pt (2 * (p.1 : ℝ) + 1) ((p.2 : ℝ) + (Hn : ℝ)) with hLO
    have hss : horton (n + 2) = interleave LE LO := horton_ss n
    have hsplit : split2 (interleave LE LO) = (LE, LO) :=
      split2_interleave _ _ _ rfl (by simp only [hLE, hLO, List.length_map, length_hortonN]; omega)
    have hev : evens (horton (n + 2)) = LE := by unfold evens; rw [hss, hsplit]
    have hod : odds (horton (n + 2)) = LO := by unfold odds; rw [hss, hsplit]
    -- the two parts are affine images of smaller Horton lists
    have hLE' : LE = (horton k).map fun v => pt (2 * v 0) (v 1) := by
      rw [hLE, horton, List.map_map]
      apply List.map_congr_left; intro p _; simp
    have hLO' : LO = (horton j).map fun v => pt (2 * v 0 + 1) (v 1 + (Hn : ℝ)) := by
      rw [hLO, horton, List.map_map]
      apply List.map_congr_left; intro p _; simp
    have hlen : 2 ≤ (horton (n + 2)).length := by
      unfold horton; rw [List.length_map, length_hortonN]; omega
    refine IsHorton.step _ hlen ?_ ?_ ?_
    · rw [hev, hLE']
      refine isHorton_map _ ?_ ?_ (ih k (by omega))
      · intro a b; simp only [pt_zero]; constructor <;> intro h <;> linarith
      · intro a b c; simp only [det3, pt_zero, pt_one]; ring
    · rw [hod, hLO']
      refine isHorton_map _ ?_ ?_ (ih j (by omega))
      · intro a b; simp only [pt_zero]; constructor <;> intro h <;> linarith
      · intro a b c; simp only [det3, pt_zero, pt_one]; ring
    · rw [hev, hod]
      -- numeric facts
      have hk2 : 2 * k ≤ n + 3 := by omega
      have hj2 : 2 * j ≤ n + 2 := by omega
      have hk2r : (2 * (k : ℝ)) ≤ n + 3 := by exact_mod_cast hk2
      have hj2r : (2 * (j : ℝ)) ≤ n + 2 := by exact_mod_cast hj2
      set YE := ymax (hortonN k) with hYE
      set YO := ymax (hortonN j) with hYO
      have hYE0 : (0 : ℝ) ≤ YE := Nat.cast_nonneg _
      have hYO0 : (0 : ℝ) ≤ YO := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hHr : (Hn : ℝ) = (4 * ((n : ℝ) + 2) + 4) * ((YE : ℝ) + YO + 1) := by
        rw [hHn]; push_cast; ring
      have hbig1 : ((YE : ℝ) - Hn) + ((n : ℝ) + 2) * YO < 0 := by
        rw [hHr]; nlinarith [mul_nonneg hn0 hYE0, mul_nonneg hn0 hYO0]
      have hbig2 : ((YE : ℝ) - Hn) + ((n : ℝ) + 2) * YE < 0 := by
        rw [hHr]; nlinarith [mul_nonneg hn0 hYE0, mul_nonneg hn0 hYO0]
      have hHE : (YE : ℝ) ≤ Hn := by
        rw [hHr]; nlinarith [mul_nonneg hn0 hYE0, mul_nonneg hn0 hYO0]
      constructor
      · intro a1 ha1 a2 ha2 hlt b hb
        obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp ha1
        obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp ha2
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        simp only [pt_zero] at hlt
        have hx12 : p1.1 < p2.1 := by exact_mod_cast (by linarith : (p1.1 : ℝ) < p2.1)
        have hx12r : (p1.1 : ℝ) + 1 ≤ p2.1 := by exact_mod_cast hx12
        have hq1 : (q.1 : ℝ) + 1 ≤ k := by exact_mod_cast fst_lt_of_mem hq
        have hp11 : (p1.1 : ℝ) + 1 ≤ j := by exact_mod_cast fst_lt_of_mem hp1
        have hy1 : (p1.2 : ℝ) ≤ YO := by exact_mod_cast le_ymax hp1
        have hy2 : (p2.2 : ℝ) ≤ YO := by exact_mod_cast le_ymax hp2
        have hyq : (q.2 : ℝ) ≤ YE := by exact_mod_cast le_ymax hq
        have h0a : (0 : ℝ) ≤ p1.1 := Nat.cast_nonneg _
        have h0q : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
        have h0y1 : (0 : ℝ) ≤ p1.2 := Nat.cast_nonneg _
        have h0y2 : (0 : ℝ) ≤ p2.2 := Nat.cast_nonneg _
        have h0yq : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
        have e : det3 (pt (2 * (p1.1 : ℝ) + 1) ((p1.2 : ℝ) + Hn))
            (pt (2 * (p2.1 : ℝ) + 1) ((p2.2 : ℝ) + Hn)) (pt (2 * (q.1 : ℝ)) (q.2 : ℝ)) =
            (2 * (p2.1 : ℝ) - 2 * p1.1) * ((q.2 : ℝ) - (p1.2 + Hn)) -
              (2 * (q.1 : ℝ) - (2 * p1.1 + 1)) * ((p2.2 : ℝ) - p1.2) := by
          simp only [det3, pt_zero, pt_one]; ring
        rw [e]
        refine key_ineq _ _ _ _ ((n : ℝ) + 2) YO ((YE : ℝ) - Hn) (by linarith) (by linarith)
          (by linarith) ?_ ?_ hbig1
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith
      · intro b1 hb1 b2 hb2 hlt a ha
        obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hb1
        obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hb2
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        simp only [pt_zero] at hlt
        have hx12 : p1.1 < p2.1 := by exact_mod_cast (by linarith : (p1.1 : ℝ) < p2.1)
        have hx12r : (p1.1 : ℝ) + 1 ≤ p2.1 := by exact_mod_cast hx12
        have hq1 : (q.1 : ℝ) + 1 ≤ j := by exact_mod_cast fst_lt_of_mem hq
        have hp11 : (p1.1 : ℝ) + 1 ≤ k := by exact_mod_cast fst_lt_of_mem hp1
        have hy1 : (p1.2 : ℝ) ≤ YE := by exact_mod_cast le_ymax hp1
        have hy2 : (p2.2 : ℝ) ≤ YE := by exact_mod_cast le_ymax hp2
        have h0a : (0 : ℝ) ≤ p1.1 := Nat.cast_nonneg _
        have h0q : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
        have h0y1 : (0 : ℝ) ≤ p1.2 := Nat.cast_nonneg _
        have h0y2 : (0 : ℝ) ≤ p2.2 := Nat.cast_nonneg _
        have h0yq : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
        have e : det3 (pt (2 * (p1.1 : ℝ)) (p1.2 : ℝ)) (pt (2 * (p2.1 : ℝ)) (p2.2 : ℝ))
            (pt (2 * (q.1 : ℝ) + 1) ((q.2 : ℝ) + Hn)) =
            -((2 * (p2.1 : ℝ) - 2 * p1.1) * ((p1.2 : ℝ) - (q.2 + Hn)) -
              (2 * (q.1 : ℝ) + 1 - 2 * p1.1) * ((p1.2 : ℝ) - p2.2)) := by
          simp only [det3, pt_zero, pt_one]; ring
        rw [e, neg_pos]
        refine key_ineq _ _ _ _ ((n : ℝ) + 2) YE ((YE : ℝ) - Hn) (by linarith) (by linarith)
          (by linarith) ?_ ?_ hbig2
        · rw [abs_le]; constructor <;> linarith
        · rw [abs_le]; constructor <;> linarith

theorem erdos_216_variants_horton_proof : ∀ n ≥ 7, cardSet n = ∅ := by
  intro n hn
  ext N
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hN
  simp only [cardSet, Set.mem_ofPred_eq] at hN
  obtain ⟨hlen, hsort, hnd⟩ := (horton_basic N).2
  have hH := isHorton_horton N
  have hfin := hN (horton N).toFinset (by rw [List.toFinset_card_of_nodup hnd, hlen])
    (by rw [List.coe_toFinset]; exact nonTrilinear_of_isHorton hH hsort)
  rw [List.coe_toFinset] at hfin
  exact no_hole hH hsort hn hfin

/-- `erdos_216` follows in one line: `cardSet 7 = ∅` is not nonempty. -/
theorem erdos_216_proof : ¬ ((∀ k ≥ 3, (cardSet k).Nonempty)) := by
  intro h
  have h7 := h 7 (by norm_num)
  rw [erdos_216_variants_horton_proof 7 le_rfl] at h7
  exact Set.not_nonempty_empty h7

end Erdos216.Horton
