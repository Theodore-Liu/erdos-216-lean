/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos216Lean

/-!
# Erdős Problem 216: proofs

Comparator checks that each theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos216

theorem erdos_216 : ¬ ((∀ k ≥ 3, (cardSet k).Nonempty)) :=
  Horton.erdos_216_proof

theorem erdos_216.variants.horton : ∀ n ≥ 7, cardSet n = ∅ :=
  Horton.erdos_216_variants_horton_proof

theorem erdos_216.variants.g4 : (cardSet 4).Nonempty ∧ g 4 = 5 :=
  erdos_216_variants_g4_proof

end Erdos216
