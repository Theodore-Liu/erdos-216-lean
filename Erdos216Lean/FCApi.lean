/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos216Lean.Defs

/-!
# One library lemma from formal-conjectures

`Set.Triplewise.mono`, copied verbatim from formal-conjectures
`FormalConjecturesForMathlib/Data/Set/Triplewise.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`
(Apache-2.0, The Formal Conjectures Authors).
-/

@[expose] public section

namespace Set

variable {α : Type*} {r : α → α → α → Prop} {s t : Set α}

theorem Triplewise.mono (h : t ⊆ s) (hs : s.Triplewise r) :
    t.Triplewise r :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ hs (h hx) (h hy) (h hz) hxy hyz hxz

end Set
