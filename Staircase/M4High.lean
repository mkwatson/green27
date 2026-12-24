/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.M4Cost

@[expose] public section

open Finset Real Green27.Walk
open scoped Pointwise
namespace Green27.M4
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {k l : ℕ}

def flat (α : Type*) [Fintype α] [Nonempty α] : Law α where
  p _ := (Fintype.card α : ℝ)⁻¹
  positive _ := by positivity
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

end
end Green27.M4
