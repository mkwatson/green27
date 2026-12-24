/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The unordered representation predicate and the natural minimum. -/

namespace Green27
noncomputable section

variable {G : Type*} [AddCommGroup G]

def NoUniqueSums (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

def minimum (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, A.card = n ∧ 2 ≤ n ∧ NoUniqueSums A}

def natMin (p : ℕ) : ℕ := minimum (ZMod p)

end
end Green27
