/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.M4Digits
public import SpotProgram.SumCounts

@[expose] public section

open Finset Real
open scoped Pointwise
namespace Green27.M4
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R X Y A B D E F : Finset G} {n i j c : ℕ} {K L C η : ℝ}

lemma balls_mul (A : Finset G) (i j : ℕ) : ball i (ball j A) ⊆ ball (i*j) A := by
  have h : signed (ball j A) ⊆ ball j A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact zero_ball ..
    rcases mem_union.mp hx with hx | hx
    · exact hx
    obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
    exact neg_ball hy
  unfold ball; rw [mul_smul]
  exact nsmul_subset_nsmul h (zero_ball ..) le_rfl

lemma mem_signed {x : G} (hx : x ∈ D) : x ∈ signed D :=
  mem_insert_of_mem (mem_union_left _ hx)

end Green27.M4
