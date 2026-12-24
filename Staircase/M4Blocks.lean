/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.M4Cover

@[expose] public section

namespace Green27.M4
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {E V A : Finset G}

lemma ball_mono {i j : ℕ} (h : i ≤ j) : ball i E ⊆ ball j E :=
  nsmul_subset_nsmul (Subset.refl _) (zero_signed E) h

lemma ball_add {i j : ℕ} {x y : G} (hx : x ∈ ball i E) (hy : y ∈ ball j E) :
    x + y ∈ ball (i+j) E := by
  rw [ball, add_nsmul]
  exact add_mem_add hx hy

lemma ball_sub {i j : ℕ} {x y : G} (hx : x ∈ ball i E) (hy : y ∈ ball j E) :
    x - y ∈ ball (i+j) E := by
  rw [sub_eq_add_neg]
  exact ball_add hx (neg_ball hy)

lemma ball_one {x : G} (h : x ∈ E) : x ∈ ball 1 E := by
  rw [ball, one_smul]
  exact mem_insert_of_mem (mem_union_left _ h)

end Green27.M4
