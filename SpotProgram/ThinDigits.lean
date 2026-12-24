/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfDigits
public import SpotProgram.PrimeLower

@[expose] public section

namespace Green27.Thinning
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V D C P R : Finset G} {p n d m : ℕ}

lemma separate (R : Finset G) (s : Multiset G) :
    ∃ u ≤ s, (∀ a ∈ u, a ∉ R) ∧ s.sum-u.sum ∈ s.card • (insert 0 R) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, by simp⟩
  | @cons a s ih =>
    obtain ⟨u, hu, no, mem⟩ := ih
    rw [Multiset.card_cons, Multiset.sum_cons, succ_nsmul]
    by_cases ha : a ∈ R
    · refine ⟨u, hu.trans (Multiset.le_cons_self _ _), no, ?_⟩
      rw [show a+s.sum-u.sum = s.sum-u.sum+a by abel]
      exact add_mem_add mem (mem_insert_of_mem ha)
    refine ⟨a ::ₘ u, Multiset.cons_le_cons _ hu, ?_, ?_⟩
    · intro z hz
      rcases Multiset.mem_cons.mp hz with rfl|hz
      · exact ha
      exact no _ hz
    rw [Multiset.sum_cons, add_sub_add_left_eq_sub, ← add_zero (s.sum-u.sum)]
    exact add_mem_add mem (mem_insert_self _ _)

end
end Green27.Thinning
