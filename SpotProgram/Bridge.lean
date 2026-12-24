/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.ColorSelect

@[expose] public section

namespace Spot.Blueprint
open Finset
open scoped Pointwise Classical
noncomputable section

theorem hit_every {α ι : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {I : Finset ι} (f : ι → Finset α) {C q : ℕ}
    (hc : ∀ i ∈ I, Fintype.card α ≤ C * (f i).card) (hq : I.card < 4^q) :
    ∃ S : Finset α, S.card ≤ q * (4*C) ∧ ∀ i ∈ I, ∃ a ∈ S, a ∈ f i := by
  induction q generalizing I with
  | zero =>
    have h : I = ∅ := card_eq_zero.mp (by simpa using hq)
    exact ⟨∅, by simp, by simp [h]⟩
  | succ q ih =>
    obtain ⟨S, hs, J, hJ, hj, hh⟩ := Green27.Color.hit f hc
    have hj' : (I\J).card < 4^q := by
      have := card_sdiff_add_card_eq_card hJ
      rw [pow_succ] at hq
      omega
    obtain ⟨T, ht, ht'⟩ := ih (fun i hi => hc i (mem_sdiff.mp hi).1) hj'
    refine ⟨T ∪ S, (card_union_le _ _).trans (by rw [Nat.succ_mul]; omega), ?_⟩
    intro i hi
    by_cases h : i ∈ J
    · obtain ⟨a, ha, hf⟩ := hh _ h
      exact ⟨_, mem_union_right _ ha, hf⟩
    obtain ⟨a, ha, hf⟩ := ht' i (mem_sdiff.mpr ⟨hi, h⟩)
    exact ⟨_, mem_union_left _ ha, hf⟩

end
end Spot.Blueprint
