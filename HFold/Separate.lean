/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Prune

@[expose] public section

/-! Division is used only for packing. One can test all denominators
at once and either save letters or obtain the separation for signed sums. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {p m e r t k d b h : ℕ} {A V Y P B Q : Finset (ZMod p)} {x : ZMod p}

def divisions (B : Finset (ZMod p)) (h : ℕ) :=
  (range (6^h+1)).biUnion fun j => B.image fun a => (j : ZMod p)⁻¹ * a

lemma include_marks (B : Finset (ZMod p)) (h : ℕ) : B ⊆ divisions B h := by
  intro a ha
  have g : 0 < (6:ℕ)^h := by positivity
  exact mem_biUnion.mpr ⟨1, mem_range.mpr (by omega), mem_image.mpr ⟨_, ha, by simp⟩⟩

lemma div_cost (c : Cost B r x) {j : ℕ} (hj : j ≤ 6^h) :
    Cost (divisions B h) r ((j : ZMod p)⁻¹ * x) := by
  let f := fun a : ZMod p => (j : ZMod p)⁻¹ * a
  have map (a) (ha : a ∈ B) : f a ∈ divisions B h :=
    mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_image.mpr ⟨a, ha, rfl⟩⟩
  have inside (a) (ha : a ∈ signed B) : f a ∈ signed (divisions B h) := by
    rcases mem_insert.mp ha with rfl|ha
    · simpa [f] using Color.signed_zero (divisions B h)
    rcases mem_union.mp ha with t|t
    · exact Color.mem_signed (map a t)
    obtain ⟨u, hu, rfl⟩ := mem_neg.mp t
    exact mem_insert_of_mem (mem_union_right _ (by simpa [f] using neg_mem_neg (map _ hu)))
  unfold Cost at *
  induction r generalizing x with
  | zero =>
    rw [zero_smul, mem_zero] at c
    simp [c]
  | succ r ih =>
    rw [succ_nsmul] at c ⊢
    obtain ⟨a, ha, u, hu, rfl⟩ := mem_add.mp c
    rw [mul_add]
    exact add_mem_add (ih ha) (inside _ hu)

def reserve (r h : ℕ) := 2*(6^h*7^h*outer r)

lemma packing_far (pr : p.Prime) (den : 6^h < p) (pb : P ⊆ B)
    (cv : Covers A (V+V) P e) (r b : ℕ) :
    (∃ Y ⊆ V, (V \ Y).card ≤ 2*b+3 ∧ (∀ y ∈ Y, y ≠ 0) ∧
        (∀ y ∈ Y, Isolated V B (outer r) y) ∧ Far V Y B (outer r) h) ∨
    (∃ U : Finset (ZMod p), 0 ∈ U ∧ U.card+b < V.card ∧
      (divisions B h).card ≤ (6^h+1)*B.card ∧
      Covers A (U+U) (divisions B h) (e+2*(2*reserve r h))) := by
  have : Fact p.Prime := ⟨pr⟩
  let F := (reserve r h) • signed (divisions B h)
  let C := V.filter (Relative.paired V F)
  by_cases low : C.card ≤ 2*b+2
  · left
    let Y := V \ insert 0 C
    have iso (y) (hy : y ∈ Y) : Isolated V (divisions B h) (reserve r h) y := by
      intro a ha g
      exact Classical.byContradiction fun n => (mem_sdiff.mp hy).2 (mem_insert_of_mem
        (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, a, ha, Ne.symm n, g⟩))
    refine ⟨Y, sdiff_subset, ?_, fun y hy e => (mem_sdiff.mp hy).2 (mem_insert.mpr (.inl e)),
      fun y hy => (iso y hy).down (include_marks _ _) ?_, ?_⟩
    · have sub : V \ Y ⊆ insert 0 C := by
        intro a ha
        obtain ⟨av, out⟩ := mem_sdiff.mp ha
        exact Classical.byContradiction fun n => out (mem_sdiff.mpr ⟨av, n⟩)
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))
    · have u : 0 < (6:ℕ)^h*7^h := by positivity
      have v := Nat.le_mul_of_pos_left (outer r) u
      unfold reserve; omega
    intro y hy a ha ne j jp jl g
    have jn : (j : ZMod p) ≠ 0 := fun f =>
      (Nat.not_dvd_of_pos_of_lt jp (jl.trans_lt den)) ((ZMod.natCast_eq_zero_iff j p).mp f)
    have eq := div_cost g jl
    rw [nsmul_eq_mul, inv_mul_cancel_left₀ jn] at eq
    exact ne (iso _ hy _ ha eq)
  right
  obtain ⟨S, _, sz, pack⟩ := Relative.packing V (F := F) (Cost.zero _ _)
    (by unfold F; rw [← neg_nsmul, Color.symm])
  change 2*S.card+C.card ≤ _ at sz
  have cv' : Covers V (insert 0 S) (divisions B h) (2*reserve r h) := by
    intro v hv
    obtain ⟨s, hs, u, hu, rfl⟩ := mem_add.mp (pack hv)
    refine ⟨s, mem_insert_of_mem hs, ?_⟩
    rw [add_sub_cancel_left]
    unfold Cost
    rw [mul_comm, mul_nsmul]
    exact hu
  refine ⟨insert 0 S, mem_insert_self _ _, by have := card_insert_le (0:ZMod p) S; omega, ?_, ?_⟩
  · unfold divisions
    exact (card_biUnion_le_card_mul _ _ B.card (fun _ _ => card_image_le)).trans_eq
      (by rw [card_range])
  intro x hx
  obtain ⟨a, ha, g⟩ := cv _ hx
  rw [← two_nsmul] at ha
  obtain ⟨u, hu, f⟩ := Half.project cv' ha
  rw [two_nsmul] at hu
  exact ⟨_, hu, by simpa using (g.up (pb.trans (include_marks B h)) le_rfl).plus f⟩

end
end Green27.Referee
