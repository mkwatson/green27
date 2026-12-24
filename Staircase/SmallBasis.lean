/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.TrailLinks
public import SpotProgram.HalfPack

@[expose] public section

open Finset Green27.Walk
open scoped Pointwise Classical
namespace Green27.M4.Trail
noncomputable section

variable {G α : Type*} [AddCommGroup G] [DecidableEq G] [Fintype α]
  [DecidableEq α] [Nonempty α] {k t r : ℕ}

private lemma unball {B : Finset G} {x : G} (h : x ∈ signed (ball r B)) :
    x ∈ ball r B := by
  rcases mem_insert.mp h with h|h
  · exact h.symm ▸ zero_ball _ _
  rcases mem_union.mp h with h|h
  · exact h
  obtain ⟨y, hy, rfl⟩ := mem_neg.mp h
  exact neg_ball hy

/-- Retain the small basis itself, with separate radii for its letters and the old errors. -/
theorem basis3 {ω : G → Type*} [∀ d, Fintype (ω d)] [NeZero k]
    (v : α → G) (V P : Finset G) (ht : 1 ≤ t) (hα : Fintype.card α ≤ 3*2^t)
    (ins : ∀ d ∈ V, Many.Rows (ω d) (flat α) v 3 k 27 (ball r P) d) :
    ∃ B ⊆ V, B.card ≤ 300000*t*k ∧
      ∀ d ∈ V, Half.Cost (P ∪ B) (2*V.card*(r+1)) d := by
  let F := ball r P
  obtain ⟨B, hB, hs, _, hd⟩ := maximal_basis V F (2*V.card)
  have hl : B.card + B.card ≤ 2*V.card := by have := card_le_card hB; omega
  let μ := ((flat α).iid k).iid 3
  let S : Many.Lists k 3 α → G := Many.value v
  let H := (2:ℝ)^3*27
  have hf : ∀ d ∈ B, Nonempty (Flow μ S (↑F) d (1 / (2*(2*H)))) := by
    intro d h
    obtain ⟨A, a, c, ha, hc, he⟩ := ins d (hB h)
    exact ⟨(Many.insertion v (↑F) d ha hc he).flow (by change 0 < 2 * H; unfold H; positivity)⟩
  have hμ (x : Many.Lists k 3 α) : μ.p x = (Fintype.card (Many.Lists k 3 α) : ℝ)⁻¹ := by
    simp [μ, Law.iid, flat, Many.Lists, Finset.prod_const, Nat.cast_pow]
  obtain ⟨q, hpay, hq⟩ := trail_separated_count hs hl (by unfold H; positivity) hμ hf
  have hc : Fintype.card (Many.Lists k 3 α) ≤ 2^((t+2)*k*3) := by
    simp only [Many.Lists, Fintype.card_fun, Fintype.card_fin]
    rw [pow_mul, pow_mul]
    apply Nat.pow_le_pow_left
    apply Nat.pow_le_pow_left
    rw [pow_add]
    exact hα.trans (by norm_num; omega)
  have qq : q ≤ (t+2)*k*3*2+2 := by
    apply (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
    rw [pow_add, pow_mul 2 _ 2]
    exact hq.trans (Nat.mul_le_mul_right 4 (Nat.pow_le_pow_left hc 2))
  refine ⟨B, hB, ?_, ?_⟩
  · have cost : B.card ≤ 13824*q := by
      unfold H at hpay
      have le : (B.card:ℝ) ≤ 13824*q := by linarith only [hpay]
      exact_mod_cast le
    have pk := NeZero.pos k
    have le := Nat.mul_le_mul_right k ht
    nlinarith only [cost, qq, le, pk]
  intro d hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (hd hx)
  have h₁ : Half.Cost B (B.card+B.card) a := unball ha
  have h₂ : Half.Cost P (2*V.card*r) b := balls_mul P _ _ (unball hb)
  rw [mul_add, mul_one, add_comm (2*V.card*r)]
  exact (h₁.up subset_union_right hl).plus (h₂.up subset_union_left le_rfl)

end
end Green27.M4.Trail
