/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.SmallBasis

@[expose] public section

open Finset Green27.Walk
open scoped Pointwise Classical
namespace Green27.Catch
open M4
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option exponentiation.threshold 1000

variable {G α δ : Type*} [DecidableEq G] [Fintype α] [DecidableEq α] [Nonempty α]
  {F : Finset δ} {k t : ℕ}

def One (F : Finset δ) (f : δ → G) (k t : ℕ) :=
  ∀ a, (F.filter fun p => f p = a).card ≤ k^5*t^489

def Two (F : Finset δ) (f g : δ → G) (k t : ℕ) :=
  ∀ a b, (F.filter fun p => f p = a ∧ g p = b).card ≤ k^4*t^382

structure Three (F : Finset δ) (f g l : δ → G) (k t : ℕ) : Prop where
  a : One F f k t
  b : One F g k t
  c : One F l k t
  ab : Two F f g k t
  ac : Two F f l k t
  bc : Two F g l k t
  abc : ∀ a b c, (F.filter fun p => f p = a ∧ g p = b ∧ l p = c).card ≤ k^2*t^200

private lemma subsets (s : Finset (Fin 3)) :
    s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = {0, 1, 2} := by
  revert s
  decide

lemma three_spread [Nonempty ↥F] (π : α → G) (x : δ → Fin 3 → α)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (cap : Fintype.card α ≤ 3*(k^2*t^200))
    (size : k^6*t^595 ≤ F.card)
    (h : Three F (fun p => π (x p 0)) (fun p => π (x p 1)) (fun p => π (x p 2)) k t) :
    Many.Spread (flat ↥F) (flat α) (fun p => x p.val) (k*t^94) 27 := by
  apply flat_spread_of_counts
  intro s b
  let R := F.filter (agree x s b)
  have rel : (univ.filter (agree (fun p : ↥F => x p.val) s b)).card ≤ R.card := by
    apply card_le_card_of_injOn Subtype.val
    · exact fun p hp => mem_filter.mpr ⟨p.prop, (mem_filter.mp hp).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
  suffices goal : R.card * (3*(k^2*t^200))^s.card ≤ 27*(k*t^94)^s.card*F.card by
    rw [Fintype.card_coe]
    have le := (Nat.mul_le_mul rel (Nat.pow_le_pow_left cap s.card)).trans goal
    exact_mod_cast le
  have unary (i : Fin 3) (a : One F (fun p => π (x p i)) k t) (hi : i ∈ s)
      (n : s.card = 1) : R.card * (3*(k^2*t^200))^s.card ≤ 27*(k*t^94)^s.card*F.card := by
    have d : R.card ≤ k^5*t^489 := by
      apply le_trans _ (a (π (b i)))
      exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
        congrArg π ((mem_filter.mp hp).2 i hi)⟩
    rw [n]
    calc
      _ ≤ k^5*t^489*(3*(k^2*t^200))^1 := Nat.mul_le_mul_right _ d
      _ = 3*(k^7*t^689) := by ring
      _ ≤ 27*(k^7*t^689) := Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide)))
      _ = 27*(k*t^94)^1*(k^6*t^595) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  have binary (i j : Fin 3) (a : Two F (fun p => π (x p i)) (fun p => π (x p j)) k t)
      (hi : i ∈ s) (hj : j ∈ s) (n : s.card = 2) :
      R.card * (3*(k^2*t^200))^s.card ≤ 27*(k*t^94)^s.card*F.card := by
    have d : R.card ≤ k^4*t^382 := by
      apply le_trans _ (a (π (b i)) (π (b j)))
      exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
        congrArg π ((mem_filter.mp hp).2 i hi), congrArg π ((mem_filter.mp hp).2 j hj)⟩
    rw [n]
    calc
      _ ≤ k^4*t^382*(3*(k^2*t^200))^2 := Nat.mul_le_mul_right _ d
      _ = 9*(k^8*t^782) := by ring
      _ ≤ 27*(k^8*t^783) := Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide)))
      _ = 27*(k*t^94)^2*(k^6*t^595) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ size
  rcases subsets s with e|e|e|e|e|e|e|e
  · rw [e, card_empty, pow_zero, pow_zero, mul_one, mul_one]
    exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  · exact unary 0 h.a (by rw [e]; decide) (by rw [e]; decide)
  · exact unary 1 h.b (by rw [e]; decide) (by rw [e]; decide)
  · exact unary 2 h.c (by rw [e]; decide) (by rw [e]; decide)
  · exact binary 0 1 h.ab (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
  · exact binary 0 2 h.ac (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
  · exact binary 1 2 h.bc (by rw [e]; decide) (by rw [e]; decide) (by rw [e]; decide)
  have d : R.card ≤ k^2*t^200 := by
    apply le_trans _ (h.abc (π (b 0)) (π (b 1)) (π (b 2)))
    apply card_le_card
    intro p hp
    obtain ⟨hp, eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp, congrArg π (eq 0 (by rw [e]; decide)),
      congrArg π (eq 1 (by rw [e]; decide)), congrArg π (eq 2 (by rw [e]; decide))⟩
  rw [show s.card = 3 by rw [e]; decide]
  calc
    _ ≤ k^2*t^200*(3*(k^2*t^200))^3 := Nat.mul_le_mul_right _ d
    _ = 27*(k^8*t^800) := by ring
    _ ≤ 27*(k^9*t^877) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right hk (by decide)) (Nat.pow_le_pow_right ht (by decide)))
    _ = 27*(k*t^94)^3*(k^6*t^595) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

end
end Green27.Catch
