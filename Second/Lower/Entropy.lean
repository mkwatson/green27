/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Reserves
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Counting signed words

`Scale.marks_light` bounds the contribution of the marks. The lemma `Scale.safe`
compares both word counts with the thresholds for compression.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U bp bm bl ub one two unit part order unit_split)
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {a b i t x y r s p n l z w u e : ℕ}

lemma Scale.mult_bound (H : Scale a t n p) (hi : i ≤ 2 * rounds a + 5) :
    1000000 * (mult a i) ^ 2 * B a ≤ t :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (mult_mono a (hi.trans (by omega))) _))) H.enormous

lemma Scale.marks_light (H : Scale a t n p) (hi : i ≤ 2 * rounds a + 5)
    (mark : u * t ^ 5 ≤ mult a i * unit t) (len : U y (20 * expn a t i)) :
    U (Mixed.ways u y) (part t a) := by
  have e := H.mult_bound hi
  have h := mult_pos a i
  have t0 := H.ten_thousand_le
  have mt : mult a i ≤ t :=
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide :
      0 < 1000000))).trans ((Nat.le_mul_of_pos_right _ (bp a)).trans e)
  have us : u ≤ unit t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos H.t_pos 5)
    rw [mul_comm (unit t)]
    exact mark.trans (Nat.mul_le_mul_right _ (mt.trans (Nat.le_self_pow (by decide) _)))
  have un := (two.mul ((ub (200 * t)).pre us)).inc
  have yb := (un.add len).weaken
      (show max (1 + 200 * t + 1) (20 * expn a t i) + 1 ≤ 21 * expn a t i by
        have := radius_lower a t i
        omega)
  unfold Mixed.ways
  rw [← Nat.choose_symm_add]
  have q := Nat.choose_le_pow (2 * u + 1 + y) (2 * u + 1)
  refine (yb.pow (2 * u + 1)).pre q |>.weaken ?_
  have t5 : t ^ 5 ≤ unit t := (H.poly (j := 5) (x := t) (by omega)).weaken
  have l : (2 * u + 1) * t ^ 5 ≤ 3 * mult a i * unit t := by
    have f := t5.trans (Nat.le_mul_of_pos_left _ h)
    rw [add_mul, one_mul, mul_assoc, mul_assoc]
    omega
  have sub := unit_split (show a ≤ 200 * t by have := H.a_le_t; omega)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos H.t_pos 5)
  calc
    _ = 21 * expn a t i * ((2 * u + 1) * t ^ 5) := mul_assoc _ _ _
    _ ≤ 21 * expn a t i * (3 * mult a i * unit t) := Nat.mul_le_mul_left _ l
    _ = (63 * (mult a i) ^ 2 * B a) * part t a * t ^ 4 := by
      unfold expn; rw [mul_assoc (63 * _ ), sub]; ring
    _ ≤ t * part t a * t ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 63 ≤ 1000000 by decide))).trans e))
    _ = _ := by ring

lemma Scale.safe (H : Scale a t n p) (g : room a t i u e) :
    Mixed.ways u ((order t + order t) * ((2 * n + 1) * e)) < Relative.lower p (order t) ∧
    Mixed.ways u ((1 + n) * e) < p := by
  obtain ⟨hi, x, y⟩ := g
  change U (e + 1) (expn a t i) at y
  have tt := H.ten_thousand_le
  have tl := radius_lower a t i
  have small : part t a < unit t := bl (by have := H.a_pos; omega)
  have own := ub (200 * t + 205)
  have e' := y.pre (Nat.le_succ _)
  constructor
  · apply lt_of_le_of_lt _ H.lower_bound
    apply le_trans _ (bm small.le)
    exact H.marks_light (by omega : i ≤ 2 * rounds a + 5) x
      (((own.add own).mul (((two.mul H.nu).inc).mul e')).weaken)
  apply lt_of_le_of_lt _ H.primeSize
  apply le_trans _ (bm small.le)
  exact H.marks_light (by omega : i ≤ 2 * rounds a + 5) x (((one.add H.nu).mul e').weaken)

end
end Green27.Referee.Cleared
