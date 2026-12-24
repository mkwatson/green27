/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Descent
public import HFold.Fit

@[expose] public section

/-!
# Dyadic parameters for the rescaled descent

`plan` assigns the published parameters. Its reserve `room` allows for the
common denominator once and then grows by a factor of `2 ^ 500` at each step.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U bp ba bm bl ub unit part order seed trials singles size d c cut
  fee unit_split fee_mono)
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {a t p n : ℕ}

/-- Depth of the final separation test. -/
def ht (a : ℕ) := B (a + 1024)

/-- Maximum number of strict size reductions. -/
def rounds (a : ℕ) := B (a + 1536)

/-- Reserve multiplier at step `i`, including the initial cost of clearing denominators. -/
def mult (a i : ℕ) := B (500 * (i + 1) + 10 * ht a)

/-- Reserve multiplier beyond the final step. -/
def big (a : ℕ) := mult a (2 * rounds a + 6)

/-- Maximum alphabet size after the initial reduction. -/
def cap (t : ℕ) := B (200 * t + 512)

/-- Minimum saving required in a size reduction, before rounding. -/
def save (a t : ℕ) := part t (a + 1024)

/-- Bounds on step number, number of marks and radius for a cover. -/
def room (a t i u e : ℕ) :=
  i ≤ 2 * rounds a + 4 ∧ u * t ^ 5 ≤ mult a i * unit t ∧ U (e + 1) (mult a i * t ^ 4)

/-- Parameters for the descent at accuracy index `a` and size scale `t`. -/
def plan (a t : ℕ) : Parameters :=
  ⟨c t, d t, trials t, order t, trials t, ht a, cut t, seed t, cap t, singles t,
    size t, save a t, rounds a, room a t⟩

/-- Growth and size hypotheses sufficient for the bounds on the plan. -/
structure Scale (a t n p : ℕ) : Prop where
  accuracy : 5000 ≤ a
  tall : 1000 * a ≤ t
  growth : (1000000 * t) ^ 500 ≤ B t
  enormous : 1000000 * (big a) ^ 2 * B a ≤ t
  lo : B (400 * t) ≤ n
  hi : n < B (400 * (t + 1))
  primeSize : B (unit t) < p
  accuracySize : 10000000 * a ≤ B a

lemma Scale.ten_thousand_le (H : Scale a t n p) : 10000 ≤ t := by
  have := H.accuracy
  have := H.tall
  omega

lemma Scale.t_pos (H : Scale a t n p) : 0 < t := by have := H.ten_thousand_le; omega

lemma Scale.a_pos (H : Scale a t n p) : 0 < a := by have := H.accuracy; omega

lemma Scale.a_le_t (H : Scale a t n p) : a ≤ t := by have := H.tall; omega

set_option exponentiation.threshold 500 in
lemma Scale.poly (H : Scale a t n p) {x j : ℕ} (hx : x ≤ 1000000 * t) (hj : j ≤ 500 := by decide) :
    U (x ^ j) t := (Nat.pow_le_pow_left hx _).trans
  ((Nat.pow_le_pow_right (by have := H.t_pos; omega) hj).trans H.growth)

lemma Scale.lin (H : Scale a t n p) {x : ℕ} (hx : x ≤ 1000000 * t) : U x t :=
  by simpa only [pow_one] using H.poly (j := 1) hx

lemma Scale.nu (H : Scale a t n p) : U n (401 * t) :=
  (ub _).pre H.hi.le |>.weaken (by have := H.ten_thousand_le; omega)

lemma Scale.lower (H : Scale a t n p) : (unit t) ^ 2 ≤ n := by
  rw [unit, sq, ← ba, show 200 * t + 200 * t = 400 * t by omega]
  exact H.lo

lemma Scale.bits (H : Scale a t n p) : t ≤ Catch.bits n ∧ Catch.bits n ≤ 401 * t := by
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) H.lo
  have g : Nat.log 2 n < 400 * (t + 1) :=
    Nat.lt_of_not_ge fun h => H.hi.not_ge ((bm h).trans
      (Nat.pow_log_le_self _ (ne_of_gt ((bp _).trans_le H.lo))))
  unfold Catch.bits
  have := H.ten_thousand_le
  omega

lemma Scale.lower_bound (H : Scale a t n p) : B (unit t) < Relative.lower p (order t) := by
  apply lt_min H.primeSize
  have g : B (order t) ≤ (order t + order t).choose (order t) := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
        B] using ThreeReps.exp_le_central (order t)
  exact (bl (bl (by omega : 200 * t < 200 * t + 205))).trans_le g

lemma Scale.cheap (H : Scale a t n p) {l : ℕ} (al : a ≤ l) (lt : l ≤ t) :
    10 * fee l t < unit t := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 10 (fee_mono H.a_pos al lt))
  rw [← unit_split (show a ≤ 200 * t by omega), fee, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by have := H.accuracySize; have := H.a_pos; omega) (bp _)
end
end Green27.Referee.Cleared
