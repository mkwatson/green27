/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Cyclic
public import Stability.Inverse

@[expose] public section

/-!
# The upper bound with coefficient one

`optimized` counts the seed and `upper` bounds the unrestricted minimum.
The path equations also give the necessary inequality `necessary`.
-/

namespace Green27.Second.Cycle

open HFold (quotient)
open Real Referee Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {N p a k l u v : ℕ}

/-- The two path equations force at least `√N` steps in total. -/
theorem necessary (pos : 1 ≤ k + l) (hu : u ≤ 2 * k) (hv : v ≤ 2 * l)
    (y : u * a + k = N) (w : v * a = N + l) : N ≤ (k + l) ^ 2 := by
  have inc : u < v := by
    by_contra! g
    have := Nat.mul_le_mul_right a g
    omega
  have le : a ≤ k + l := by
    have h := Nat.mul_le_mul_right a (show u + 1 ≤ v from inc)
    rw [Nat.succ_mul] at h
    omega
  have small := Nat.mul_le_mul_right a hu
  have other := Nat.mul_le_mul_right a hv
  have g : (k + l) * N ≤ (k + l) * (4 * k * l) := by
    have g1 := Nat.mul_le_mul_left l small
    have g2 := Nat.mul_le_mul_left k other
    have g4 := Nat.mul_le_mul_left l y.ge
    have g5 := Nat.mul_le_mul_left k w.ge
    have g6 := Nat.mul_le_mul_left (4 * k * l) le
    nlinarith only [g1, g2, g4, g5, g6]
  apply (Nat.le_of_mul_le_mul_left g pos).trans
  rcases le_total k l with le | le
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
    nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  nlinarith

lemma ends (hn : Nat.log 3 p = N + 3) (hp : 1 < p) : 27 ≤ quotient p N ∧ quotient p N ≤ 80 := by
  have low : 27 ≤ p / 3 ^ N := by
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    have h := Nat.pow_log_le_self 3 (by omega : p ≠ 0)
    rw [hn, pow_add] at h
    exact h
  have hi : p / 3 ^ N < 81 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [hn, show (N + 3).succ = N + 4 by omega, pow_add] at h
    exact h
  unfold quotient
  omega

lemma log_le (p : ℕ) : (Nat.log 3 p : ℝ) ≤ T p := by
  simpa only [Nat.cast_ofNat, logb, T] using natLog_le_logb p 3

/-- A balanced cyclic seed of size at most `T + √T + 3√(√T) + 160`. -/
theorem optimized (hp : 1 < p) (big : 160003 ≤ Nat.log 3 p) :
    ∃ C : Finset (ZMod p), 2 ≤ C.card ∧ IsTernaryBalanced C ∧
      (C.card : ℝ) ≤ T p + √(T p) + 3 * √(√(T p)) + 160 := by
  let N := Nat.log 3 p - 3
  have hn : Nat.log 3 p = N + 3 := by unfold N; omega
  obtain ⟨lo, hi⟩ := ends hn hp
  obtain ⟨P, small⟩ := choose (N := N) (Nat.le_sqrt.mpr (by norm_num; omega))
  have : Fact (1 < p) := ⟨hp⟩
  have two : 2 ≤ (P.seed p).card := one_lt_card.mpr
    ⟨((0 : ℤ) : ZMod p), P.interval_mem (by omega) (by omega), ((1 : ℤ) : ZMod p),
        P.interval_mem (by omega) (by omega), by simp⟩
  refine ⟨P.seed p, two, P.balance hp lo, ?_⟩
  have t := log_le p
  rw [hn] at t
  push_cast at t
  have r : (Nat.sqrt N : ℝ) ≤ √(T p) := le_sqrt_of_sq_le
    ((show (Nat.sqrt N : ℝ) ^ 2 ≤ N by exact_mod_cast Nat.sqrt_le' N).trans (by linarith))
  have r' : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ √(√(T p)) := le_sqrt_of_sq_le
    ((show (Nat.sqrt (Nat.sqrt N) : ℝ) ^ 2 ≤ Nat.sqrt N by exact_mod_cast Nat.sqrt_le' _).trans r)
  have cost := Nat.cast_le (α := ℝ) |>.mpr (P.size hi)
  have gap := Nat.cast_le (α := ℝ) |>.mpr small
  push_cast at cost gap
  linarith only [cost, gap, t, r, r']

/-- The cyclic construction gives upper coefficient one for the unrestricted minimum. -/
theorem upper (hp : p.Prime) (big : 160003 ≤ Nat.log 3 p) :
    Fidelity.m p - T p ^ 2 / 2 ≤ T p * √(T p) + 3 * T p * √(√(T p)) + 163 * T p := by
  have : Fact p.Prime := ⟨hp⟩
  have large : 3 < p := by have := Nat.log_le_self 3 p; omega
  obtain ⟨C, hc, bal, up⟩ := optimized hp.one_lt big
  have size : 2 ≤ (C + C).card := hc.trans card_le_card_add_self
  have hs := bal.add_self large
  rw [Fidelity.same_minimum hp large.le]
  have m : natMin p ≤ (C + C).card := Nat.sInf_le ⟨_, rfl, size, hs⟩
  have pre : 2 * (natMin p : ℝ) ≤ (C.card : ℝ) * (C.card + 1) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 m).trans (Lift.triangular C)
  have t : 160003 ≤ T p := le_trans (by exact_mod_cast big) (log_le p)
  have tp : 0 ≤ T p := by linarith
  have r : 400 ≤ √(T p) := le_sqrt_of_sq_le (by linarith)
  have s : 20 ≤ √(√(T p)) := le_sqrt_of_sq_le (by linarith)
  have a := sq_sqrt tp
  have b := sq_sqrt (sqrt_nonneg (T p))
  have small : √(T p) + 3 * √(√(T p)) + 160 ≤ 2 * √(T p) := by nlinarith only [r, s, b]
  have h := mul_le_mul up (add_le_add_left up 1)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one) ((Nat.cast_nonneg _).trans up)
  have e := pow_le_pow_left₀ (by positivity) small 2
  nlinarith only [pre, h, e, a, r, small]

end Green27.Second.Cycle
