/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThreeReps

lemma exp_le_central (n : ℕ) : 2^n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      _ = 2 * (n+1) * 2^n := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

end ThreeReps
