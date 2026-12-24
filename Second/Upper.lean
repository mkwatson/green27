/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Jump
public import Stability.Inverse

@[expose] public section

/-!
# The two-gap upper bound

`budget` solves the integer optimization. Theorem `upper` gives coefficient `√2`.
-/

namespace Green27.Second

open Real Referee
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1000000

variable {N p a c : ℕ}

/-- The first triangular number above N determines the exact optimum of
the parameter-dependent part of the count. -/
theorem budget (h : 1 ≤ c) :
    (∃ a : ℕ, 1 ≤ a ∧ a + N / step a ≤ c) ↔ 2 * N < (c + 1) * (c + 2) := by
  constructor
  · rintro ⟨a, _, le⟩
    have ex := (Nat.div_lt_iff_lt_mul (show 0 < step a by unfold step; omega)).mp
      (show N / step a < c + 1 - a by omega)
    have ac : a ≤ c := Nat.le_trans (Nat.le_add_right _ _) le
    have e : c + 1 - a + a = c + 1 := Nat.sub_add_cancel (by omega)
    have key : 2 * (c + 1 - a) * step a ≤ (c + 1) * (c + 2) := by
      let b := c + 1 - a
      have ee : c + 1 = b + a := e.symm
      rw [show c + 2 = (c + 1) + 1 by omega, ee, Nat.add_sub_cancel]
      change 2 * b * (2 * a + 1) ≤ (b + a) * (b + a + 1)
      rcases le_or_gt b a with l | l
      · obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le l
        rw [ed]
        nlinarith
      · obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
        rw [ed]
        nlinarith
    nlinarith only [key, ex]
  intro lo
  let a := (c + 1) / 2
  have pos : 1 ≤ a := by unfold a; omega
  have cs : c + 1 = 2 * a ∨ c + 1 = 2 * a + 1 := by unfold a; omega
  have goal : (c + 1) * (c + 2) = 2 * ((c + 1 - a) * step a) := by
    unfold step
    rcases cs with e | e
    · rw [show c + 2 = 2 * a + 1 by omega, show c + 1 - a = a by omega, e]
      ring
    rw [show c + 2 = 2 * a + 2 by omega, show c + 1 - a = a + 1 by omega, e]
    ring
  have b := (Nat.div_lt_iff_lt_mul (show 0 < step a by unfold step; omega)).mpr
    (show N < (c + 1 - a) * step a by omega)
  exact ⟨a, pos, by omega⟩

/-- A choice of stride with at most a square-root number of extra terms. -/
theorem choose_stride (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (hN : 1 ≤ N) :
    ∃ a : ℕ, 1 ≤ a ∧
    ((base p N a).card : ℝ) ≤ T p + √(2 * T p) + 56 := by
  let c := Nat.sqrt (2 * N)
  have cp : 1 ≤ c := Nat.sqrt_pos.mpr (by omega)
  have b : 2 * N < (c + 1) * (c + 2) := (Nat.lt_succ_sqrt _).trans_le
    (Nat.mul_le_mul_left (c + 1) (by omega))
  obtain ⟨a, ha, le⟩ := (budget cp).mpr b
  refine ⟨a, ha, ?_⟩
  have ht : (Nat.log 3 p : ℝ) ≤ T p := by
    simpa only [Nat.cast_ofNat, logb, T] using Real.natLog_le_logb p 3
  rw [hn] at ht
  push_cast at ht
  have cc : (c : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sqrt_le' (2 * N)
  have root : (c : ℝ) ≤ √(2 * T p) := le_sqrt_of_sq_le (by linarith only [ht, cc])
  have e : (base p N a).card ≤ N + c + 58 := by have := count hn hp ha; omega
  have low := Nat.cast_le (α := ℝ) |>.mpr e
  push_cast at low
  linarith only [low, ht, root]

/-- A two-gap seed with the optimized cardinality bound. -/
theorem optimized (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (hN : 1 ≤ N) :
    ∃ C : Finset (ZMod p), 2 ≤ C.card ∧ IsTernaryBalanced C ∧
    (C.card : ℝ) ≤ T p + √(2 * T p) + 56 := by
  obtain ⟨a, ha, g⟩ := choose_stride hn hp hN
  exact ⟨_, two hn hp ha, balance hn hp ha, g⟩

/-- The upper bound from counting unordered pairs of seed elements. -/
theorem square_bound (hp : p.Prime) (large : 27 ≤ p) :
    2 * Fidelity.m p ≤ (T p + √(2 * T p) + 56) * (T p + √(2 * T p) + 57) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl : 3 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 3 ≤ p by omega)
  let N := Nat.log 3 p - 2
  obtain ⟨C, hc, bal, up⟩ := optimized (show Nat.log 3 p = N + 2 by unfold N; omega)
    hp.one_lt (by unfold N; omega)
  have size : 2 ≤ (C + C).card := hc.trans Finset.card_le_card_add_self
  have hs := bal.add_self (by omega)
  rw [Fidelity.same_minimum hp (by omega)]
  have m : natMin p ≤ (C + C).card := Nat.sInf_le ⟨_, rfl, size, hs⟩
  have pre : 2 * (natMin p : ℝ) ≤ (C.card : ℝ) * (C.card + 1) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 m).trans (Lift.triangular C)
  exact pre.trans (mul_le_mul up (by linarith only [up]) (by positivity)
    (le_trans (by positivity) up))

/-- The two-gap construction gives upper coefficient `√2` for the unrestricted minimum. -/
theorem upper (hp : p.Prime) (large : 27 ≤ p) (ht : 256 ≤ T p) :
    Fidelity.m p - T p ^ 2 / 2 ≤ √2 * T p * √(T p) + 70 * T p := by
  have lo := square_bound hp large
  have h : 0 ≤ T p := by linarith
  have x := sq_sqrt (show 0 ≤ 2 * T p by positivity)
  have b : 10 * √(2 * T p) ≤ T p := by
    apply (sq_le_sq₀ (by positivity) h).mp
    nlinarith only [x, h, mul_le_mul_of_nonneg_right ht h]
  rw [mul_assoc, mul_comm (T p) (√(T p)), ← mul_assoc, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [lo, ht, x, b]

end Green27.Second
