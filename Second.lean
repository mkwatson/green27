/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability
public import Second.Lower.Remainder
public import Second.Barrier
public import Second.Charge
public import Second.Finite
public import Second.Sharp

@[expose] public section

/-!
# Second-order bounds for Green's Problem 27

Theorem `two_sided` gives the explicit inequalities for the unrestricted minimum.
Theorem `eventually_two_sided` combines their thresholds along the primes.
-/

namespace Green27.Second

open Real Referee Filter
set_option Elab.async false

/-- Explicit lower and upper bounds for the unrestricted minimum at their joint threshold. -/
theorem two_sided {p : ℕ} (hp : p.Prime) (large : 3 ≤ p)
    (ht : 160003 ≤ Nat.log 3 p) (ha : 5000 ≤ Cleared.index p) :
    -(Dyadic.rate (Cleared.index p) * T p ^ 2) ≤ Fidelity.m p - T p ^ 2 / 2 ∧
    Fidelity.m p - T p ^ 2 / 2 ≤ T p * √(T p) + 3 * T p * √(√(T p)) + 163 * T p :=
  ⟨Cleared.effective_lower hp large ha, Cycle.upper hp ht⟩

private lemma log_large (n : ℕ) : ∀ᶠ p : ℕ in atTop, n ≤ Nat.log 3 p := by
  filter_upwards [eventually_ge_atTop (3 ^ n)] with p h
  exact Nat.le_log_of_pow_le (by decide) h

/-- Both estimates hold simultaneously for all sufficiently large primes. -/
theorem eventually_two_sided :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      -(Dyadic.rate (Cleared.index p) * T p ^ 2) ≤ Fidelity.m p - T p ^ 2 / 2 ∧
      Fidelity.m p - T p ^ 2 / 2 ≤ T p * √(T p) + 3 * T p * √(√(T p)) + 163 * T p := by
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 3, log_large 160003,
    tendsto_atTop.mp Cleared.index_grows 5000] with p h k e pr
  exact two_sided pr h k e

end Green27.Second
