/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.TrailCover
public import Staircase.M4Scores

@[expose] public section

open Finset Green27.Walk

namespace Green27.M4

variable {W α : Type*} [Fintype W] [Nonempty W] [Fintype α] [DecidableEq α]
  [Nonempty α] {r k : ℕ} {C : ℝ}

lemma flat_spread_of_counts (x : W → Fin r → α)
    (hcount : ∀ (s : Finset (Fin r)) b,
      ((univ.filter (agree x s b)).card : ℝ) * (Fintype.card α : ℝ)^s.card ≤
        C * (k : ℝ)^s.card * Fintype.card W) :
    Many.Spread (flat W) (flat α) x k C := by
  have h := slots_of_counts (flat α) x univ (k := k) (C := C) (by
    intro s _ b
    simp only [mass, flat, prod_const, inv_pow]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcount s b)
  exact fun s => h s (subset_univ _)

end Green27.M4
