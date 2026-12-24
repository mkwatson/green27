/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Pairings
public import Stability.Pruning
public import Stability.Remainder
public import Stability.Ternary
import HFold.Unrestricted

@[expose] public section

/-!
# Stability for sets with no unique sums

## Main results

* `stability` approximates a near-minimizer by a translate of `C + C` with `C ⊆ A` progression-free.
* `minimum_inverse` gives approximate ternary relations for every minimizer.
* `Dyadic.rate_vanishes` shows that the explicit relative error tends to zero.
-/

namespace Green27.Referee

open Finset Real Filter Topology
open scoped Pointwise

noncomputable section

/-- The relative error in the effective lower bound tends to zero. -/
theorem Dyadic.rate_vanishes : Tendsto (fun p => Dyadic.rate (Dyadic.index p)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).const_mul
    (600000 : ℝ)
  have g : Tendsto Dyadic.rate atTop (𝓝 0) := by
    change Tendsto (fun a => Dyadic.rate a) atTop (𝓝 0)
    simpa only [Dyadic.rate, Dyadic.B, pow_one, Nat.cast_pow, Nat.cast_ofNat,
      mul_zero, ← mul_div_assoc] using h
  exact g.comp Dyadic.index_grows

/-- For sufficiently large primes, every minimum set admits a ternary model. -/
theorem minimum_inverse (δ : ℝ) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p),
      2 ≤ A.card → NoUniqueSums A → A.card = natMin p → TernaryModel A δ := by
  have i := ternary_inverse δ hd tiny
  have u := minimum_upper δ hd
  rw [Fidelity.primesAtTop, eventually_inf_principal] at i u ⊢
  filter_upwards [i, u, eventually_ge_atTop 3] with p hi hu hp pr
  intro A sz ok eq
  have up := hu pr
  rw [Fidelity.same_minimum pr hp, ← eq] at up
  exact hi pr A sz ((Fidelity.same_pairs A).mpr ok) up

/-- For large primes, every near-minimizer is close to a translate of `C + C` for some
progression-free subset `C` of the near-minimizer. -/
theorem stability (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p),
      2 ≤ A.card → HasNoUniqueRepresentation A → (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 →
      ∃ C ⊆ A, ∃ t : ZMod p, (1 - ε) * T p ≤ C.card ∧ (C.card : ℝ) ≤ (1 + ε) * T p ∧
        (distance A (Lift.square C t) : ℝ) ≤ ε * T p ^ 2 ∧
        (1 / 2 - ε) * T p ^ 2 ≤ ((C + C).card : ℝ) ∧
        (∀ x ∈ C, ∀ u ∈ C, ∀ v ∈ C, x + x = u + v → u = x ∧ v = x) := by
  let δ := min (ε / 3200) (1 / 1000)
  have hd : 0 < δ := by unfold δ; positivity
  have small : δ ≤ 1 / 1000 := min_le_right _ _
  have le : δ ≤ ε / 3200 := min_le_left _ _
  refine ⟨δ, hd, ?_⟩
  filter_upwards [ternary_inverse δ hd small, unrestricted_lower δ hd] with p h lower
  intro A sz ok size
  obtain ⟨C, ca, W, _, t, _, _, cw, lc, ws, d, rigid, _⟩ := (h A sz ok size).core hd small
  have tp : 0 ≤ T p := div_nonneg (log_natCast_nonneg p) (log_nonneg (by norm_num))
  refine ⟨C, ca, t, (mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - 532 * δ) tp).trans lc,
    (Nat.cast_le.mpr (card_le_card cw)).trans (ws.trans ?_), d.trans ?_, ?_,
    fun x hx u hu v hv => rigid x hx u (cw hu) v (cw hv)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) tp
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have g : A.card ≤ distance A (Lift.square C t) + (C + C).card := by
    have g1 := card_sdiff_add_card_inter A (Lift.square C t)
    have g2 : (A ∩ Lift.square C t).card ≤ (C + C).card :=
      (card_le_card inter_subset_right).trans card_image_le
    unfold distance
    omega
  have gt : (A.card : ℝ) ≤ distance A (Lift.square C t) + ((C + C).card : ℝ) := by exact_mod_cast g
  have lo : (1 / 2 - δ) * T p ^ 2 ≤ A.card := lower A sz ok
  linarith only [gt, lo, d, mul_le_mul_of_nonneg_right
    (show 2105 * δ ≤ ε by linarith) (sq_nonneg (T p))]

end
end Green27.Referee
