/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Lower.Fit
public import Stability.Remainder
public import HFold.Unrestricted

@[expose] public section

/-!
# Effective lower bound and inverse theorem

`effective_lower` and `effective_inverse` use the same explicit index.
Theorems `index_grows` and `rate_vanishes` give the corresponding limits.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U bp ba bm smallB ub two dominates growth_explicit height rate_pos
  dyadic_window prime_size sizes_grow)
open Finset Real Filter
open scoped Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {p n t a : ℕ}

/-- Clearing denominators multiplies the radius, so its logarithm
pays the denominator and the previous radius additively. -/
lemma enough_rounds (ha : 5000 ≤ a) :
    1000000 * (big a) ^ 2 * B a ≤ B (B (a + 1552)) := by
  let b := 500 * (2 * rounds a + 6 + 1) + 10 * ht a
  have h : big a = B b := rfl
  rw [h, sq, ← ba]
  have f := ((show U 1000000 20 by decide).mul (ub (b + b))).mul (ub a)
  refine f.weaken ?_
  have g : b ≤ B (a + 1550) := by
    have c : U (2 * rounds a + 6 + 1) (a + 1539) :=
      (((two.mul (ub (a + 1536))).add (show U 6 3 by decide)).inc).weaken
    exact (((show U 500 9 by decide).mul c).add
      ((show U 10 4 by decide).mul (ub (a + 1024)))).weaken
  have ge := smallB (a + 1550)
  rw [show a + 1552 = a + 1550 + 2 by omega, ba]
  change _ ≤ B (a + 1550) * 4
  omega

/-- Accuracy available from the explicit prime lower bound. -/
def index (p : ℕ) := Nat.log 2 (Nat.log 2 (height p)) - 1552

lemma at_height (ha : 5000 ≤ index p) : B (B (index p + 1552)) ≤ height p := by
  have h : index p + 1552 ≤ Nat.log 2 (Nat.log 2 (height p)) := by
    unfold index at *
    omega
  have pos : 0 < Nat.log 2 (height p) := by
    by_contra! g
    rw [Nat.eq_zero_of_le_zero g] at h
    simp at h
  have pos' : 0 < height p := by
    by_contra! g
    rw [Nat.eq_zero_of_le_zero g] at pos
    simp at pos
  exact (bm ((bm h).trans (Nat.pow_log_le_self _ pos.ne'))).trans
    (Nat.pow_log_le_self _ pos'.ne')

/-- The same index works throughout the required range of set sizes. -/
theorem effective_fit (hp : p.Prime) (ha : 5000 ≤ index p)
    (down : Color.primeLowerConstant * (log p) ^ 2 ≤ n) (up : (n : ℝ) ≤ T p ^ 2) :
    (plan (index p) (Nat.log 2 n / 400)).ScaledFits p n (Dyadic.rate (index p)) := by
  let a := index p
  let t := Nat.log 2 n / 400
  have hf : ⌊Color.primeLowerConstant * (log p) ^ 2⌋₊ ≤ n :=
    Nat.floor_le_of_le down
  have low : B (B (a + 1552)) ≤ t := (at_height ha).trans
    (Nat.div_le_div_right (Nat.log_mono_right hf))
  have bigg := (enough_rounds ha).trans low
  have tall : 1000 * a ≤ t := by
    have b := dominates (show 40 ≤ a by unfold a; omega)
    have g := (bm (show a ≤ B (a + 1552) by have := smallB (a + 1552); omega)).trans low
    omega
  have tt : B 40 ≤ t := (bm (show 40 ≤ B (a + 1552) by
    have := smallB (a + 1552)
    change 5000 ≤ a at ha
    omega)).trans low
  have np : 0 < n := by
    by_contra! e
    have : t = 0 := by simp [t, Nat.eq_zero_of_le_zero e]
    exact (bp _).not_ge (tt.trans this.le)
  obtain ⟨lo, hi⟩ := dyadic_window np t rfl
  have S : Scale a t n p := ⟨ha, tall, growth_explicit tt, bigg, lo, hi, prime_size hp.pos lo up,
    dominates (by unfold a; omega)⟩
  exact S.fits (rate_pos ha) (by
    rw [Dyadic.rate, div_mul_cancel₀ _ (Nat.cast_pos.mpr (bp a) : (0 : ℝ) < B a).ne'])

/-- The new accuracy index tends to infinity with the modulus. -/
theorem index_grows : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [sizes_grow (B (400 * B (B (a + 1552))))] with p h
  have bot : 400 * B (B (a + 1552)) ≤ Nat.log 2 ⌊Color.primeLowerConstant * (log p) ^ 2⌋₊ :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_floor h)
  have g : B (B (a + 1552)) ≤ height p := by unfold height; omega
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) g
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) e
  unfold index
  omega

/-- Effective lower bound for the unrestricted minimum using the rescaled descent. -/
theorem effective_lower (hp : p.Prime) (p3 : 3 ≤ p) (ha : 5000 ≤ index p) :
    -(Dyadic.rate (index p) * T p ^ 2) ≤ Fidelity.m p - T p ^ 2 / 2 := by
  obtain ⟨A, eq, sz, nus⟩ := prime_minimum p hp p3
  rw [Fidelity.same_minimum hp p3, ← eq]
  have hr := rate_pos ha
  by_cases hi : (A.card : ℝ) ≤ T p ^ 2
  · have lo := Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) nus
    obtain ⟨profile⟩ := (effective_fit hp ha lo hi).profile hp (card_pos.mp (by omega)) nus
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have b := profile.lower (zmod_minFac hp) hr (by omega : 2 ≤ A.card) ((Fidelity.same_pairs A).mpr nus)
    change (1 / 2 - Dyadic.rate (index p)) * T p ^ 2 ≤ (A.card : ℝ) at b
    linarith only [b]
  linarith only [hi, mul_nonneg hr.le (sq_nonneg (T p)), sq_nonneg (T p)]

/-- A near-minimizer at the improved tolerance satisfies the finite inverse theorem. -/
theorem effective_inverse (hp : p.Prime) (ha : 5000 ≤ index p)
    {A : Finset (ZMod p)} (ne : A.Nonempty) (nus : NoUniqueSums A)
    {δ : ℝ} (hδ : Dyadic.rate (index p) ≤ δ) (tiny : δ ≤ 1 / 1000)
    (size : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2) : Shape A δ := by
  have hd := (rate_pos ha).trans_le hδ
  have lo := Color.prime_lower_explicit p hp A ne nus
  have hi : (A.card : ℝ) ≤ T p ^ 2 :=
    size.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
  obtain ⟨H⟩ := (effective_fit hp ha lo hi).profile hp ne nus
  have h : (1 + Dyadic.rate (index p)) * Profile.scale A.card * log 3 ≤
      (1 + δ) * Profile.scale A.card * log 3 := by
    unfold Profile.scale
    have := log_pos (by norm_num : (1 : ℝ) < 3)
    gcongr
  let H' : Profile p A δ := { H with limit := H.limit.trans h }
  exact inverse_finite H' hp ne nus hd tiny size

open Topology

/-- The relative error for the new index tends to zero. -/
theorem rate_vanishes : Tendsto (fun p => Dyadic.rate (index p)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).const_mul
    (600000 : ℝ)
  have g : Tendsto Dyadic.rate atTop (𝓝 0) := by
    change Tendsto (fun a => Dyadic.rate a) atTop (𝓝 0)
    simpa only [Dyadic.rate, B, pow_one, Nat.cast_pow, Nat.cast_ofNat,
      mul_zero, ← mul_div_assoc] using h
  exact g.comp index_grows

end
end Green27.Referee.Cleared
