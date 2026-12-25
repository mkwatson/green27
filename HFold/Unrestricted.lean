/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Fit
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Choosing the scales and passing to the official real infimum. The
accuracy index is chosen first, independent of the prime and the set. -/
namespace Green27.Referee.Dyadic
open Finset Real Filter Asymptotics Topology
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
variable {a t n p : ℕ} {ε : ℝ}

lemma exponential (m k : ℕ) : ∀ᶠ t : ℕ in atTop, (m*t)^k ≤ B t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).const_mul
    ((m:ℝ)^k)
  filter_upwards [h.eventually (gt_mem_nhds (by simp : (m:ℝ)^k*0 < 1))] with t ht
  change (m:ℝ)^k * ((t:ℝ)^k / 2^t) < 1 at ht
  rw [← mul_div_assoc, ← mul_pow, div_lt_iff₀ (by positivity), one_mul] at ht
  unfold B
  exact_mod_cast ht.le

lemma accuracy (he : 0 < ε) :
    ∃ a : ℕ, 5000 ≤ a ∧ 10000000*a ≤ B a ∧ 600000*(a:ℝ) ≤ ε*(B a:ℝ) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)).const_mul
    (600000:ℝ)
  obtain ⟨a, ha, large, small⟩ := ((eventually_ge_atTop 5000).and
    ((exponential 10000000 1).and
      (h.eventually (gt_mem_nhds (by simpa using he : (600000:ℝ)*0 < ε))))).exists
  refine ⟨a, ha, by simpa using large, ?_⟩
  change (600000:ℝ)*((a:ℝ)^1/2^a) < ε at small
  rw [pow_one, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at small
  simpa only [B, Nat.cast_pow, Nat.cast_ofNat] using small.le

lemma dyadic_window (np : 0 < n) (t : ℕ) (eq : t = Nat.log 2 n / 400) :
    B (400*t) ≤ n ∧ n < B (400*(t+1)) := by
  have k : 400*t ≤ Nat.log 2 n ∧ Nat.log 2 n < 400*(t+1) := by omega
  exact ⟨(bm k.1).trans (Nat.pow_log_le_self _ np.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le (bm k.2)⟩

lemma prime_size (pp : 0 < p) (lo : B (400*t) ≤ n)
    (up : (n:ℝ) ≤ (log p/log 3)^2) : B (unit t) < p := by
  have sq : unit t ^ 2 ≤ n := by
    rw [unit, sq, ← ba, show 200*t+200*t=400*t by omega]
    exact lo
  have lp := log_natCast_nonneg p
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have le : (unit t:ℝ) ≤ log p/log 3 := by
    have sl : (unit t:ℝ)^2 ≤ n := by exact_mod_cast sq
    exact le_of_sq_le_sq (sl.trans up) (div_nonneg lp l3.le)
  have lt := (mul_lt_mul_of_pos_left (log_lt_log (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) < 3)) (Nat.cast_pos.mpr (show 0 < unit t from bp _))).trans_le
    ((le_div_iff₀ l3).mp le)
  have lg : log (B (unit t):ℝ) < log p := by
    rw [B, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    exact lt
  exact Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr (bp _)) (Nat.cast_pos.mpr pp)).mp lg)

lemma sizes_grow (N : ℕ) :
    ∀ᶠ p : ℕ in atTop, (N:ℝ) ≤ Color.primeLowerConstant*(log p)^2 := by
  have h : Tendsto (fun p : ℕ => log p) atTop atTop :=
    Real.tendsto_log_atTop.comp (show Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop from by
      apply tendsto_atTop.2
      intro R
      obtain ⟨m, hm⟩ := exists_nat_gt R
      filter_upwards [eventually_ge_atTop m] with j hj
      exact hm.le.trans (Nat.cast_le.mpr hj))
  filter_upwards [h.eventually (eventually_ge_atTop ((N:ℝ)/Color.primeLowerConstant)),
    h.eventually (eventually_ge_atTop 1)] with p low one
  change (N:ℝ)/Color.primeLowerConstant ≤ log p at low
  change 1 ≤ log p at one
  exact (div_le_iff₀' Color.primeLowerConstant_pos).mp (low.trans
    (by nlinarith only [one]))

theorem parameters_exist : Arithmetic := by
  intro ε he
  obtain ⟨a, ha, large, tiny⟩ := accuracy he
  obtain ⟨T, ht⟩ := eventually_atTop.mp ((eventually_ge_atTop (1000*a)).and
    ((exponential 1000000 500).and (eventually_ge_atTop (1000000*(big a)^2*B a))))
  filter_upwards [sizes_grow (B (400*T)), eventually_ge_atTop 1] with p bigP pp
  intro n down up
  have nl : B (400*T) ≤ n := Nat.cast_le.mp (bigP.trans down)
  let t := Nat.log 2 n / 400
  have tl : T ≤ t := by
    have g := Nat.le_log_of_pow_le (by decide : 1 < 2) nl
    unfold t
    omega
  obtain ⟨tall, growth, huge⟩ := ht t tl
  obtain ⟨lo, hi⟩ := dyadic_window ((bp _).trans_le nl) t rfl
  have H : Scale a t n p := ⟨ha, tall, growth, huge, lo, hi, prime_size pp lo up, large⟩
  exact ⟨_, H.fits he tiny⟩

end
end Green27.Referee.Dyadic

namespace Green27.Referee
open Finset Real Filter Asymptotics
open scoped Pointwise
noncomputable section

/-- The lower bound holds for every qualifying set at all sufficiently
large primes. No additive structure is assumed for the set. -/
theorem unrestricted_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p), 2 ≤ A.card →
      HasNoUniqueRepresentation A → (1/2-ε)*(log p/log 3)^2 ≤ (A.card:ℝ) := by
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [Dyadic.parameters_exist ε he] with p fit hp
  intro A sz ok
  by_cases hi : (A.card:ℝ) ≤ (log p/log 3)^2
  · have nus := (Fidelity.same_pairs A).mp ok
    have lo := Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) nus
    obtain ⟨_, H⟩ := fit A.card lo hi
    let _ : NeZero p := ⟨hp.ne_zero⟩
    exact finite_lower (zmod_minFac hp) sz ok he H
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [he])) (not_le.mp hi).le

theorem minimum_lower (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, (1/2-ε)*(log p/log 3)^2 ≤ Fidelity.m p := by
  have h := unrestricted_lower ε he
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [h, eventually_ge_atTop 3] with p bound h3 pr
  obtain ⟨A, eq, sz, nus⟩ := prime_minimum p pr h3
  rw [Fidelity.same_minimum pr h3, ← eq]
  exact bound pr A (by omega) ((Fidelity.same_pairs A).mpr nus)

/-- Use the upper witness directly. No restricted lower bound is needed. -/
theorem minimum_upper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, Fidelity.m p ≤ (1/2+ε)*(log p/log 3)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (exp ((1002/ε)^2*log 3))
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 81, eventually_ge_atTop N] with p large n hp
  obtain ⟨C, ⟨x, hx⟩, nus, le⟩ := Half.square_upper p large
  have xx := add_mem_add hx hx
  obtain ⟨u, hu, v, _, eq, diff⟩ := nus _ xx _ xx
  have ne : x+x ≠ u := fun f => diff (.inl ⟨f, add_left_cancel (by rwa [← f] at eq)⟩)
  have sz : 2 ≤ (C+C).card := one_lt_card.mpr ⟨_, xx, _, hu, ne⟩
  rw [Fidelity.same_minimum hp (by omega)]
  apply le_trans (Nat.cast_le.mpr (show Green27.natMin p ≤ (C+C).card from
    Nat.sInf_le ⟨C+C, rfl, sz, nus⟩))
  apply le.trans
  let T := log p/log 3
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have ht : (1002/ε)^2 ≤ T := by
    apply (le_div_iff₀ h3).mpr
    have lp := log_le_log (exp_pos _) (hN.le.trans (Nat.cast_le.mpr n))
    rwa [log_exp] at lp
  have ht0 := (sq_nonneg _).trans ht
  have h4 : 1002 ≤ √T * ε := (div_le_iff₀ he).mp (le_sqrt_of_sq_le ht)
  have h := mul_le_mul_of_nonneg_right h4 (mul_nonneg ht0 (sqrt_nonneg T))
  change 1/2*T^2 + 1002*T*√T ≤ (1/2+ε)*T^2
  linarith only [h, congrArg (fun z => ε*T*z) (sq_sqrt ht0)]

/-- The Green 27 equivalence with the real infimum and prime filter. -/
theorem green27 : Fidelity.answer ~[Fidelity.primesAtTop] Fidelity.m := by
  apply IsEquivalent.symm
  apply IsLittleO.of_bound
  intro ε he
  have hp : 0 < ε/2 := by positivity
  filter_upwards [minimum_lower _ hp, minimum_upper _ hp] with p lo hi
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ Fidelity.answer p by unfold Fidelity.answer; positivity)]
  unfold Fidelity.answer
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

end
end Green27.Referee
