/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import HFold.Powers
public import Stability.Inverse
import HFold.Unrestricted

@[expose] public section

/-!
# Explicit error bounds for the minimum and the inverse theorem

## Main results

* `Dyadic.effective_lower` bounds the deficit below half the square of the base-three logarithm.
* `Dyadic.effective_inverse` uses the same rate for the inverse theorem.
* `second_upper` bounds the excess by `2 * T p * √(T p) + 70 * T p`.
-/

namespace Green27.Referee

open Finset Real Filter

noncomputable section

namespace Dyadic

variable {p n t a : ℕ}

lemma dominates (ha : 40 ≤ a) : 10000000 * a ≤ B a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [ba]
    change _ ≤ B a * 2
    omega

lemma growth_explicit (large : B 40 ≤ t) : (1000000 * t) ^ 500 ≤ B t := by
  let j := Nat.log 2 t
  have hj : 40 ≤ j := Nat.le_log_of_pow_le (by decide) large
  have ht : B j ≤ t := Nat.pow_log_le_self _ ((bp _).trans_le large).ne'
  have top : t ≤ B (j + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have b : U 1000000 20 := by decide
  have h := dominates hj
  exact ((b.mul ((ub _).pre top)).pow 500).weaken (by omega)

lemma enough_rounds (ha : 5000 ≤ a) :
    1000000 * (big a) ^ 2 * B a ≤ B (B (90 * a + 10)) := by
  have h : big a = B (10 * ht a * (2 * rounds a + 7)) := by
    unfold big mult factor B
    rw [← pow_mul]
  rw [h, sq, ← ba]
  have f := ((show U 1000000 20 by decide).mul
    (ub (10 * ht a * (2 * rounds a + 7) + 10 * ht a * (2 * rounds a + 7)))).mul (ub a)
  refine f.weaken ?_
  have g : 10 * ht a * (2 * rounds a + 7) ≤ B (90 * a + 8) := by
    have c : U (2 * rounds a + 7) (50 * a + 4) :=
      ((two.mul (ub (50 * a))).add (show U 7 3 by decide)).weaken (by omega)
    exact (((show U 10 4 by decide).mul (ub (40 * a))).mul c).weaken (by omega)
  have ge := smallB (90 * a + 8)
  rw [show 90 * a + 10 = 90 * a + 8 + 2 by omega, ba]
  change _ ≤ B (90 * a + 8) * 4
  omega

/-- A lower bound on the dyadic scale of an admissible set, computed from the prime alone. -/
def height (p : ℕ) := Nat.log 2 ⌊Color.primeLowerConstant * (log p) ^ 2⌋₊ / 400

/-- Accuracy index obtained by taking two integer logarithms of the height. -/
def index (p : ℕ) := (Nat.log 2 (Nat.log 2 (height p)) - 10) / 90

/-- The relative error `600000 * a / 2 ^ a` at index `a`. -/
def rate (a : ℕ) := 600000 * (a : ℝ) / (B a : ℝ)

lemma at_height (ha : 5000 ≤ index p) : B (B (90 * index p + 10)) ≤ height p := by
  have h : 90 * index p + 10 ≤ Nat.log 2 (Nat.log 2 (height p)) := by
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

lemma rate_pos (ha : 5000 ≤ a) : 0 < rate a := by
  have : 0 < a := by omega
  have := bp a
  unfold rate
  positivity

/-- The same accuracy index works throughout the interval of admissible sizes up to `T p ^ 2`. -/
theorem effective_fit (hp : p.Prime) (ha : 5000 ≤ index p)
    (down : Color.primeLowerConstant * (log p) ^ 2 ≤ n) (up : (n : ℝ) ≤ T p ^ 2) :
    (plan (index p) (Nat.log 2 n / 400)).Fits p n (rate (index p)) := by
  let a := index p
  let t := Nat.log 2 n / 400
  have hf : ⌊Color.primeLowerConstant * (log p) ^ 2⌋₊ ≤ n :=
    Nat.floor_le_of_le down
  have low : B (B (90 * a + 10)) ≤ t := (at_height ha).trans
    (Nat.div_le_div_right (Nat.log_mono_right hf))
  have bigg := (enough_rounds ha).trans low
  have tall : 1000 * a ≤ t := by
    have b := dominates (show 40 ≤ a by unfold a; omega)
    have g := (bm (show a ≤ B (90 * a + 10) by have := smallB (90 * a + 10); omega)).trans low
    omega
  have tt : B 40 ≤ t := (bm (show 40 ≤ B (90 * a + 10) by
    have := smallB (90 * a + 10)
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
    rw [rate, div_mul_cancel₀ _ (Nat.cast_pos.mpr (bp a) : (0 : ℝ) < B a).ne'])

/-- The accuracy index tends to infinity with the modulus. -/
theorem index_grows : Tendsto index atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [sizes_grow (B (400 * B (B (90 * a + 10))))] with p h
  have bot : 400 * B (B (90 * a + 10)) ≤ Nat.log 2 ⌊Color.primeLowerConstant * (log p) ^ 2⌋₊ :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_floor h)
  have g : B (B (90 * a + 10)) ≤ height p := by unfold height; omega
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) g
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) e
  unfold index
  omega

/-- Once the index reaches 5000, the deficit below `T p ^ 2 / 2` is at most `rate (index p) * T
p ^ 2`. -/
theorem effective_lower (hp : p.Prime) (p3 : 3 ≤ p) (ha : 5000 ≤ index p) :
    -(rate (index p) * T p ^ 2) ≤ Fidelity.m p - T p ^ 2 / 2 := by
  obtain ⟨A, eq, sz, nus⟩ := prime_minimum p hp p3
  rw [Fidelity.same_minimum hp p3, ← eq]
  have hr := rate_pos ha
  by_cases hi : (A.card : ℝ) ≤ T p ^ 2
  · have lo := Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) nus
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have b := finite_lower (zmod_minFac hp) (by omega : 2 ≤ A.card) ((Fidelity.same_pairs A).mpr nus)
      hr (effective_fit hp ha lo hi)
    change (1 / 2 - rate (index p)) * T p ^ 2 ≤ (A.card : ℝ) at b
    linarith only [b]
  linarith only [hi, mul_nonneg hr.le (sq_nonneg (T p)), sq_nonneg (T p)]

/-- Above the index threshold, the finite inverse theorem holds for every tolerance between
`rate (index p)` and `1 / 1000`. -/
theorem effective_inverse (hp : p.Prime) (ha : 5000 ≤ index p)
    {A : Finset (ZMod p)} (ne : A.Nonempty) (nus : NoUniqueSums A)
    {δ : ℝ} (hδ : rate (index p) ≤ δ) (tiny : δ ≤ 1 / 1000)
    (size : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2) : Shape A δ := by
  have hd := (rate_pos ha).trans_le hδ
  have lo := Color.prime_lower_explicit p hp A ne nus
  have hi : (A.card : ℝ) ≤ T p ^ 2 :=
    size.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨H⟩ := (effective_fit hp ha lo hi).profile (zmod_minFac hp) ne nus
  have h : (1 + rate (index p)) * Profile.scale A.card * log 3 ≤
      (1 + δ) * Profile.scale A.card * log 3 := by
    unfold Profile.scale
    have := log_pos (by norm_num : (1 : ℝ) < 3)
    gcongr
  let H' : Profile p A δ := { H with limit := H.limit.trans h }
  exact inverse_finite H' hp ne nus hd tiny size

end Dyadic

open HFold

private lemma remainder_bound {p M n : ℕ} (ht : 256 ≤ T p)
    (hM : (M : ℝ) ≤ T p + 2 * √(T p) + 54)
    (low : 2 * (n : ℝ) ≤ (M : ℝ) * (M + 1)) :
    (n : ℝ) - T p ^ 2 / 2 ≤ 2 * T p * √(T p) + 70 * T p := by
  have hi := mul_le_mul hM (add_le_add_left hM 1) (by positivity)
      (by linarith only [ht, sqrt_nonneg (T p)])
  have h1 : 16 ≤ √(T p) := le_sqrt_of_sq_le (by linarith only [ht])
  have h2 := sq_sqrt (show 0 ≤ T p by linarith only [ht])
  have h3 : 16 * √(T p) ≤ T p := by nlinarith only [h1, h2]
  linarith only [low, hi, h2, h3, ht]

/-- For `T p ≥ 256`, count unordered pairs in Li’s construction to bound the excess
above `T p ^ 2 / 2`. -/
theorem second_upper {p : ℕ} (hp : p.Prime) (large : 81 ≤ p) (ht : 256 ≤ T p) :
    Fidelity.m p - T p ^ 2 / 2 ≤ 2 * T p * √(T p) + 70 * T p := by
  have hl : 4 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
  let N := Nat.log 3 p - 2
  have hn : Nat.log 3 p = N + 2 := by unfold N; omega
  let k := Nat.sqrt N + 1
  have hk : 2 ≤ k := Nat.succ_le_succ (Nat.sqrt_pos.mpr (by omega))
  have hc := bigA_card_ge (show 0 < 1 by decide) hn (by omega) hk
  have hw := bigA_noUniqueSumsH (show 0 < 1 by decide) hn (by omega) hk
  have hb := bigA_card 1 hn (by omega) hk
  rw [Fidelity.same_minimum hp (by omega)]
  have hmin : natMin p ≤ (bigA p N k 1).card :=
    Nat.sInf_le ⟨_, rfl, hc, (noUniqueSumsH_two_iff _).mp hw⟩
  have ht' : (Nat.log 3 p : ℝ) ≤ T p := by
    simpa only [Nat.cast_ofNat, logb, T] using Real.natLog_le_logb p 3
  have hN : (N : ℝ) + 2 ≤ T p := by
    rw [hn] at ht'
    push_cast at ht'
    exact ht'
  have hq : N / k ≤ Nat.sqrt N := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr (Nat.lt_succ_sqrt N)
    omega
  have hroot : (Nat.sqrt N : ℝ) ≤ √(T p) :=
    le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' N)
      (by linarith only [hN] : (N : ℝ) ≤ T p))
  let M := k + (N / k + 1) + 53 + (N / 1 + 1)
  have hM : (M : ℝ) ≤ T p + 2 * √(T p) + 54 := by
    have e : M ≤ N + 2 * Nat.sqrt N + 56 := by
      have hke : k = Nat.sqrt N + 1 := rfl
      unfold M
      rw [Nat.div_one]
      omega
    have g := Nat.cast_le (α := ℝ) |>.mpr e
    push_cast at g
    linarith only [g, hroot, hN]
  have low : 2 * (natMin p : ℝ) ≤ (M : ℝ) * (M + 1) := by
    rw [one_mul] at hb
    exact_mod_cast (Nat.mul_le_mul_left 2 hmin).trans hb
  exact remainder_bound ht hM low

end
end Green27.Referee
