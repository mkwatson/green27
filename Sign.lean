module
public import Sign.Cycle
public import Sign.Order

@[expose] public section

namespace Green27.Sign
open Referee Filter Finset Beat

/-- The requested eventual sign, with a specified positive coefficient. -/
def LinearLower (c : ℝ) : Prop :=
  ∀ᶠ p : ℕ in Fidelity.primesAtTop, c * T p ≤ Fidelity.m p - T p ^ 2 / 2

/-- The half-linear estimate from the first reduction. -/
def HalfLower : Prop := ∀ ε : ℝ, 0 < ε → LinearLower (1/2 - ε)

/-- A logarithmic lower bound would match the two-column upper bound in order. -/
def LogLower (c : ℝ) : Prop :=
  ∀ᶠ p : ℕ in Fidelity.primesAtTop,
    c * T p * Real.log (T p) ≤ Fidelity.m p - T p ^ 2 / 2

lemma levels (k : ℕ) : ∀ᶠ p : ℕ in atTop, k ≤ Nat.log 3 p := by
  filter_upwards [eventually_ge_atTop (3^k)] with p hp
  exact Nat.le_log_of_pow_le (by decide) hp

theorem minimum_model {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∃ A S : Finset (ZMod p), ∃ t,
      Fidelity.m p = (A.card:ℝ) ∧ Model A ε S t := by
  obtain ⟨δ,hd,h⟩ := reduction he
  have u := minimum_upper δ hd
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h u ⊢
  filter_upwards [h,u,eventually_ge_atTop 3] with p i up pp hp
  obtain ⟨A,eq,sz,ok⟩ := prime_minimum p hp pp
  specialize up hp
  have m : Fidelity.m p = (A.card:ℝ) := by rw [Fidelity.same_minimum hp pp,eq]
  rw [m] at up
  obtain ⟨S,t,q⟩ := i hp A (by omega) ok up
  exact ⟨A,S,t,m,q⟩

/-- Every fixed coefficient below 3/2 works uniformly over large primes. -/
theorem three_halves {ε : ℝ} (he : 0 < ε) : LinearLower (3/2-ε) := by
  let η := min (ε/2) 1
  have a : η ≤ 1 := min_le_right _ _
  have b : η ≤ ε/2 := min_le_left _ _
  unfold LinearLower
  filter_upwards [minimum_model (ε := η) (by unfold η; positivity)] with p h
  obtain ⟨A,S,t,m,q⟩ := h
  rw [m]
  refine le_trans ?_ (q.strong a)
  exact mul_le_mul_of_nonneg_right (by linarith only [b])
    ((Nat.cast_nonneg _).trans (Beat.log_le p))

theorem linear : LinearLower 1 := by
  simpa only [show (3/2:ℝ)-1/2=1 by norm_num] using
    three_halves (ε := 1/2) (by norm_num)

theorem half_lower : HalfLower := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := reduction he
  have u := minimum_upper δ hd
  unfold LinearLower
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h u ⊢
  filter_upwards [h,u,eventually_ge_atTop 3,levels (2^144)]
    with p i up pp big hp
  obtain ⟨A,eq,sz,ok⟩ := prime_minimum p hp pp
  specialize up hp
  rw [Fidelity.same_minimum hp pp, ← eq] at up ⊢
  obtain ⟨S,t,m⟩ := i hp A (by omega) ok up
  exact m.lower hp big

theorem positive_linear : LinearLower (1/4) := by
  simpa only [show (1/2:ℝ)-1/4=1/4 by norm_num] using
    half_lower (1/4) (by norm_num)

theorem sign_and_bounds :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      0 < Fidelity.m p - T p^2/2 ∧
      T p ≤ Fidelity.m p - T p^2/2 ∧
      Fidelity.m p - T p^2/2 ≤ (2*(Nat.log 2 (Nat.log 3 p):ℝ)+56)*T p := by
  have lo := linear
  unfold LinearLower at lo
  rw [Fidelity.primesAtTop, eventually_inf_principal] at lo ⊢
  filter_upwards [lo,eventually_ge_atTop (3^20)] with p l big hp
  have n : 20 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) big
  have q : (20:ℝ) ≤ T p := (show (20:ℝ) ≤ Nat.log 3 p by exact_mod_cast n).trans (Beat.log_le p)
  specialize l hp
  exact ⟨by linarith,by linarith,Beat.logarithmic hp n⟩

theorem repunit_bounds :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, Repunit p →
      T p ≤ Fidelity.m p - T p^2/2 ∧ Fidelity.m p - T p^2/2 ≤ 3*T p := by
  have h := sign_and_bounds
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [h,levels 6] with p k v hp
  exact fun r => ⟨(k hp).2.1, cycle_linear hp r
    ((show (6:ℝ) ≤ Nat.log 3 p by exact_mod_cast v).trans (Beat.log_le p))⟩

/-- Even eventual growth faster than every constant times T would
force a finite list of prime repunits in base -3. -/
theorem finite_of_superlinear
    (h : ∀ᶠ p : ℕ in Fidelity.primesAtTop, 3*T p < Fidelity.m p - T p^2/2) :
    Set.Finite {p : ℕ | p.Prime ∧ Repunit p} := by
  have r := repunit_bounds
  rw [Fidelity.primesAtTop, eventually_inf_principal] at r h
  obtain ⟨N,j⟩ := eventually_atTop.1 (r.and h)
  apply (Set.finite_Iio N).subset
  intro p m
  obtain ⟨hp,rep⟩ := m
  exact lt_of_not_ge fun n => ((j _ n).2 hp).not_ge (((j _ n).1 hp rep).2)

theorem finite_of_log_lower {c : ℝ} (pos : 0 < c) (h : LogLower c) :
    Set.Finite {p : ℕ | p.Prime ∧ Repunit p} := by
  apply finite_of_superlinear
  obtain ⟨k,kg⟩ := exists_nat_gt (Real.exp (3/c))
  unfold LogLower at h
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [levels k,h] with p v low hp
  have b : Real.exp (3/c) < T p :=
    kg.trans_le ((Nat.cast_le.mpr v).trans (Beat.log_le p))
  have tp : 0 < T p := (Real.exp_pos _).trans b
  have gt : 3 < Real.log (T p)*c := (div_lt_iff₀ pos).mp ((Real.lt_log_iff_exp_lt tp).2 b)
  apply lt_of_lt_of_le _ (low hp)
  nlinarith only [mul_lt_mul_of_pos_right gt tp]

/-- The order question reduces, up to an additive three-letter interval,
to the excess in the minimum size of a balanced seed. -/
theorem order_reduction {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      1 ≤ excess p ∧
      (excess p-5/2-ε)*T p ≤ Fidelity.m p - T p^2/2 ∧
      Fidelity.m p - T p^2/2 ≤ (excess p+1/2+ε)*T p := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have l : η ≤ 1/2 := min_le_right _ _
  have h := minimum_model hη
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [h,levels 20,tendsto_atTop.mp Beat.grows 10,
    Beat.grows.eventually (cheap hη)] with p r big hk ksmall hp
  let k := Nat.log 2 (Nat.log 3 p)
  change (loss k:ℝ) ≤ η * 2^k at ksmall
  have l2 : (2:ℝ)^k ≤ T p := le_trans (by
    exact_mod_cast Nat.pow_log_le_self 2 (show Nat.log 3 p ≠ 0 by omega)) (Beat.log_le p)
  have b := ksmall.trans (mul_le_mul_of_nonneg_left l2 hη.le)
  obtain ⟨A,S,t,m,q⟩ := r hp
  obtain ⟨e,up⟩ := upper_by_seed hp big (show k=_ from rfl) hk
  have lo := lower_by_seed hp big (show k=_ from rfl) hk l m q
  have a := mul_le_mul_of_nonneg_right (show η ≤ ε/2 from min_le_left _ _)
    (show 0 ≤ T p from (by positivity : (0:ℝ) ≤ 2^k).trans l2)
  exact ⟨e,by nlinarith only [a,b,lo],by nlinarith only [a,b,up,Nat.cast_nonneg (α := ℝ) (loss k)]⟩

/-- Integrality improves the lower estimate near the bottom of each
interval between two consecutive powers of three. -/
theorem rounded {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      ((Nat.log 3 p : ℝ)+2)*((Nat.log 3 p : ℝ)+3)/2 ≤ Fidelity.m p + ε*T p := by
  let η := min (ε/6) 1
  have hη : 0 < η := by unfold η; positivity
  have small : η ≤ 1 := min_le_right _ _
  have cost : η ≤ ε/6 := min_le_left _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (6/ε)
  have h := minimum_model hη
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [h,levels N,eventually_ge_atTop 4] with p r big pp hp
  obtain ⟨A,S,t,m,_,_,_,_,_,long,_,_,rough⟩ := r hp
  let L := Nat.log 3 p
  have pw : 3^L < p := by
    refine lt_of_le_of_ne (Nat.pow_log_le_self 3 hp.ne_zero) ?_
    intro eq
    have k : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3^L by rw [eq])
    exact Nat.not_dvd_of_pos_of_lt (by decide) pp k
  have low : (L:ℝ) < T p := by
    have b := Real.log_lt_log (by positivity : (0:ℝ)<3^L)
      (show (3:ℝ)^L < p by exact_mod_cast pw)
    rw [Real.log_pow] at b
    exact (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr b
  have high : T p < (L:ℝ)+1 := (log_sandwich hp).2
  have i : L+1 < S.card := by
    exact_mod_cast (show (L:ℝ)+1 < S.card from (add_lt_add_left low 1).trans_le long)
  have j : (L:ℝ)+2 ≤ S.card := by exact_mod_cast (show L+2 ≤ S.card by omega)
  have tp : 0 ≤ T p := (Nat.cast_nonneg _).trans low.le
  have large : 6 ≤ ε*T p := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp (hN.trans_le ((Nat.cast_le.mpr big).trans low.le))).le
  have d := mul_le_mul_of_nonneg_right (sub_le_sub_left j (T p))
    (sub_nonneg.mpr (mul_le_of_le_one_left tp small))
  have u := mul_le_mul_of_nonneg_right low.le (mul_nonneg hη.le tp)
  have v := mul_nonneg (show 0 ≤ T p - L by linarith only [low])
    (show 0 ≤ (L:ℝ)+2-T p by linarith only [high])
  rw [m]
  change ((L:ℝ)+2)*(L+3)/2 ≤ _
  nlinarith only [rough,large,d,u,v,low,mul_le_mul_of_nonneg_right cost tp]

/-- A matching second term on prime repunits in base -3. This statement
does not require the family to be infinite. -/
theorem repunit_asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ n : ℕ, Odd n → 4*p=3^n+1 →
      (n:ℝ)*(n+1)/2 - ε*T p ≤ Fidelity.m p ∧ Fidelity.m p ≤ (n:ℝ)*(n+1)/2 := by
  have h := rounded he
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h ⊢
  filter_upwards [h,eventually_ge_atTop 4] with p low pp hp n odd eq
  have e : (0 : ZMod p) = (3 : ZMod p)^n+1 := by
    simpa using congrArg (fun x : ℕ => (x : ZMod p)) eq
  have per : (-3 : ZMod p)^n = 1 := by
    rw [odd.neg_pow]
    linear_combination e
  have top := cycle_bound hp pp odd.pos per
  have j : n ≤ Nat.log 3 p + 2 := by
    by_contra! bad
    have u := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    have v := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show Nat.log 3 p + 1 + 2 ≤ n by omega)
    rw [pow_add] at v
    omega
  have small : (n:ℝ) ≤ (Nat.log 3 p : ℝ)+2 := by exact_mod_cast j
  have z := mul_le_mul small (add_le_add_left small 1) (by positivity) (by positivity)
  constructor
  · linarith only [z,low hp]
  linarith only [top]

/-- The minimum balanced seed determines the second term to relative
error tending to zero, even when the seed excess stays bounded. -/
theorem seed_asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      (1-ε)*(excess p+1/2)*T p ≤ Fidelity.m p - T p^2/2 ∧
      Fidelity.m p - T p^2/2 ≤ (1+ε)*(excess p+1/2)*T p := by
  let η := min (ε/4) (1/4)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (3/η)
  have cost : 3 ≤ η*n := by rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hn).le
  have h := minimum_model hη
  have u := order_reduction he
  rw [Fidelity.primesAtTop, eventually_inf_principal] at h u ⊢
  filter_upwards [h,u,levels (2*3^(n+3))] with p r ord big hp
  obtain ⟨A,S,t,m,q⟩ := r hp
  obtain ⟨one,_,up⟩ := ord hp
  have tp : 0 ≤ T p := (Nat.cast_nonneg _).trans (Beat.log_le p)
  constructor
  · rw [m]
    apply le_trans _ (q.relative hp hη (min_le_right _ _) cost big)
    apply mul_le_mul_of_nonneg_right _ tp
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ excess p+1/2 by linarith)
    linarith only [show η ≤ ε/4 from min_le_left _ _]
  apply up.trans
  apply mul_le_mul_of_nonneg_right _ tp
  nlinarith only [he,mul_le_mul_of_nonneg_left one he.le]

end Green27.Sign
