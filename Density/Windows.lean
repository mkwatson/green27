module
public import Sign
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

/-! A compact countable set can capture only a vanishing proportion
of the weight of the primes in a ternary interval. -/
namespace Green27.Term
open Finset Real Filter Chebyshev
open scoped Classical Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p
def window (N : ℕ) := (3*N).primesLE \ N.primesLE
def mantissa (p : ℕ) := (p:ℝ) / 3 ^ (Nat.log 3 p)
def DigitRestriction : Prop :=
  ∀ C : ℕ, ∃ K : Set ℝ, IsCompact K ∧ K.Countable ∧
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      Sign.seedMin p ≤ Nat.log 3 p + C → mantissa p ∈ K

variable {N n k : ℕ} {S : Finset ℕ} {t : ℝ}

lemma window_mem {p : ℕ} (h : p ∈ window N) : p.Prime ∧ N < p ∧ p ≤ 3*N := by
  obtain ⟨hi,lo⟩ := Finset.mem_sdiff.mp h
  obtain ⟨b,pr⟩ := Nat.mem_primesLE.mp hi
  exact ⟨pr,lt_of_not_ge fun l => lo (Nat.mem_primesLE.mpr ⟨l,pr⟩),b⟩

private lemma price (ht : 0 < t) (hk : k ≤ n) :
    log (n.choose k) ≤ n*t+k/t := by
  have b : t^k*(n.choose k : ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa using (single_le_sum (s := range (n+1))
      (f := fun i => t^i * (1:ℝ)^(n-i)*(n.choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  have pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h := log_le_log (by positivity) b
  rw [log_mul (by positivity) pos.ne',log_pow,log_pow] at h
  have a := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at a
  have u : log (t+1) ≤ t := by linarith [log_le_sub_one_of_pos (show 0<t+1 by positivity)]
  rw [div_eq_mul_inv]
  linarith only [h, mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k),Nat.cast_nonneg (α := ℝ) k]

private lemma charge (sub : S ⊆ window N) (hk : k ≤ n)
    (small : ∀ p ∈ S, k < p ∧ n-k < p ∧ p ≤ n) :
    mass S ≤ log (n.choose k) := by
  have nz := Nat.choose_pos hk
  have fact : S ⊆ (n.choose k).primeFactors := by
    intro p hp
    obtain ⟨a,b,c⟩ := small p hp
    have pr := (window_mem (sub hp)).1
    exact Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_choose a b c,nz.ne'⟩
  let F := (n.choose k).primeFactors
  have below : mass S ≤ ∑ p ∈ F, log p :=
    sum_le_sum_of_subset_of_nonneg fact (fun p hp _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le))
  have nonzero (p : ℕ) (hp : p ∈ F) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero
  apply below.trans
  rw [← log_prod nonzero,← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.mpr (prod_pos fun i hi =>
    (Nat.mem_primeFactors.mp hi).1.pos)) (Nat.cast_le.mpr
      (Nat.le_of_dvd nz (Nat.prod_primeFactors_dvd _)))

lemma interval (ht : 0 < t) (st : t ≤ 1) (large : 2 ≤ t^2*N)
    (sub : S ⊆ window N) (x : ℝ)
    (near : ∀ p ∈ S, (p:ℝ)/N ∈ Set.Ioo (x-t^2/4) (x+t^2/4)) :
    mass S ≤ 4*t*N := by
  have np : 0 < (N:ℝ) := by
    by_contra! a
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) a]
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp only [mass,sum_empty]; positivity
  let n := S.max' ne
  let a := S.min' ne
  let k := n+1-a
  have mn : n ∈ S := max'_mem _ _
  have ma : a ∈ S := min'_mem _ _
  obtain ⟨_,an,_⟩ := window_mem (sub ma)
  obtain ⟨_,_,nn⟩ := window_mem (sub mn)
  have ord : a ≤ n := min'_le _ n mn
  have k1 : k ≤ n := by unfold k; omega
  have kb : (k:ℝ) ≤ t^2*N := by
    have u := (lt_div_iff₀ np).mp (near a ma).1
    have v := (div_lt_iff₀ np).mp (near n mn).2
    have e : (k:ℝ)+a = n+1 := by exact_mod_cast (by unfold k; omega : k+a=n+1)
    linarith
  have kn : k ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact kb.trans (mul_le_of_le_one_left np.le (by nlinarith))
  have bb := charge sub k1 (fun p hp => by
    have low := (window_mem (sub hp)).2.1
    have a1 : a ≤ p := min'_le _ _ hp
    have a2 : p ≤ n := le_max' _ _ hp
    unfold k at *
    omega)
  have u := (div_le_iff₀ ht).mpr (show (k:ℝ) ≤ t*N*t by nlinarith only [kb])
  have v : (n:ℝ) ≤ 3*N := by exact_mod_cast nn
  exact (bb.trans (price ht k1)).trans (by linarith only [u,mul_le_mul_of_nonneg_right v ht.le])

/-- A compact countable set of mantissas captures arbitrarily little
logarithmic prime weight in a sufficiently large ternary interval. -/
theorem sparse_window {K : Set ℝ} (hc : IsCompact K) (ct : K.Countable)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ window N, (∀ p ∈ S, (p:ℝ)/N ∈ K) →
      mass S ≤ ε*N := by
  let _ := ct.toEncodable
  obtain ⟨a,apos,c,summ,cs⟩ := posSumOfEncodable (show 0 < min (ε/4) 1 by positivity) K
  let U (i : K) := Set.Ioo (i.val - (a i)^2/4) (i.val + (a i)^2/4)
  have cover : K ⊆ ⋃ i : K, U i := by
    intro x hx
    let i : K := ⟨x,hx⟩
    have v : 0 < (a i)^2/4 := by have := apos i; positivity
    exact Set.mem_iUnion.mpr ⟨i,sub_lt_self _ v,lt_add_of_pos_right _ v⟩
  obtain ⟨I,cov⟩ := hc.elim_finite_subcover U (fun _ => isOpen_Ioo) cover
  have total : ∑ i ∈ I, a i ≤ min (ε/4) 1 :=
    (sum_le_hasSum I (fun i _ => (apos i).le) summ).trans cs
  have eventually (i : K) : ∀ᶠ N : ℕ in atTop, 2 ≤ (a i)^2*N := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/(a i)^2)
    filter_upwards [eventually_ge_atTop n] with N g
    have := apos i
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (hn.trans_le (Nat.cast_le.mpr g))).le
  have all : ∀ᶠ N : ℕ in atTop, ∀ i ∈ I, 2 ≤ (a i)^2*N := by
    simpa only [Subtype.forall] using
      (eventually_all.mpr (fun i : I => eventually i.val))
  filter_upwards [all] with N large S sub inside
  let A (i : K) := S.filter fun p : ℕ => (p:ℝ)/N ∈ U i
  have chargeAll : mass S ≤ ∑ i ∈ I, mass (A i) := by
    unfold mass A
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cov (inside _ hp))
    have pos : 0 ≤ log p := log_nonneg (by exact_mod_cast (window_mem (sub hp)).1.one_lt.le)
    simpa only [ite_eq_left hit] using single_le_sum (s := I)
      (f := fun j => if (p:ℝ)/N ∈ U j then log p else 0)
      (fun _ _ => by split <;> first | exact pos | exact le_rfl) hi
  refine chargeAll.trans ((sum_le_sum (g := fun i => 4*a i*N) ?_).trans ?_)
  · intro i hi
    have small : a i ≤ 1 := (single_le_sum (fun j _ => (apos j).le) hi).trans
      (total.trans (min_le_right _ _))
    exact interval (apos i) small (large i hi) ((filter_subset _ _).trans sub) i.val
      (fun _ h => (mem_filter.mp h).2)
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (by linarith only [total.trans (min_le_left _ _)]) (by positivity)

lemma theta_lower :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*log 2 - n/12 ≤ theta n := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (by norm_num : (0:ℝ)<1/48)
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually h] with n l u
  have lo : (2:ℝ) ≤ n := by exact_mod_cast l
  change ‖log (n:ℝ)‖ ≤ 1/48*‖(n:ℝ)^(1/2:ℝ)‖ at u
  rw [← sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at u
  have z := (le_abs_self _).trans u
  have a : (1:ℝ) ≤ √(n:ℝ) := by
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have b := log_nonneg (by linarith : (1:ℝ) ≤ n)
  have v := log_le_log (by positivity : 0 < (n:ℝ)+1)
    (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [log_pow] at v
  norm_num at v
  nlinarith only [v,theta_ge n,sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left z (sqrt_nonneg (n:ℝ)), mul_le_mul_of_nonneg_right a b]

lemma many_window : ∀ᶠ N : ℕ in atTop, (N:ℝ)/4 ≤ mass (window N) := by
  have h : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 3*n; omega) tendsto_id
  filter_upwards [h.eventually theta_lower] with N v
  have w := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
  have l2 : (1:ℝ)/2 ≤ log 2 := by
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at r
    linarith
  have l4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
  rw [theta_eq_sum_primesLE_log] at v w
  have sub : N.primesLE ⊆ (3*N).primesLE := fun p hp => by
    obtain ⟨q,r⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,r⟩
  have e := sum_sdiff (f := fun p : ℕ => log p) sub
  rw [l4] at w
  push_cast at v
  unfold mass window
  linarith only [v,w,e,mul_le_mul_of_nonneg_right l2 (Nat.cast_nonneg (α := ℝ) N)]

end
end Green27.Term
