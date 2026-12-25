module
public import Density.Compress

@[expose] public section

namespace Green27.Term
open Filter Referee Sign Beat

/-- Uniform bounded excess over the ternary digit count. -/
def BoundedSeeds : Prop :=
  ∃ C : ℕ, ∀ᶠ p : ℕ in Fidelity.primesAtTop, seedMin p ≤ Nat.log 3 p + C

/-- A sharp order of magnitude for the second term. -/
def LinearTerm : Prop :=
  ∃ C : ℝ, ∀ᶠ p : ℕ in Fidelity.primesAtTop,
    T p ≤ Fidelity.m p - T p ^ 2 / 2 ∧ Fidelity.m p - T p ^ 2 / 2 ≤ C * T p

/-- A logarithmic excess on a subsequence of primes. -/
def LogOften : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ p : ℕ in Fidelity.primesAtTop, c * Real.log (T p) ≤ excess p

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
open Finset

private lemma level {L p : ℕ} (pp : 3 < p) (hp : p ∈ window (3^L)) :
    Nat.log 3 p = L := by
  obtain ⟨pr,lo,hi⟩ := window_mem hp
  have lt : p < 3^(L+1) := by
    rw [pow_succ']
    apply lt_of_le_of_ne hi
    intro eq
    have d : p ∣ 3 := pr.dvd_of_dvd_pow (show p ∣ 3^(L+1) by rw [pow_succ',← eq])
    exact Nat.not_dvd_of_pos_of_lt (by decide) pp d
  apply le_antisymm _ (Nat.le_log_of_pow_le (by decide) lo.le)
  by_contra! bad
  have k := Nat.pow_le_pow_right (by decide : 0 < 3) (show L+1 ≤ Nat.log 3 p by omega)
  exact lt.not_ge (k.trans (Nat.pow_log_le_self 3 pr.ne_zero))

/-- If either proposed linear bound holds at p, that prime has bounded seed excess. -/
lemma capture (C : ℝ) :
    ∃ j : ℕ, ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      (excess p ≤ C ∨ Fidelity.m p - T p^2/2 ≤ C*T p) →
        seedMin p ≤ Nat.log 3 p + j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*|C|+2)
  refine ⟨j,?_⟩
  have r := seed_asymptotic (by norm_num : (0:ℝ)<1/2)
  rw [Fidelity.primesAtTop,eventually_inf_principal] at r ⊢
  filter_upwards [r,levels 1] with p h big pr low
  have tp : 0 < T p :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < Nat.log 3 p by omega)) (Beat.log_le p)
  have e : excess p ≤ 2*|C| := by
    rcases low with low|low
    · linarith [le_abs_self C,abs_nonneg C]
    have l := le_of_mul_le_mul_right ((h pr).1.trans low) tp
    linarith [le_abs_self C]
  unfold excess at e
  exact_mod_cast (show (seedMin p:ℝ) ≤ Nat.log 3 p + (j:ℝ) by
    linarith only [e,hj,(log_sandwich pr).2])

/-- A compact countable set of mantissas gives negligible prime weight in each level. -/
theorem rare (restriction : DigitRestriction) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ S ⊆ window (3^L),
      (∀ p ∈ S, excess p ≤ C ∨ Fidelity.m p - T p^2/2 ≤ C*T p) →
      mass S ≤ ε*(3:ℝ)^L := by
  obtain ⟨j,c⟩ := capture C
  obtain ⟨K,compact,count,hit⟩ := restriction j
  have tend : Tendsto (fun L : ℕ => (3:ℕ)^L) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ 3^n
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) n)
  rw [Fidelity.primesAtTop,eventually_inf_principal] at c hit
  obtain ⟨n,hn⟩ := eventually_atTop.mp (c.and hit)
  filter_upwards [tend.eventually (sparse_window compact count he),
    tend.eventually (eventually_ge_atTop (max 4 n))] with L bound big S sub low
  change max 4 n ≤ 3^L at big
  change ∀ S ⊆ window (3^L), _ at bound
  have h : ∀ p ∈ S, (p:ℝ)/↑((3:ℕ)^L) ∈ K := by
    intro p hp
    obtain ⟨pr,l,_⟩ := window_mem (sub hp)
    obtain ⟨a,b⟩ := hn p (by omega)
    have v := b pr (a pr (low p hp))
    unfold mantissa at v
    rw [level (by omega) (sub hp)] at v
    simpa using v
  simpa using bound S sub h

theorem large_in_every_level (restriction : DigitRestriction) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 3^L < p ∧ p ≤ 3^(L+1) ∧
      C < excess p ∧ C*T p < Fidelity.m p - T p^2/2 := by
  have tend : Tendsto (fun L : ℕ => (3:ℕ)^L) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) n)
  filter_upwards [rare restriction C (by norm_num : (0:ℝ)<1/8),tend.eventually many_window]
    with L small big
  by_contra h
  have low (p) (hp : p ∈ window (3^L)) :
      excess p ≤ C ∨ Fidelity.m p - T p^2/2 ≤ C*T p := by
    by_contra! bad
    obtain ⟨pr,lo,hi⟩ := window_mem hp
    exact h ⟨p,pr,lo,by rw [pow_succ']; exact hi,bad⟩
  have u := small _ Subset.rfl low
  change (↑((3:ℕ)^L):ℝ)/4 ≤ mass (window (3^L)) at big
  rw [Nat.cast_pow,Nat.cast_ofNat] at big
  linarith only [u,big,show (0:ℝ)<3^L by positivity]

theorem unbounded (restriction : DigitRestriction) : ¬BoundedSeeds ∧ ¬LinearTerm := by
  have reach (C : ℝ) (n : ℕ) : ∃ p ≥ n, Nat.Prime p ∧ C < excess p ∧
      C*T p < Fidelity.m p - T p^2/2 := by
    obtain ⟨L,hL,b⟩ := ((large_in_every_level restriction C).and (eventually_ge_atTop n)).exists
    obtain ⟨p,hp,lp,_,u,v⟩ := hL
    have a : L ≤ 3^L := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide) L)
    exact ⟨p,by omega,hp,u,v⟩
  constructor
  · rintro ⟨j,h⟩
    rw [Fidelity.primesAtTop,eventually_inf_principal] at h
    obtain ⟨n,hn⟩ := eventually_atTop.mp h
    obtain ⟨p,l,pr,u,_⟩ := reach j n
    have v : (seedMin p:ℝ) ≤ (Nat.log 3 p:ℝ) + j := by exact_mod_cast hn p l pr
    unfold excess at u
    linarith only [u,v,Beat.log_le p]
  rintro ⟨C,h⟩
  rw [Fidelity.primesAtTop,eventually_inf_principal] at h
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  obtain ⟨p,l,pr,_,u⟩ := reach C n
  exact u.not_ge (hn p l pr).2

open Real Chebyshev

/-- Count exceptional primes for either of the two quantities. -/
def exceptional (C : ℝ) (n : ℕ) :=
  n.primesLE.filter fun p => excess p ≤ C ∨ Fidelity.m p - T p^2/2 ≤ C*T p

lemma low_mass {S : Finset ℕ} {N : ℕ} (pos : 0 < N) (sub : S ⊆ window N) :
    (S.card : ℝ)*log N ≤ mass S := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  exact log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (window_mem (sub hp)).2.1.le)

/-- Chebyshev bounds suffice to compare consecutive levels. -/
lemma prime_ratio :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting (3*n):ℝ) ≤ 40*Nat.primeCounting n := by
  filter_upwards [theta_lower,eventually_ge_atTop 2] with n l big
  have ni : n.primesLE ⊆ (3*n).primesLE := by
    intro p hp
    obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,b⟩
  have e := card_sdiff_add_card_eq_card ni
  change (window n).card + _ = _ at e
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at e
  have ec : ((window n).card:ℝ)+Nat.primeCounting n=Nat.primeCounting (3*n) := by
    exact_mod_cast e
  have w := low_mass (S := window n) (N := n) (by omega) Subset.rfl
  have z := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (3*n))
  have wm : mass (window n) ≤ theta (3*n:ℕ) := by
    rw [theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
  have h4 := log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have r := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [log_inv] at r
    linarith
  have a := l.trans (theta_le_pi_mul_log n)
  have b := w.trans (wm.trans z)
  push_cast at b
  rw [← ec]
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast (show 1 < n by omega)) :
    0 < log (n:ℝ))
  linarith only [a,b,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

lemma level_count (r : DigitRestriction) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
    ((exceptional C (3^(L+1))).card : ℝ) ≤ (exceptional C (3^L)).card +
      ε * (window (3^L)).card := by
  have tend : Tendsto (fun L : ℕ => (3:ℕ)^L) atTop atTop :=
    tendsto_atTop_mono (fun L => (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (by decide) L)) tendsto_id
  filter_upwards [rare r C (show 0 < ε/8 by positivity), tend.eventually many_window,
    tend.eventually (eventually_ge_atTop 3)] with L small many big
  let N := (3:ℕ)^L
  change 3 ≤ N at big
  let S := exceptional C (3*N) \ exceptional C N
  have sub : S ⊆ window N := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    obtain ⟨m,t⟩ := mem_filter.mp a
    exact mem_sdiff.mpr ⟨m,fun l => b (mem_filter.mpr ⟨l,t⟩)⟩
  have u := small S sub (fun _ hp => by
    obtain ⟨m,_⟩ := mem_sdiff.mp hp
    obtain ⟨_,d⟩ := mem_filter.mp m
    exact d)
  have un : mass S ≤ ε/8*N := by simpa [N] using u
  have lo := low_mass (by omega : 0 < N) sub
  have top : mass (window N) ≤ (window N).card * (2*log N) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have h := window_mem hp
    have pr : (p:ℝ) ≤ (N:ℝ)^2 := by
      exact_mod_cast h.2.2.trans (show 3*N ≤ N^2 by nlinarith)
    have j := log_le_log (Nat.cast_pos.mpr h.1.pos) pr
    rw [log_pow] at j
    simpa using j
  change (N:ℝ)/4 ≤ mass (window N) at many
  have sm : (S.card:ℝ) ≤ ε*(window N).card := by
    apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast
      (show 1 < N by omega)) : 0 < log (N:ℝ))
    linarith only [lo,un,mul_le_mul_of_nonneg_left (many.trans top) he.le]
  have e : (exceptional C (3*N)).card ≤ (exceptional C N).card + S.card := by
    have t := card_sdiff_add_card_inter (exceptional C (3*N)) (exceptional C N)
    have j := card_le_card (show exceptional C (3*N) ∩ exceptional C N ⊆ exceptional C N from inter_subset_right)
    unfold S
    omega
  rw [pow_succ']
  exact (show ((exceptional C (3*N)).card:ℝ) ≤ (exceptional C N).card + (S.card:ℝ) by
    exact_mod_cast e).trans (add_le_add_right sm _)

theorem density_zero (rep : MatrixRepresentation) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((exceptional C n).card:ℝ) ≤ ε * Nat.primeCounting n := by
  obtain ⟨k,ok⟩ := eventually_atTop.mp
    (level_count (digit_restriction rep) C (show 0 < ε/80 by positivity))
  let b := (exceptional C (3^k)).card
  have u (L : ℕ) (hl : k ≤ L) :
      ((exceptional C (3^L)).card:ℝ) ≤ b + ε/80 * Nat.primeCounting (3^L) := by
    induction L, hl using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ L hi ih =>
      have sub : ((3:ℕ)^L).primesLE ⊆ (3*3^L).primesLE := by
        intro p hp
        obtain ⟨a,d⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primesLE.mpr ⟨by omega,d⟩
      have e := card_sdiff_add_card_eq_card sub
      change (window (3^L)).card + _ = _ at e
      rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at e
      have ct : ((window (3^L)).card:ℝ) + Nat.primeCounting (3^L) =
          Nat.primeCounting (3^(L+1)) := by rw [pow_succ']; exact_mod_cast e
      linarith only [ih,ok L hi,congrArg (fun t : ℝ => ε/80*t) ct]
  obtain ⟨j,hj⟩ := exists_nat_gt (b/(ε/2))
  filter_upwards [levels k,prime_ratio,eventually_ge_atTop 1,
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop j)] with n big ratio np enough
  let L := Nat.log 3 n
  have le : n ≤ 3^(L+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have up : 3^(L+1) ≤ 3*n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 3 (Nat.pow_log_le_self 3 (by omega))
  have sub : exceptional C n ⊆ exceptional C (3^(L+1)) := by
    intro p hp
    obtain ⟨a,d⟩ := mem_filter.mp hp
    obtain ⟨i,m⟩ := Nat.mem_primesLE.mp a
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨i.trans le,m⟩,d⟩
  have a := (Nat.cast_le.mpr (card_le_card sub)).trans (u (L+1) (Nat.le.step big))
  have x := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp (hj.trans_le (Nat.cast_le.mpr enough))
  have y := (Nat.cast_le.mpr (Nat.monotone_primeCounting up)).trans ratio
  linarith only [a,x,mul_le_mul_of_nonneg_left y he.le]

theorem from_matrices (rep : MatrixRepresentation) : ¬BoundedSeeds ∧ ¬LinearTerm :=
  unbounded (digit_restriction rep)

/-- Transfer from the finite graph statement. -/
theorem density_of_graphs (graph : GraphCompression) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((exceptional C n).card:ℝ) ≤ ε * Nat.primeCounting n :=
  density_zero (encode graph) C he

theorem unbounded_of_graphs (graph : GraphCompression) : ¬BoundedSeeds ∧ ¬LinearTerm :=
  from_matrices (encode graph)

/-- The relative density of the union of both exceptional sets is zero. -/
theorem density (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((exceptional C n).card:ℝ) ≤ ε * Nat.primeCounting n :=
  density_of_graphs graphCompression C he

theorem no_linear : ¬BoundedSeeds ∧ ¬LinearTerm :=
  unbounded_of_graphs graphCompression

theorem every_level (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 3^L < p ∧ p ≤ 3^(L+1) ∧
      C < excess p ∧ C*T p < Fidelity.m p - T p^2/2 :=
  large_in_every_level (digit_restriction (encode graphCompression)) C

end
end Green27.Term
