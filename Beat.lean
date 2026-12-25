module

public import Beat.Scale
public import Beat.Short
public import Beat.Entropy
public import Beat.Shift
public import Beat.Rotors
public import Beat.Savings
public import Stability.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# A logarithmic seed overhead for Green 27

The two-column seed has at most 2 ⌊log₂ ⌊T⌋⌋ + 23 extra letters.
In particular every positive coefficient at scale T √T can be beaten.
-/

namespace Green27.Beat

open Second Referee Real Filter Finset
open scoped Pointwise Topology

set_option Elab.async false
set_option maxHeartbeats 1300000

variable {p : ℕ}

lemma log_le (p : ℕ) : (Nat.log 3 p : ℝ) ≤ T p := by
  simpa only [Nat.cast_ofNat, logb, T] using natLog_le_logb p 3

/-- A finite bound on the unrestricted minimum, with an explicit secondary term. -/
theorem upper (hp : p.Prime) (h : 3 < p) :
    Fidelity.m p - T p ^ 2 / 2 ≤
      8 * (width p : ℝ)^2 * T p + 32 * (width p : ℝ)^4 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, two, bal, cap⟩ := seed_bound h
  have sz : 2 ≤ (S + S).card := two.trans card_le_card_add_self
  have m : natMin p ≤ (S + S).card := Nat.sInf_le ⟨_, rfl, sz, bal.add_self h⟩
  have count : 2 * (natMin p : ℝ) ≤ (S.card : ℝ) * (S.card + 1) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 m).trans (Lift.triangular S)
  have c := Nat.cast_le (α := ℝ) |>.mpr cap
  push_cast at c
  have s : (S.card : ℝ) + 1 ≤ T p + 8 * (width p : ℝ)^2 := by linarith only [c, log_le p]
  have sq := pow_le_pow_left₀ (by positivity) s 2
  rw [Fidelity.same_minimum hp h.le]
  nlinarith only [sq, count, Nat.cast_nonneg (α := ℝ) S.card]

lemma grows : Tendsto (fun p : ℕ => Nat.log 2 (Nat.log 3 p)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (3 ^ (2 ^ b))] with p h
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) h)

lemma negligible {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, (width p : ℝ)^2 < δ * √(T p) := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1 : ℝ) < 2 by norm_num)).const_mul
    (16 : ℝ)
  have e := t.eventually (gt_mem_nhds (show (16 : ℝ) * 0 < δ^2 by rw [mul_zero]; positivity))
  filter_upwards [grows.eventually e, tendsto_atTop.mp grows 3, eventually_ge_atTop 4]
    with p h large hp
  let k := Nat.log 2 (Nat.log 3 p)
  change 16 * ((k:ℝ)^4 / 2^k) < δ^2 at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h
  have pos : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (by simpa using
    (show 3 ≤ p by omega))
  have l : (2 : ℝ)^k ≤ T p := le_trans (by
    exact_mod_cast Nat.pow_log_le_self 2 (show Nat.log 3 p ≠ 0 by omega)) (log_le p)
  have tp : 0 ≤ T p := le_trans (by positivity) l
  have eq : (width p : ℝ) ≤ 2 * (k : ℝ) := by
    change 3 ≤ k at large
    exact_mod_cast (show k+3 ≤ 2 * k by omega)
  have c : ((width p : ℝ)^2)^2 < (δ * √(T p))^2 := by
    rw [mul_pow, sq_sqrt tp]
    nlinarith only [pow_le_pow_left₀ (by positivity) eq 4, h,
      mul_le_mul_of_nonneg_left l (sq_nonneg δ)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) c

/-- No positive eventual lower coefficient at order T^(3/2) is possible. -/
theorem beats {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop,
      Fidelity.m p - T p ^ 2 / 2 < ε * T p * √(T p) := by
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [negligible (show (0 : ℝ) < 1 by norm_num),
    negligible (show 0 < ε / 40 by positivity), eventually_ge_atTop 4] with p s h large hp
  have pp : 3 < p := large
  have lo : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (by simpa using pp.le)
  have one : 1 ≤ T p := le_trans (by exact_mod_cast lo) (log_le p)
  have tp : 0 < T p := by linarith
  have r : √(T p) ≤ T p := sqrt_le_iff.mpr ⟨tp.le, by nlinarith⟩
  have w : (width p : ℝ)^2 ≤ T p := by linarith
  refine (upper hp pp).trans_lt ?_
  nlinarith only [mul_le_mul_of_nonneg_left w (sq_nonneg (width p : ℝ)),
    mul_lt_mul_of_pos_right h tp]

/-- An exact integer bound, including the cost of the short final run. -/
theorem integer_bound (hp : p.Prime) (large : 20 ≤ Nat.log 3 p) :
    let L := Nat.log 3 p
    let a := L + 2 * Nat.log 2 L + 23
    2 * natMin p ≤ a * (a + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h : 3 < p := by have := Nat.log_le_self 3 p; omega
  obtain ⟨S, two, bal, cap⟩ := Orbit.short_seed hp.one_lt large
  have sz : 2 ≤ (S + S).card := two.trans card_le_card_add_self
  have m : natMin p ≤ (S + S).card := Nat.sInf_le ⟨_, rfl, sz, bal.add_self h⟩
  exact ((Nat.mul_le_mul_left 2 m).trans (Lift.triangular S)).trans
    (Nat.mul_le_mul (by omega) (by omega))

private lemma dyadic (k : ℕ) (h : 4 ≤ k) : (2*k+24)^2 ≤ 64*2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih, Nat.zero_le k, Nat.zero_le (k^2)]

/-- The unrestricted upper error is at most (2 ⌊log₂ ⌊T⌋⌋ + 56) T. -/
theorem logarithmic (hp : p.Prime) (large : 20 ≤ Nat.log 3 p) :
    Fidelity.m p - T p ^ 2 / 2 ≤ (2 * (Nat.log 2 (Nat.log 3 p) : ℝ) + 56) * T p := by
  have h : 3 ≤ p := by have := Nat.log_le_self 3 p; omega
  let L := Nat.log 3 p
  let k := Nat.log 2 L
  have big : 20 ≤ L := large
  have d : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (show 2^4 ≤ L by norm_num; omega)
  have e := (dyadic k d).trans (Nat.mul_le_mul_left 64 (Nat.pow_log_le_self 2
    (show L ≠ 0 by omega)))
  have low : (L : ℝ) ≤ T p := log_le p
  have c : (2*(k : ℝ)+24)^2 ≤ 64*T p := by
    exact (show (2*(k : ℝ)+24)^2 ≤ 64*L by exact_mod_cast e).trans
      (mul_le_mul_of_nonneg_left low (by norm_num))
  have s : (2:ℝ)*natMin p ≤ (L+2*(k:ℝ)+23)*(L+2*(k:ℝ)+23+1) := by
    exact_mod_cast integer_bound hp large
  rw [Fidelity.same_minimum hp h]
  change (natMin p : ℝ) - T p ^ 2 / 2 ≤ (2*(k:ℝ)+56)*T p
  have bound : (L:ℝ)+2*k+23+1 ≤ T p + (2*(k:ℝ)+24) := by linarith
  have z := pow_le_pow_left₀ (by positivity) bound 2
  nlinarith only [s, z, c, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) k]

namespace Orbit

private lemma length_lower {S : Finset (ZMod p)} [Fact p.Prime]
    (two : 2 ≤ S.card) (bal : IsTernaryBalanced S) : Nat.log 3 p ≤ S.card := by
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨u,a,v,b,w,c,e,f⟩ := bal x hx
  have h := Rotors.shared_digits S {x} {u} ⟨x,hx⟩ bal (singleton_subset_iff.mpr hx)
    (by intro z hz; obtain rfl := mem_singleton.mp hz
        exact ⟨u,a,v,b,w,c,mem_singleton_self _,e,f⟩)
  rw [card_singleton, card_singleton, one_mul, one_mul] at h
  by_contra! bad
  have z := Nat.pow_log_le_self 3 (Fact.out : p.Prime).ne_zero
  exact (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) bad).not_ge (z.trans h)

private lemma enough (k : ℕ) (hk : 10 ≤ k) : 6 * (30 + 2*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private def front_set {m : ℕ} (O : Orbit m) (p : ℕ) : Finset (ZMod p) :=
  (range (2*m+1)).image fun i => (O.A p i : ZMod p)

private lemma digit_count (p : ℕ) : (digits p).card ≤ 19 := by
  unfold digits
  exact card_image_le.trans (by rw [Int.card_Icc]; decide)

private lemma column_count {m : ℕ} (O : Orbit m) (p : ℕ) :
    (O.core p).card ≤ 19 + (front_set O p).card + (2*m+1) := by
  unfold core
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  rw [card_range]
  exact Nat.add_le_add (Nat.add_le_add (digit_count p) le_rfl) le_rfl

private lemma length_count {L k d s n m e : ℕ} (large : 10 ≤ k)
    (pow : 2^k ≤ L) (le : 4*m+2 ≤ L) (aux : e ≤ 11+2*k) (len : L ≤ s)
    (lim : s ≤ e+n) (small : n ≤ 19 + d + (2*m+1)) (bound : n ≤ 4*m+2+19) :
    s ≤ L + 8 * (k+3)^2 ∧ L ≤ 3*d := by
  have step := (enough k large).trans pow
  have j : s ≤ L + 30 + 2*k := by omega
  constructor
  · nlinarith only [j, Nat.zero_le k, Nat.zero_le (k^2)]
  · omega

private lemma compare_price {L d b : ℕ} (low : L ≤ 3*d)
    (pos : 0 < L) (hb : 0 < b) (limB : b ≤ 19) :
    (log (L : ℝ) - log 57) / log 3 ≤ (log (d : ℝ) - log b) / log 3 := by
  have dd : 0 < d := by omega
  have cmp : L * b ≤ 57 * d :=
    (Nat.mul_le_mul low limB).trans (by omega)
  have g := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos pos hb)) (Nat.cast_le.mpr cmp)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at g
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  linarith only [g]

private lemma layout_price {m : ℕ} {O : Orbit m} {S : Finset (ZMod p)} [Fact p.Prime]
    (large : 10 ≤ Nat.log 2 (Nat.log 3 p))
    (H : O.Layout S) (two : 2 ≤ S.card) (bal : IsTernaryBalanced S)
    (sav : ∀ U : Finset (ZMod p), 2 ≤ U.card → IsTernaryBalanced U →
      U.card ≤ Nat.log 3 p + 8 * (Nat.log 2 (Nat.log 3 p)+3)^2 →
      U.card^2 ≤ 2 * (U+U).card) :
    T p ^ 2 / 2 + T p * ((log (Nat.log 3 p) - log 57) / log 3) ≤ ((S+S).card : ℝ) := by
  obtain ⟨room, le, aux⟩ := H
  have pos : 0 < Nat.log 3 p := by
    have := Nat.log_le_self 2 (Nat.log 3 p)
    omega
  have lim : S.card ≤ (S \ O.core p).card + (O.core p).card := card_le_card_sdiff_add_card
  have ⟨cost, low⟩ := length_count (m := m) large (Nat.pow_log_le_self 2 pos.ne')
    le aux (length_lower two bal) lim (column_count O p) (O.core_size p)
  have hb : 0 < (digits p).card := card_pos.mpr
    ⟨((0 : ℤ) : ZMod p), mem_image.mpr ⟨0, mem_Icc.mpr ⟨by decide,by decide⟩, rfl⟩⟩
  have dd : 0 < (front_set O p).card := by omega
  have sub : front_set O p ⊆ S := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [mem_range] at hi
    exact room.a_mem (x := i) (by omega)
  have hit : ∀ v ∈ front_set O p, uses S v := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [mem_range] at hi
    exact room.a_digit (x := i) (by omega)
  have pay := Savings.price (B := digits p) two bal (sav S two bal cost) (card_pos.mp dd) sub hit
  have tp : 0 ≤ T p := le_trans (Nat.cast_nonneg _) (log_le p)
  have c := compare_price low pos hb (digit_count p)
  exact (add_le_add_right (mul_le_mul_of_nonneg_left c tp) _).trans pay

/-- The order T log T cannot be improved by counting collisions in
two-column seeds. This lower bound concerns only the indicated layouts. -/
theorem family_lower :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ (m : ℕ) (O : Orbit m) (S : Finset (ZMod p)),
      O.Layout S → 2 ≤ S.card → IsTernaryBalanced S →
      T p ^ 2 / 2 + T p * ((log (Nat.log 3 p) - log 57) / log 3) ≤ ((S+S).card : ℝ) := by
  have s := Savings.eventually
  rw [Fidelity.primesAtTop, eventually_inf_principal] at s ⊢
  filter_upwards [s, tendsto_atTop.mp grows 10] with v h big hv
  have : Fact v.Prime := ⟨hv⟩
  exact fun _ _ _ H two bal => layout_price big H two bal (h hv)

end Orbit
end Green27.Beat
