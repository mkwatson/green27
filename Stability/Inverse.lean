/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Binary
public import Stability.Model
import HFold.Unrestricted

@[expose] public section

/-!
# From a near-minimal set to a translated sumset

## Main results

* `inverse_finite` constructs the model from a finite profile.
* `inverse` gives the model uniformly for all sufficiently large primes.
-/

namespace Green27.Referee

open Finset Half Cover Slots Tableaux Real Filter Lift
open scoped Classical Pointwise

noncomputable section

variable {p : ℕ} {δ : ℝ} {A : Finset (ZMod p)}

/-- Cardinality of the symmetric difference of two finite sets. -/
def distance {G : Type*} [DecidableEq G] (A W : Finset G) := (A \ W).card + (W \ A).card

/-- A large intersection forces a large base and a small symmetric difference. -/
lemma compare_square {G : Type*} [AddCommGroup G] [DecidableEq G] {A C : Finset G}
    {t : G} {v u : ℕ} (uv : u ≤ v) (up : 0 < u) (cv : C.card ≤ v)
    (sz : 2 * A.card ≤ (v + u) ^ 2)
    (ov : v ^ 2 ≤ 2 * (A ∩ square C t).card + v * (102 * u)) :
    v ≤ C.card + 103 * u ∧ distance A (square C t) ≤ 104 * v * u := by
  let W := square C t
  have wc : 2 * W.card ≤ C.card * (C.card + 1) :=
    (Nat.mul_le_mul_left 2 card_image_le).trans (triangular C)
  have inter : (A ∩ W).card ≤ W.card := card_le_card inter_subset_right
  change v ^ 2 ≤ 2 * (A ∩ W).card + v * (102 * u) at ov
  have one := Nat.mul_le_mul_left v up
  constructor
  · apply le_of_mul_le_mul_left _ (up.trans_le uv)
    nlinarith only [ov, inter, wc, Nat.mul_le_mul_left C.card cv, cv, one]
  have d1 := card_sdiff_add_card_inter A W
  have d2 := card_sdiff_add_card_inter W A
  rw [inter_comm] at d2
  change (A \ W).card + (W \ A).card ≤ _
  nlinarith only [wc, sz, ov, d1, d2, one, Nat.mul_le_mul_right u uv,
    Nat.mul_le_mul cv (Nat.add_le_add_right cv 1)]

/-- The base-three logarithm of the modulus. -/
def T (p : ℕ) : ℝ := log p / log 3

private lemma log_le_total_price (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) :
    log p ≤ totalPrice A H.V H.Y H.B H.m H.r H.t H.d H.k H.j H.w H.q := by
  have : Fact p.Prime := ⟨hp⟩
  have rows' := rows nus H.cover H.order H.enough (by
    rw [Nat.card_zmod, hp.minFac_eq]
    exact H.small)
  have ex := exchanges (zmod_minFac hp) nus H.cover H.tiny
  obtain ⟨Z, v, hk, charge⟩ := H.tests.certificate ex rows' H.cover H.nonempty H.degree
    H.separation H.depth H.order H.width H.size H.contract H.t
  have l := Z.count ne nus v
  rw [Nat.card_zmod, hp.minFac_eq, Relative.lower, hk] at l
  have pos' : 0 < (H.k + H.k).choose H.k := Nat.choose_pos (by omega)
  have top : p ≤ Z.bound := (min_le_iff.mp l).resolve_right (fun g =>
    (charge.trans_lt H.binomial).not_ge (log_le_log (Nat.cast_pos.mpr pos') (Nat.cast_le.mpr g)))
  exact (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr top)).trans charge

private lemma twice_order_ge (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) : T p ≤ 2 * (H.k : ℝ) := by
  have pos : 0 < (H.k + H.k).choose H.k := Nat.choose_pos (by omega)
  have bin := (log_le_total_price H hp ne nus).trans H.binomial.le
  have b := Nat.choose_le_two_pow (H.k + H.k) H.k
  have lt := bin.trans (log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr
    (b.trans (Nat.pow_le_pow_left (show 2 ≤ (3 : ℕ) by decide) _))))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow, Nat.cast_add] at lt
  apply (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 3))).mpr
  linarith only [lt]

/-- Near the minimum, the scales `√(2 * A.card)` and `T p` agree up to a factor of `1 + δ`. -/
lemma profile_scales (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000)
    (size : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2) :
    let s := Profile.scale A.card
    0 < T p ∧ T p ≤ (1 + δ) * s ∧ s ≤ (1 + δ) * T p ∧ (1 - δ) * s ≤ T p := by
  intro s
  have tp : 0 < T p := div_pos (log_pos (by exact_mod_cast hp.one_lt)) (log_pos (by norm_num))
  have sl : s ≤ (1 + δ) * T p := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [size, sq_nonneg (δ * T p)]
  have small : (1 - δ) * s ≤ T p := by
    nlinarith only [mul_le_mul_of_nonneg_left sl (show 0 ≤ 1 - δ by linarith),
      mul_nonneg (sq_nonneg δ) tp.le]
  refine ⟨tp, ?_, sl, small⟩
  exact (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 3))).mpr
    ((log_le_total_price H hp ne nus).trans H.limit)

/-- The auxiliary choices in the certificate bound the size of the iterated error set. -/
lemma aux_size (H : Profile p A δ) :
    ((H.k * outer H.r) • signed H.B).card ≤ H.auxCount := by
  let L := (H.k + H.k) * 10 ^ H.j
  have le : H.k ≤ L := le_trans (Nat.le_add_right _ _)
    (Nat.le_mul_of_pos_right _ (by positivity))
  apply (Mixed.ways_bound H.B le_rfl _).trans
  apply (ways_mono le_rfl (Nat.mul_le_mul_right (outer H.r) le)).trans
  unfold Profile.auxCount chargeWays
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (ways_pos _ _))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (ways_pos _ _) (ways_pos _ _))

/-- A translated sumset with base `C ⊆ A`, together with labels in `V` and a map `f` lifting the
labels to within a common error of a translation. -/
def Shape (A : Finset (ZMod p)) (δ : ℝ) : Prop :=
  ∃ C ⊆ A, ∃ t : ZMod p, ∃ V Y B : Finset (ZMod p), ∃ a ∈ Y, ∃ L k : ℕ,
    (1 - 520 * δ) * T p ≤ C.card ∧ C.card ≤ Y.card ∧ Y ⊆ V ∧
    (V.card : ℝ) ≤ (1 + 3 * δ) * T p ∧ ((V \ Y).card : ℝ) ≤ 2 * δ * T p ∧
    (distance A (square C t) : ℝ) ≤ 2080 * δ * T p ^ 2 ∧
    Covers A (V + V) B L ∧
    (∃ f : ZMod p → ZMod p, C ⊆ Y.image f ∧ (∀ y, Cost B L (f y - (a + y))) ∧
      ((midpoints (V.image f)).card : ℝ) ≤ 12 * δ * T p) ∧
    (∀ x ∈ Y, Rule V B 3 L x) ∧
    (∀ x ∈ Y, ∀ y ∈ V, x ≠ y → ¬ Cost B (2 * L) (x - y)) ∧
    T p ≤ 2 * (k : ℝ) ∧ log (((k * L) • signed B).card : ℝ) ≤ 2 * δ * log p

private lemma lift_parameters (H : Profile p A δ) (ne : A.Nonempty)
    (hd : 0 < δ) (tiny : δ ≤ 1 / 1000)
    (vu : (H.V.card : ℝ) ≤ (1 + δ) * Profile.scale A.card)
    (oh : (overhead H.V H.Y H.m H.t : ℝ) ≤ δ * Profile.scale A.card)
    (lo : ∀ a ∈ H.Y, (1 - 3 * δ) * Profile.scale A.card ≤ (neighbors A H.P H.Y H.e a).card) :
    let s := Profile.scale A.card
    ∃ u : ℕ, 0 < u ∧ (u : ℝ) ≤ 5 * δ * s ∧ 14 * u ≤ H.Y.card ∧
      (1 - 3 * δ) * s ≤ H.Y.card ∧ (H.Y.card : ℝ) ≤ 2 * s ∧
      2 * A.card ≤ (H.Y.card + u) ^ 2 ∧
      (∀ a ∈ H.Y, H.Y.card ≤ (neighbors A H.P H.Y H.e a).card + u) ∧
      width H.m ≤ u ∧ misses H.m ≤ u := by
  intro s
  have sp : 0 < s := by
    have := card_pos.mpr ne
    unfold s Profile.scale
    positivity
  let o := overhead H.V H.Y H.m H.t
  have pos : 1 ≤ o := by
    unfold o overhead width
    have : 0 < (2 * H.m + 1) ^ 2 := by positivity
    omega
  have unit : 1 ≤ δ * s := (show (1 : ℝ) ≤ o by exact_mod_cast pos).trans oh
  have tiny' := mul_le_mul_of_nonneg_right tiny sp.le
  have yl : (1 - 3 * δ) * s ≤ H.Y.card := by
    obtain ⟨a, ha⟩ := H.nonempty
    exact (lo a ha).trans (Nat.cast_le.mpr (card_filter_le _ _))
  have yu : (H.Y.card : ℝ) ≤ (1 + δ) * s := (Nat.cast_le.mpr (card_le_card H.tests.good)).trans vu
  let u := ⌈4 * δ * s⌉₊
  have ul : 4 * δ * s ≤ u := Nat.le_ceil _
  have uu : (u : ℝ) ≤ 5 * δ * s := by
    have h : (u : ℝ) < 4 * δ * s + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [unit, h]
  have ou : o ≤ u := by
    apply Nat.cast_le (α := ℝ) |>.mp
    change (o : ℝ) ≤ δ * s at oh
    linarith only [oh, ul, unit]
  have small : 14 * u ≤ H.Y.card := by
    have h : 14 * (u : ℝ) ≤ H.Y.card := by linarith only [uu, tiny', yl, sp]
    exact_mod_cast h
  have deg (a) (ha : a ∈ H.Y) : H.Y.card ≤ (neighbors A H.P H.Y H.e a).card + u := by
    have h := lo a ha
    change (1 - 3 * δ) * s ≤ _ at h
    have g : (H.Y.card : ℝ) ≤ (neighbors A H.P H.Y H.e a).card + (u : ℝ) := by
      linarith only [h, yu, ul]
    exact_mod_cast g
  have sz : 2 * A.card ≤ (H.Y.card + u) ^ 2 := by
    have sl : s ≤ (H.Y.card : ℝ) + u := by linarith only [yl, ul, unit]
    have h := pow_le_pow_left₀ sp.le sl 2
    change (√(2 * (A.card : ℝ))) ^ 2 ≤ _ at h
    rw [sq_sqrt (by positivity)] at h
    exact_mod_cast h
  have w : width H.m ≤ u := le_trans (by unfold o overhead; omega) ou
  have miss : misses H.m ≤ u := le_trans (by unfold o overhead loss budget cost; omega) ou
  exact ⟨u, pos.trans ou, uu, small, yl, by linarith only [yu, tiny', sp], sz, deg, w, miss⟩

set_option maxRecDepth 16384 in
/-- A profile at the prescribed tolerance gives a translated sumset and ternary rules on its
labels. -/
theorem inverse_finite (H : Profile p A δ) (hp : p.Prime)
    (ne : A.Nonempty) (nus : NoUniqueSums A) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000)
    (size : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2) : Shape A δ := by
  let s := Profile.scale A.card
  have sp : 0 < s := by
    have := card_pos.mpr ne
    unfold s Profile.scale
    positivity
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have eq : T p * log 3 = log p := div_mul_cancel₀ _ l3.ne'
  obtain ⟨tp, ts, st, close⟩ := profile_scales H hp ne nus hd tiny size
  obtain ⟨vu, oh, aux, lo, rule, priceBound⟩ := H.dense hp ne nus (by linarith) close
  obtain ⟨u, up, uu, small, yl, yb, sz, deg, w, miss⟩ := lift_parameters H ne hd tiny vu oh lo
  obtain ⟨C, ca, a, ha, t, cy, cov, ov⟩ :=
    lift H.tests ne H.nonempty nus H.cover sz small deg w miss
  obtain ⟨cl, dist⟩ := compare_square (by omega) up cy sz ov
  have st' : s ≤ 2 * T p := st.trans (by nlinarith only [mul_le_mul_of_nonneg_right tiny tp.le, tp])
  have vl : (H.V.card : ℝ) ≤ (1 + 3 * δ) * T p :=
    vu.trans (by nlinarith only [st, mul_le_mul_of_nonneg_left st' hd.le])
  have le : H.e ≤ outer H.r := by have := H.tests.le; unfold outer; omega
  refine ⟨C, ca, t, H.V, H.Y, H.B, a, ha, outer H.r, H.k, ?_, cy, H.tests.good, vl,
    ?_, ?_, ?_, ?_, rule, ?_, ?_, ?_⟩
  · have g : (H.Y.card : ℝ) ≤ C.card + 103 * (u : ℝ) := by exact_mod_cast cl
    have h : (1 - 518 * δ) * s ≤ C.card := by linarith only [g, yl, uu]
    have j := mul_le_mul_of_nonneg_left ts (show 0 ≤ 1 - 520 * δ by linarith)
    nlinarith only [h, j, mul_nonneg (sq_nonneg δ) sp.le, mul_pos hd sp]
  · have h : (H.V \ H.Y).card ≤ overhead H.V H.Y H.m H.t := by unfold overhead; omega
    exact (Nat.cast_le.mpr h).trans (oh.trans (by
      linarith only [mul_le_mul_of_nonneg_left st' hd.le]))
  · have d : (distance A (square C t) : ℝ) ≤ 104 * (H.Y.card : ℝ) * (u : ℝ) := by
      exact_mod_cast dist
    have ss : s ^ 2 ≤ 2 * T p ^ 2 := by
      unfold s Profile.scale
      rw [sq_sqrt (by positivity)]
      nlinarith only [size, mul_le_mul_of_nonneg_right tiny (sq_nonneg (T p)), sq_nonneg (T p)]
    have hh := mul_le_mul yb uu (Nat.cast_nonneg _) (by positivity)
    linarith only [d, hh, mul_le_mul_of_nonneg_left ss hd.le]
  · intro x hx
    obtain ⟨v, hv, g⟩ := H.cover _ hx
    exact ⟨_, hv, g.up H.tests.pb le⟩
  · obtain ⟨f, sub, err⟩ := cov
    refine ⟨f, sub, fun y => (err y).up H.tests.pb le, ?_⟩
    have g := binary_transfer (B := H.B) (V := H.V) (L := outer H.r)
      (by have := H.tests.le; unfold outer; omega)
      (fun y => (err y).up H.tests.pb le_rfl)
    have bin := H.binary hp ne nus close rule priceBound
    apply (Nat.cast_le.mpr g).trans
    apply bin.trans
    linarith only [mul_le_mul_of_nonneg_left st' hd.le]
  · intro x hx y hy n h
    have b : 0 < (6 : ℕ) ^ H.d := by positivity
    have j : 0 < (6 : ℕ) ^ H.d * 7 ^ H.d := by positivity
    apply H.separation x hx y hy n 1 (by decide) b
    rw [one_nsmul]
    exact h.up Subset.rfl (by have := Nat.le_mul_of_pos_left (outer H.r) j; omega)
  · exact twice_order_ge H hp ne nus
  have len := aux_size H
  have nz : 0 < ((H.k * outer H.r) • signed H.B).card :=
    card_pos.mpr ⟨0, Cost.zero _ _⟩
  apply (log_le_log (Nat.cast_pos.mpr nz) (Nat.cast_le.mpr len)).trans
  apply aux.trans
  rw [← eq]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left st' hd.le) l3.le]

/-- For large primes, every admissible set below the cutoff admits a translated sumset model. -/
theorem inverse (δ : ℝ) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p), 2 ≤ A.card →
      HasNoUniqueRepresentation A → (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 → Shape A δ := by
  rw [Fidelity.primesAtTop, eventually_inf_principal]
  filter_upwards [Dyadic.parameters_exist δ hd] with p fit hp
  intro A sz ok size
  have ne : A.Nonempty := card_pos.mp (by omega)
  have nus := (Fidelity.same_pairs A).mp ok
  have lo := Color.prime_lower_explicit p hp A ne nus
  have hi : (A.card : ℝ) ≤ (log p / log 3) ^ 2 :=
    size.trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith))
  obtain ⟨_, fit'⟩ := fit A.card lo hi
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨H⟩ := fit'.profile (zmod_minFac hp) ne nus
  exact inverse_finite H hp ne nus hd tiny size

end
end Green27.Referee
