/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import HFold.Endpoint

@[expose] public section

/-!
# Density of the graph of occupied sums

## Main results

* `Tests.sparse_price` saves a fixed fraction of the leading cost in the sparse case.
* `Profile.dense` bounds every degree from below near the minimum.
-/

namespace Green27.Referee

open Finset Half Cover Slots Real
open scoped Classical Pointwise

noncomputable section

lemma three_log_two_le : 3 * log 2 ≤ 2 * log 3 := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 ≤ 3 ^ 2)
  rw [log_pow, log_pow] at h
  norm_num at h
  exact h

/-- Both choices of radices in the sparse case save at least a fiftieth of the leading term. -/
theorem strict_cost {b d : ℝ} (hb : 0 ≤ b) (h : b ≤ d) :
    (d + b) * log 2 ≤ (49 / 50) * √(d * (d + b)) * log 3 ∧
    d * log 2 + b * log 3 ≤ (49 / 50) * √(d ^ 2 + 2 * d * b) * log 3 := by
  have hd := hb.trans h
  have ha : 0 ≤ log 3 := log_nonneg (by norm_num)
  have b1 := mul_nonneg hb (sub_nonneg.mpr h)
  have b2 := mul_nonneg hd (sub_nonneg.mpr h)
  constructor
  · calc
      _ ≤ ((d + b) * (2 / 3)) * log 3 := by
        linarith only [mul_le_mul_of_nonneg_left three_log_two_le (add_nonneg hd hb)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [← div_le_iff₀' (show (0 : ℝ) < 49 / 50 by norm_num)]
        apply le_sqrt_of_sq_le
        nlinarith only [b1, b2, sq_nonneg d, mul_nonneg hd hb]) ha
  calc
    _ ≤ (d * (2 / 3) + b) * log 3 := by
      linarith only [mul_le_mul_of_nonneg_left three_log_two_le hd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← div_le_iff₀' (show (0 : ℝ) < 49 / 50 by norm_num)]
      apply le_sqrt_of_sq_le
      nlinarith only [b1, b2, sq_nonneg d]) ha

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N : Finset G} {m e r : ℕ}

/-- A cut with a large exceptional set admits an assignment with leading coefficient `49 / 50`. -/
lemma Tests.sparse_price (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (row : Rows A (V + V) P e r)
    (C : Cut A V Y P Q I N e r m)
    (deg : ∀ a ∈ Y, loss m < (neighbors A P Y e a).card)
    (far : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬ Cost B (outer r) (2 • (u - v)))
    (k : ℕ) (hi : loss m + k < I.card) :
    ∃ W R : Finset G, ∃ rad : G → ℕ, Assignment A V Y B W R rad (outer r) ∧
      R.card ≤ overhead V Y m k + Y.card * threshold m / (k + 1) ∧
      log (∏ x ∈ W, rad x : ℕ) ≤
        ((49 / 50) * √(allowance A Y m : ℝ) + (overhead V Y m k : ℝ)) * log 3 := by
  have ny := card_le_card C.side
  have iy := card_le_card C.inside
  have dn : loss m < N.card := by
    obtain ⟨a, ha, eq⟩ := C.active
    rw [eq]
    exact deg _ ha
  have p3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  obtain ⟨W, _, c, eo, ow, asgn, cw, co, en, charge⟩ :=
    H.assign ex row C (ample ((Nat.le_add_right _ _).trans_lt hi) dn) hi far
  have size : W.card ≤ N.card + overhead V Y m k := by unfold overhead; omega
  refine ⟨W, _, _, asgn, ?_, ?_⟩
  · have on : core A P I N e k ⊆ N := filter_subset _ _
    have mis : (N \ core A P I N e k).card ≤ Y.card * threshold m / (k + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (co.trans (Nat.mul_le_mul_right _ iy))
    rw [card_sdiff_of_subset on] at mis
    rw [card_sdiff_of_subset ow]
    omega
  let E := Referee.heavy A V P B I N e r k
  have er : (E.card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast en
  have cost := strict_cost (Nat.cast_nonneg E.card) er
  have costW : (W.card : ℝ) * log 2 ≤ N.card * log 2 + (overhead V Y m k : ℝ) * log 3 := by
    have b : (W.card : ℝ) ≤ N.card + (overhead V Y m k : ℝ) := by exact_mod_cast size
    apply le_trans (mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num) (by norm_num)) (Nat.cast_nonneg _))
  rw [add_mul]
  rcases charge with ⟨rfl, le⟩ | ⟨rfl, le⟩
  · rw [log_modes (eo.trans ow) (by decide)]
    have b : (N.card : ℝ) * (N.card + (E.card : ℝ)) ≤ (allowance A Y m : ℝ) := by
      exact_mod_cast le.trans H.ceiling
    have h := cost.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (by norm_num : (0 : ℝ) ≤ 49 / 50)) p3)
    push_cast
    change (W.card : ℝ) * log 2 + (E.card : ℝ) * log 2 ≤ _
    linarith only [h, costW]
  rw [log_modes (eo.trans ow) (by decide)]
  have b : N.card ^ 2 + 2 * N.card * E.card ≤ allowance A Y m := by
    apply le.trans
    unfold allowance
    exact Nat.add_le_add (Nat.add_le_add H.upper
      (Nat.add_le_add (Nat.mul_le_mul_right _ ny) (Nat.mul_le_mul_right _ ny)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ iy))
  have bn : (N.card : ℝ) ^ 2 + 2 * N.card * (E.card : ℝ) ≤ (allowance A Y m : ℝ) := by
    exact_mod_cast b
  have h := cost.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt bn) (by norm_num : (0 : ℝ) ≤ 49 / 50)) p3)
  push_cast
  change (W.card : ℝ) * log 2 + (E.card : ℝ) * log 3 ≤ _
  linarith only [h, costW]

namespace Profile

variable {p : ℕ} {A : Finset (ZMod p)} {δ : ℝ}

/-- Upper bound on the number of choices in the certificate apart from the radix digits. -/
def auxCount (H : Profile p A δ) :=
  chargeWays H.V.card H.B.card (overhead H.V H.Y H.m H.t + H.Y.card * threshold H.m / (H.t + 1))
    (outer H.r) H.d H.k H.j H.w H.q

/-- The digit cost and the auxiliary choices together account for at least `log p`. -/
lemma paid (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty) (nus : NoUniqueSums A)
    {W R : Finset (ZMod p)} {rad : ZMod p → ℕ} {z : ℝ}
    (F : Assignment A H.V H.Y H.B W R rad (outer H.r))
    (cr : R.card ≤ overhead H.V H.Y H.m H.t + H.Y.card * threshold H.m / (H.t + 1))
    (cost : log (∏ x ∈ W, rad x : ℕ) ≤ z)
    (le : z ≤ price A H.V H.Y H.m H.t) :
    log p ≤ z + log H.auxCount := by
  have : Fact p.Prime := ⟨hp⟩
  have v := F.data H.separation H.depth H.order H.width H.size H.contract
  let C := Mixed.Data.mk H.V W R H.B rad H.d (outer H.r) H.k H.j H.w H.q
  have bound : log C.bound ≤ z + log H.auxCount := F.log_bound _ _ _ _ _ _ cr _ cost
  have l := C.count ne nus v
  rw [Nat.card_zmod, hp.minFac_eq, Relative.lower] at l
  have top : p ≤ C.bound := by
    apply (min_le_iff.mp l).resolve_right
    intro g
    have pos : 0 < (H.k + H.k).choose H.k := Nat.choose_pos (by omega)
    have low := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr g)
    exact H.binomial.not_ge (low.trans (bound.trans (add_le_add le le_rfl)))
  exact (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr top)).trans bound

/-- The natural scale `√(2 * n)` for the size of a base with `n` distinct sums. -/
def scale (n : ℕ) := √(2 * (n : ℝ))

set_option maxRecDepth 4096 in
private lemma sparse_bound (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty)
    (nus : NoUniqueSums A) (ex : Exchanges A H.V H.P H.e) {I N : Finset (ZMod p)}
    (C : Cut A H.V H.Y H.P H.Q I N H.e H.r H.m) (many : loss H.m + H.t < I.card) :
    let z := (49 / 50 * √(allowance A H.Y H.m : ℝ) + (overhead H.V H.Y H.m H.t : ℝ)) * log 3
    z ≤ price A H.V H.Y H.m H.t → log p ≤ z + log H.auxCount := by
  have : Fact p.Prime := ⟨hp⟩
  have ff (a) (ha : a ∈ H.Y) (b) (hb : b ∈ H.Y) (ne : a ≠ b) :
      ¬ Cost H.B (outer H.r) (2 • (a - b)) := by
    have h : 2 ≤ 6 ^ H.d := le_trans (by decide : 2 ≤ (6 : ℕ) ^ 1)
      (Nat.pow_le_pow_right (by decide) H.depth)
    exact fun f => H.separation _ ha _ (H.tests.good hb) ne _ (by decide) h (f.up Subset.rfl (by
      have g : 0 < (6 : ℕ) ^ H.d * 7 ^ H.d := by positivity
      have := Nat.le_mul_of_pos_left (outer H.r) g
      omega))
  have row := rows nus H.cover H.order H.enough (by
    rw [Nat.card_zmod, hp.minFac_eq]
    exact H.small)
  obtain ⟨W, R, rad, F, cr, h⟩ := H.tests.sparse_price ex row C H.degree ff H.t many
  exact H.paid hp ne nus F cr h

/-- Near the minimum, every row has almost full degree and every label in `Y` admits a ternary
replacement. -/
theorem dense (H : Profile p A δ) (hp : p.Prime) (ne : A.Nonempty) (nus : NoUniqueSums A)
    (small : δ ≤ 1 / 500) (near : (1 - δ) * scale A.card ≤ log p / log 3) :
    (H.V.card : ℝ) ≤ (1 + δ) * scale A.card ∧
    (overhead H.V H.Y H.m H.t : ℝ) ≤ δ * scale A.card ∧
    log H.auxCount ≤ δ * scale A.card * log 3 ∧
    (∀ a ∈ H.Y, (1 - 3 * δ) * scale A.card ≤ (neighbors A H.P H.Y H.e a).card) ∧
    (∀ a ∈ H.Y, Rule H.V H.B 3 (outer H.r) a) ∧
    H.V.card * log 3 ≤ price A H.V H.Y H.m H.t := by
  let s := scale A.card
  let o := overhead H.V H.Y H.m H.t
  let u := √(allowance A H.Y H.m : ℝ)
  have sp : 0 < s := by
    have := card_pos.mpr ne
    unfold s scale
    positivity
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have lo : (1 - δ) * s * log 3 ≤ log p := (le_div_iff₀ l3).mp near
  have sl : s ≤ u := by
    unfold s scale u
    apply sqrt_le_sqrt
    exact_mod_cast (show 2 * A.card ≤ allowance A H.Y H.m by unfold allowance; omega)
  have bill : (u + o) * log 3 + log H.auxCount ≤ (1 + δ) * s * log 3 := H.limit
  have count : 0 ≤ log H.auxCount := log_natCast_nonneg _
  have op : 0 ≤ (o : ℝ) := by positivity
  have up : u + o ≤ (1 + δ) * s :=
    (mul_le_mul_iff_left₀ l3).mp (by linarith only [bill, count])
  have diff : (o : ℝ) ≤ δ * s := by linarith only [up, sl]
  have aux : log H.auxCount ≤ δ * s * log 3 := by
    linarith only [bill, mul_le_mul_of_nonneg_right sl l3.le, mul_nonneg op l3.le]
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ex := exchanges (zmod_minFac hp) nus H.cover H.tiny
  have big (a) (ha : a ∈ H.Y) : 2 * misses H.m < (neighbors A H.P H.Y H.e a).card :=
    lt_of_le_of_lt (by unfold loss budget cost; omega) (H.degree a ha)
  obtain ⟨I, N, C⟩ := H.tests.cut ex H.nonempty big
  have nd : N.card ^ 2 ≤ allowance A H.Y H.m := by
    simpa [sq] using (C.charge4 (Nat.zero_le _)).trans H.tests.ceiling
  have sd : (N.card : ℝ) ≤ u := le_sqrt_of_sq_le (by exact_mod_cast nd)
  by_cases few : I.card ≤ loss H.m + H.t
  · have bound : H.V.card ≤ N.card + o := by
      have := C.size
      have := card_sdiff_add_card_eq_card (C.inside.trans H.tests.good)
      unfold o overhead
      omega
    have br : (H.V.card : ℝ) ≤ N.card + (o : ℝ) := by exact_mod_cast bound
    have le : H.V.card * log 3 ≤ price A H.V H.Y H.m H.t :=
      mul_le_mul_of_nonneg_right (br.trans (add_le_add sd le_rfl)) l3.le
    have F := H.tests.dense_assign ex C H.cover
    have paid' := H.paid hp ne nus F
      (by apply le_trans _ (Nat.le_add_right _ _); unfold overhead; omega)
      (by rw [prod_const, Nat.cast_pow, Nat.cast_ofNat, log_pow]) le
    have vl : (1 - 2 * δ) * s ≤ H.V.card := by
      apply (mul_le_mul_iff_left₀ l3).mp
      linarith only [paid', aux, lo]
    refine ⟨(br.trans (add_le_add sd le_rfl)).trans up, diff, aux, ?_, ?_, le⟩
    · intro a ha
      have r := Nat.cast_le (α := ℝ) |>.mpr (C.lo a ha)
      change (1 - 3 * δ) * s ≤ _
      linarith only [vl, br, r, diff]
    intro a ha
    exact F.rules a (mem_sdiff.mpr ⟨H.tests.good ha, fun h => (mem_sdiff.mp h).2 ha⟩)
  have h := sparse_bound H hp ne nus ex C (lt_of_not_ge few)
  have ze : ((49 / 50) * u + o) * log 3 ≤ price A H.V H.Y H.m H.t :=
    mul_le_mul_of_nonneg_right (by
      change 49 / 50 * u + (o : ℝ) ≤ u + o
      linarith only [sl, sp]) l3.le
  have g := h ze
  change log p ≤ (49 / 50 * u + o) * log 3 + log H.auxCount at g
  exfalso
  linarith only [lo, g, aux, mul_le_mul_of_nonneg_right up l3.le,
    mul_le_mul_of_nonneg_right diff l3.le, mul_nonneg op l3.le, mul_pos sp l3,
    mul_le_mul_of_nonneg_right small (mul_pos sp l3).le]

end Profile

end
end Green27.Referee
