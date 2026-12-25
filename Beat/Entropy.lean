/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
Parts of the normal form and finite profile calculations follow HFold.Signed,
HFold.Certificate and Stability.Inverse in this project.
-/
module

public import Stability.Inverse
import HFold.Unrestricted

@[expose] public section

/-!
# Distinct ternary sums in the inverse theorem

Keep the image of the digit map throughout the signed growth and counting
arguments. The lift is injective on the good labels. Its small errors cost at
most a second copy of the allowance already present in the certificate.
-/

namespace Green27.Beat
open Finset Half Extremal Tableaux Referee Cover Slots Real Filter Lift
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

section normal
open Mixed
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {V P R : Finset G} {d L n : ℕ} {k : G → ℕ}

private lemma signed_image (zero : (0:G) ∈ V) (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6)
    (w : G → ℕ) (hw : ∀ x, w x ≤ 7^d)
    (rules : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, Arrow V P (k x) L x y ∧ k x*w x < w y)
    (n : ℕ) :
    let t := n + 6*V.card + n
    (n • signed V).card ≤ (box V k).card * (t • signed R).card *
      ((t*7^d*L) • signed P).card := by
  intro t
  have sub : signed V ⊆ V-V := Color.signed_sub
    (fun x hx => by simpa using sub_mem_sub hx zero) zero
  let T := valOn V (fun a => k a-1)
  have incl : n • signed V + {T} ⊆ box V k + t • signed R + (t*7^d*L) • signed P := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain rfl := mem_singleton.mp hv
    have h := nsmul_subset_nsmul_left sub hu
    rw [nsmul_sub] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp h
    obtain ⟨f, hf, r, hr, e⟩ := positive_digits lo w hw rules hb
    have pos := add_mem_add ha (complement zero hi hf)
    rw [← add_nsmul] at pos
    obtain ⟨g, hg, s, hs, c⟩ := positive_digits lo w hw rules pos
    have rt : Cost R t (s-r) := Net.sub_error (Color.symm R) hs hr
    have er := c.minus e
    rw [← add_mul, ← add_mul] at er
    refine mem_add.mpr ⟨_, add_mem_add (box_mem hg) rt, _, er, ?_⟩
    unfold T
    abel
  rw [← card_add_singleton (n • signed V) T]
  exact (card_le_card incl).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ card_add_le))

private theorem count_image [Finite G] (C : Mixed.Data G) {A : Finset G} (ne : A.Nonempty) (nus : NoUniqueSums A)
    (v : C.Valid A) :
    Relative.lower (Nat.card G).minFac C.k ≤ (box C.W C.radix).card *
      ways C.roots C.total * ways C.P.card (C.total*7^C.d*C.L) *
      ways C.P.card (C.length*C.L) * ways C.pins C.length := by
  have z : 0 ∈ signed C.W + C.L • signed C.P := by
    simpa using add_mem_add (Color.signed_zero C.W) (Half.Cost.zero C.P C.L)
  have sym : -(signed C.W + C.L • signed C.P) = signed C.W + C.L • signed C.P := by
    rw [neg_add, ← neg_nsmul, Color.symm, Color.symm]
  obtain ⟨D, cD, lower⟩ := Relative.compress ne nus v.order
      v.width z sym v.covers v.size v.contraction
  obtain ⟨B, cB, w, hw, rules⟩ := Mixed.powers v.hi v.depth v.zero
    (Mixed.trap_size v.lo v.hi v.depth v.root v.move v.far)
  have h := signed_image v.zero v.lo v.hi w hw rules
  have cb : B.card ≤ C.roots := (Nat.le_div_iff_mul_le v.depth).mpr (by rwa [mul_comm])
  have hm : (C.length • signed C.W).card ≤
      (box C.W C.radix).card * ways C.roots C.total * ways C.P.card (C.total*7^C.d*C.L) :=
    (h C.length).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (ways_bound B cb _)) (ways_bound C.P le_rfl _))
  rw [nsmul_add, nsmul_add, ← mul_nsmul] at lower
  apply lower.trans
  apply card_add_le.trans
  apply Nat.mul_le_mul _ (ways_bound D cD _)
  apply card_add_le.trans
  apply Nat.mul_le_mul hm
  rw [mul_comm C.L]
  exact ways_bound C.P le_rfl _

end normal

variable {p : ℕ} {δ : ℝ} {A : Finset (ZMod p)}

private lemma entropy_bound (H : Profile p A δ) (hp : p.Prime)
    (ne : A.Nonempty) (nus : NoUniqueSums A)
    (rules : ∀ a ∈ H.Y, Rule H.V H.B 3 (outer H.r) a)
    (priceBound : H.V.card * log 3 ≤ price A H.V H.Y H.m H.t) :
    log p ≤ log (cube H.V 3).card + log H.auxCount := by
  have : Fact p.Prime := ⟨hp⟩
  let R := H.V \ H.Y
  let rad := fun _ : ZMod p => (3 : ℕ)
  have ass : Assignment A H.V H.Y H.B H.V R rad (outer H.r) := by
    refine ⟨Subset.rfl, by simp [R], H.tests.zero, mem_sdiff.mpr
      ⟨H.tests.zero, fun h => H.tests.nz _ h rfl⟩, ?_, fun _ => by decide,
      fun _ => by decide, ?_⟩
    · intro a ha
      obtain ⟨v, hv, g⟩ := H.cover a ha
      exact ⟨v, hv, g.up H.tests.pb (by have := H.tests.le; unfold outer; omega)⟩
    intro x hx
    exact rules x ((show H.V \ R ⊆ H.Y by simp [R]) hx)
  let C := Mixed.Data.mk H.V H.V R H.B rad H.d (outer H.r) H.k H.j H.w H.q
  have v := ass.data H.separation H.depth H.order H.width H.size H.contract
  have l := count_image C ne nus v
  rw [Nat.card_zmod, hp.minFac_eq, Relative.lower] at l
  have cr : R.card ≤ overhead H.V H.Y H.m H.t + H.Y.card * threshold H.m / (H.t + 1) :=
    by apply le_trans _ (Nat.le_add_right _ _); unfold R overhead; omega
  have bound : min p ((H.k+H.k).choose H.k) ≤ (cube H.V 3).card * H.auxCount := by
    apply l.trans
    simp only [C, Mixed.Data.length, Mixed.Data.roots, Mixed.Data.total, Mixed.Data.pins,
      Profile.auxCount, chargeWays, ← mul_assoc]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul le_rfl (ways_mono (Nat.div_le_div_right ?_) le_rfl))
      le_rfl) le_rfl) le_rfl
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right cr _)) _
  have top : log (min p ((H.k+H.k).choose H.k) : ℕ) ≤ log (cube H.V 3).card + log H.auxCount := by
    have pos : 0 < min p ((H.k+H.k).choose H.k) := lt_min hp.pos (Nat.choose_pos (by omega))
    have g := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr bound)
    have a : 0 < (cube H.V 3).card := cube_pos H.V (by decide)
    have b : 0 < H.auxCount := by
      by_contra! bad
      have b0 := Nat.eq_zero_of_le_zero bad
      rw [b0, mul_zero] at bound
      exact pos.not_ge bound
    rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr a).ne' (Nat.cast_pos.mpr b).ne'] at g
    exact g
  by_cases h : p ≤ (H.k+H.k).choose H.k
  · rwa [min_eq_left h] at top
  rw [min_eq_right (le_of_not_ge h)] at top
  have cost : log (cube H.V 3).card ≤ H.V.card * log 3 := by
    simpa using cube_log H.V (by decide : 0 < 3)
  exact False.elim (H.binomial.not_ge (top.trans (add_le_add (cost.trans priceBound) le_rfl)))

private lemma error_bound (H : Profile p A δ) {s : ℕ} (hs : s ≤ H.V.card) :
    ((2*s*outer H.r) • signed H.B).card ≤ H.auxCount := by
  let len := (H.k+H.k)*10^H.j
  let total := len+6*H.V.card+len
  have t : 2*s ≤ total * 7^H.d := le_trans (by unfold total; omega)
    (Nat.le_mul_of_pos_right total (by positivity))
  apply (Mixed.ways_bound H.B le_rfl _).trans
  apply (ways_mono le_rfl (Nat.mul_le_mul_right (outer H.r) t)).trans
  unfold Profile.auxCount chargeWays
  dsimp only
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (ways_pos _ _))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (ways_pos _ _))
  exact Nat.le_mul_of_pos_left _ (ways_pos _ _)

section transport
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S P : Finset G} {L : ℕ}

private lemma move_digits {f : G → G} (inj : Set.InjOn f S)
    (err : ∀ x ∈ S, Cost P L (x-f x)) :
    cube S 3 ⊆ cube (S.image f) 3 + (2*S.card*L) • signed P := by
  intro z hz
  obtain ⟨d, hd, rfl⟩ := cube_iff.mp hz
  let g (y : G) := if h : ∃ x ∈ S, f x = y then d h.choose else 0
  have read (x) (hx : x ∈ S) : g (f x) = d x := by
    have h : ∃ y ∈ S, f y = f x := ⟨_, hx, rfl⟩
    rw [show g (f x) = d h.choose by simp only [g, dite_eq_left h]]
    exact congrArg d (inj h.choose_spec.1 hx h.choose_spec.2)
  have cap : ∀ y ∈ S.image f, g y < 3 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [read _ hx]
    exact hd _ hx
  have sum_err (U : Finset G) (sub : U ⊆ S) :
      Cost P (2*U.card*L) (∑ x ∈ U, d x • (x-f x)) := by
    induction U using Finset.induction_on with
    | empty => rw [sum_empty]; exact Cost.zero _ _
    | @insert x U hx ih =>
      obtain ⟨xs, us⟩ := insert_subset_iff.mp sub
      have e : Cost P (d x * L) (d x • (x-f x)) := by
        rw [Cost, mul_comm, mul_nsmul]
        exact nsmul_mem_nsmul (err _ xs)
      rw [sum_insert hx, card_insert_of_notMem hx]
      refine (e.plus (ih us)).up Subset.rfl ?_
      have w := Nat.mul_le_mul_right L (show d x ≤ 2 by have := hd _ xs; omega)
      rw [mul_add, add_mul, mul_one]
      omega
  refine mem_add.mpr ⟨_, in_cube cap, _, sum_err S Subset.rfl, ?_⟩
  rw [valOn, valOn, sum_image inj, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [read x hx, smul_sub]
  abel

private lemma recenter (S : Finset G) (f : G → G) (a t : G) :
    square (S.image fun x => f x - a) (t+a+a) = square (S.image f) t := by
  ext x
  constructor <;> intro h <;>
    obtain ⟨_, pair, rfl⟩ := mem_image.mp h <;>
    obtain ⟨_, left, _, right, rfl⟩ := Finset.mem_add.mp pair <;>
    obtain ⟨u, hu, rfl⟩ := mem_image.mp left <;>
    obtain ⟨v, hv, rfl⟩ := mem_image.mp right <;>
    refine mem_image.mpr ⟨_, add_mem_add (mem_image_of_mem _ hu) (mem_image_of_mem _ hv), ?_⟩ <;>
    abel
end transport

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
/-- A dense profile forces many distinct ternary sums, even after lifting its labels. -/
theorem digit_inverse_finite (H : Profile p A δ) (hp : p.Prime)
    (ne : A.Nonempty) (nus : NoUniqueSums A) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000)
    (size : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2) :
    ∃ C : Finset (ZMod p), ∃ t : ZMod p,
      (1 - 520 * δ) * T p ≤ C.card ∧ (C.card : ℝ) ≤ (1 + 3 * δ) * T p ∧
      (distance A (square C t) : ℝ) ≤ 2080 * δ * T p ^ 2 ∧
      (1 - 527 * δ) * log p ≤ log (cube C 3).card := by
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
  obtain ⟨C, _, a, _, t, cy, ⟨f, cov, err⟩, ov⟩ :=
    lift H.tests ne H.nonempty nus H.cover sz small deg w miss
  obtain ⟨cl, dist⟩ := compare_square (by omega) up cy sz ov
  have st' : s ≤ 2 * T p := st.trans (by nlinarith only [mul_le_mul_of_nonneg_right tiny tp.le, tp])
  have vl : (H.V.card : ℝ) ≤ (1 + 3 * δ) * T p :=
    vu.trans (by nlinarith only [st, mul_le_mul_of_nonneg_left st' hd.le])
  have le : H.e ≤ outer H.r := by have := H.tests.le; unfold outer; omega

  have csize : (1 - 520 * δ) * T p ≤ C.card := by
    have g : (H.Y.card : ℝ) ≤ C.card + 103 * (u : ℝ) := by exact_mod_cast cl
    have h : (1 - 518 * δ) * s ≤ C.card := by linarith only [g, yl, uu]
    have j := mul_le_mul_of_nonneg_left ts (show 0 ≤ 1 - 520 * δ by linarith)
    nlinarith only [h, j, mul_nonneg (sq_nonneg δ) sp.le, mul_pos hd sp]
  have dclose : (distance A (square C t) : ℝ) ≤ 2080 * δ * T p ^ 2 := by
    have d : (distance A (square C t) : ℝ) ≤ 104 * (H.Y.card : ℝ) * (u : ℝ) := by
      exact_mod_cast dist
    have ss : s ^ 2 ≤ 2 * T p ^ 2 := by
      unfold s Profile.scale
      rw [sq_sqrt (by positivity)]
      nlinarith only [size, mul_le_mul_of_nonneg_right tiny (sq_nonneg (T p)), sq_nonneg (T p)]
    have hh := mul_le_mul yb uu (Nat.cast_nonneg _) (by positivity)
    linarith only [d, hh, mul_le_mul_of_nonneg_left ss hd.le]
  let Z := H.Y.filter fun y => f y ∈ C
  have zy : Z ⊆ H.Y := filter_subset _ _
  have zv := zy.trans H.tests.good
  have im : Z.image f = C := by
    ext x
    constructor
    · intro h
      obtain ⟨_, hz, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hz).2
    intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (cov h)
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨hz,h⟩, rfl⟩
  let g (y : ZMod p) := f y - a
  have ge (x : ZMod p) : Cost H.B (outer H.r) (x - g x) := by
    convert (err x).rev.up H.tests.pb le using 1
    unfold g
    abel
  have gi : Set.InjOn g Z := by
    intro x hx y hy h
    by_contra n
    have b : 0 < (6 : ℕ) ^ H.d := by positivity
    have j : 0 < (6 : ℕ) ^ H.d * 7 ^ H.d := by positivity
    apply H.separation x (zy hx) y (zv hy) n 1 (by decide) b
    have z := (ge x).minus (ge y)
    rw [h, sub_sub_sub_cancel_right] at z
    rw [one_nsmul]
    exact z.up Subset.rfl (by have := Nat.le_mul_of_pos_left (outer H.r) j; omega)
  have zl : (1 - 520 * δ) * T p ≤ Z.card :=
    csize.trans (Nat.cast_le.mpr (by rw [← im]; exact card_image_le : C.card ≤ Z.card))
  have zu := card_le_card zv
  refine ⟨Z.image g, t+a+a, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn gi]
    exact zl
  · exact (Nat.cast_le.mpr (card_image_le.trans zu)).trans vl
  · unfold g
    rw [recenter, im]
    exact dclose
  have high := entropy_bound H hp ne nus rule priceBound
  have keep := move_digits gi (fun x _ => ge x)
  have cut : (cube H.V 3).card ≤
      (cube (Z.image g) 3).card * H.auxCount * 3^(H.V \ Z).card := by
    apply (card_le_card (split_cube zv 3)).trans
    apply card_add_le.trans
    exact Nat.mul_le_mul ((card_le_card keep).trans
      (card_add_le.trans (Nat.mul_le_mul_left _ (error_bound H zu)))) (cube_bound _ _)
  have auxpos : 0 < H.auxCount := by
    have h := error_bound H zu
    apply lt_of_lt_of_le _ h
    exact card_pos.mpr ⟨_, Cost.zero _ _⟩
  have low := log_le_log (Nat.cast_pos.mpr (cube_pos H.V (by decide : 0 < 3))) (Nat.cast_le.mpr cut)
  have pos : 0 < (cube (Z.image g) 3).card := cube_pos _ (by decide)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, card_sdiff_of_subset zv, Nat.cast_sub zu] at low
  have root : ((H.V.card : ℝ) - Z.card) * log 3 ≤ 523 * δ * log p := by
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_right vl l3.le, mul_le_mul_of_nonneg_right zl l3.le]
  have ap : log H.auxCount ≤ 2 * δ * log p := by
    rw [← eq]
    linarith only [aux, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left st' hd.le) l3.le]
  linarith only [root, ap, low, high]

/-- For large primes, every admissible set below the cutoff admits a square with many distinct ternary digit sums. -/
theorem digit_inverse (δ : ℝ) (hd : 0 < δ) (tiny : δ ≤ 1 / 1000) :
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, ∀ A : Finset (ZMod p), 2 ≤ A.card →
      HasNoUniqueRepresentation A → (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 →
      ∃ C : Finset (ZMod p), ∃ t : ZMod p,
      (1 - 520 * δ) * T p ≤ C.card ∧ (C.card : ℝ) ≤ (1 + 3 * δ) * T p ∧
      (distance A (square C t) : ℝ) ≤ 2080 * δ * T p ^ 2 ∧
      (1 - 527 * δ) * log p ≤ log (cube C 3).card := by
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
  exact digit_inverse_finite H hp ne nus hd tiny size

end
end Green27.Beat
