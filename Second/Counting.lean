/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Upper

@[expose] public section

/-!
# Sharpness for the two-gap construction

`first_eq` recovers the leading summand of a separated pair. Theorem `family_lower`
bounds the number of distinct sums uniformly in the stride.
-/

namespace Green27.Second

open HFold (quotient lowerDigit)
open Finset Referee Real
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- An index with a Boolean distinguishing a main term from a negative quotient. -/
abbrev Label := ℕ × Bool

/-- The integer represented by a label before reduction modulo the prime. -/
def value (p N a : ℕ) (u : Label) : ℤ := if u.2 then mainTerm p N a u.1 else lowerDigit p u.1

/-- Indices after the first point of the long negative progression. -/
def tailSet (N a : ℕ) : Finset ℕ :=
  (Icc 1 (N / step a)).image fun i => N % step a + i * step a

/-- Labels retained for the lower bound, omitting the first two indices. -/
def labels (N a : ℕ) : Finset Label :=
  (Icc 2 N ×ˢ {true}) ∪ ((Icc 2 (min a N) ∪ tailSet N a) ×ˢ {false})

variable {p N a i j : ℕ} {u v w z : Label}

lemma in_tail (ha : 1 ≤ a) (h : i ∈ tailSet N a) : a < i ∧ i ≤ N := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp h
  obtain ⟨lo, hi⟩ := mem_Icc.mp hj
  have g := Nat.mul_le_mul_right (step a) lo
  rw [one_mul] at g
  have b := Nat.mul_le_mul_right (step a) hi
  have c := Nat.mod_add_div' N (step a)
  unfold step at *
  omega

lemma label_size (ha : 1 ≤ a) (hn : 1 ≤ N) :
    (labels N a).card + 2 = N + min a N + N / step a := by
  have disj : Disjoint (Icc 2 (min a N)) (tailSet N a) :=
    disjoint_left.mpr fun _ h k => by have := mem_Icc.mp h; have := in_tail ha k; omega
  have t : (tailSet N a).card = N / step a := by
    unfold tailSet
    rw [card_image_of_injOn]
    · rw [Nat.card_Icc, Nat.add_sub_cancel]
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_right (show 0 < step a by unfold step; omega)
      (Nat.add_left_cancel eq)
  unfold labels
  rw [card_union_of_disjoint (by
        apply disjoint_left.mpr
        rintro ⟨i, b⟩ h k
        simp only [mem_product, mem_singleton] at h k
        cases b <;> simp_all),
      card_product, card_product, card_union_of_disjoint disj, t, card_singleton, card_singleton,
      mul_one, mul_one, Nat.card_Icc, Nat.card_Icc]
  omega

lemma in_labels (ha : 1 ≤ a) (hu : u ∈ labels N a) :
    (2 ≤ u.1 ∧ u.1 ≤ N) ∧ (value p N a u : ZMod p) ∈ base p N a := by
  rcases u with ⟨i, b⟩
  simp only [labels, mem_union, mem_product, mem_singleton, mem_Icc] at hu
  rcases hu with ⟨h, rfl⟩ | ⟨h | h, rfl⟩
  · exact ⟨h, mainTerm_mem h.2⟩
  · exact ⟨⟨h.1, by dsimp; omega⟩, lowerDigit_mem (by omega)⟩
  · have hi := in_tail ha h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨⟨by dsimp; omega, hi.2⟩, jump_mem (mem_Icc.mp hj).2⟩

lemma decay (h : i < j) : 3 * quotient p j ≤ quotient p i := by
  have := quotient_antitone (p := p) (show i + 1 ≤ j by omega)
  have := digit p i
  omega

lemma bounds (p N : ℕ) (ha : 1 ≤ a) (i : ℕ) :
    2 * quotient p i ≤ 3 * mainTerm p N a i ∧ mainTerm p N a i ≤ quotient p i + 2 := by
  have := decay (p := p) (show i < i + a by omega)
  have := small p N a i
  have pos : 0 ≤ quotient p (i + a) := by unfold quotient; positivity
  unfold mainTerm
  omega

lemma amplitude (p N : ℕ) (ha : 1 ≤ a) (u : Label) :
    2 * quotient p u.1 ≤ 3*|value p N a u| ∧ |value p N a u| ≤ quotient p u.1 + 2 := by
  have pos : 0 ≤ quotient p u.1 := by unfold quotient; positivity
  have := bounds p N ha u.1
  unfold value lowerDigit
  split
  · rw [abs_of_nonneg (by omega)]
    omega
  rw [abs_neg, abs_of_nonneg pos]
  omega

lemma apart (ha : 1 ≤ a) (hu : 9 ≤ quotient p u.1) (le : u.1 ≤ w.1) (ne : u ≠ w) :
    quotient p u.1 - 6 ≤ 3 * |value p N a u - value p N a w| := by
  rcases le.eq_or_lt with eq | lt
  · rcases u with ⟨i, b⟩
    rcases w with ⟨j, c⟩
    change i = j at eq
    subst j
    change 9 ≤ quotient p i at hu
    have := bounds p N ha i
    cases b <;> cases c <;> simp [value, lowerDigit] at ne ⊢
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  have t := abs_sub_abs_le_abs_sub (value p N a u) (value p N a w)
  have g := decay (p := p) lt
  have l := amplitude p N ha u
  have r := amplitude p N ha w
  omega

lemma closer (ha : 1 ≤ a) (hv : 9 ≤ quotient p v.1)
    (h : u.1 + 2 ≤ v.1) : 81 ≤ quotient p u.1 ∧ 9*|value p N a v| ≤ quotient p u.1 + 18 := by
  have := decay (p := p) (show u.1 < u.1 + 1 by omega)
  have := decay (p := p) (show u.1 + 1 < v.1 by omega)
  have := amplitude p N ha v
  omega

lemma first_eq (ha : 1 ≤ a) (hv : 9 ≤ quotient p v.1) (hz : 9 ≤ quotient p z.1)
    (h : u.1 + 2 ≤ v.1) (k : w.1 + 2 ≤ z.1) (le : u.1 ≤ w.1)
    (eq : value p N a u + value p N a v = value p N a w + value p N a z) : u = w := by
  by_contra ne
  have l := closer (N := N) ha hv h
  have r := closer (N := N) ha hz k
  have g := quotient_antitone (p := p) le
  have b := apart (p := p) (N := N) ha (by omega) le ne
  rw [show value p N a u - value p N a w = value p N a z - value p N a v by omega] at b
  have t := abs_sub (value p N a z) (value p N a v)
  omega

lemma unmod {x y : ℤ} (h : |x - y| < p) (e : (x : ZMod p) = y) : x = y := by
  have z : ((x - y : ℤ) : ZMod p) = 0 := by simp [e]
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  by_contra ne
  exact h.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) ((dvd_abs _ _).mpr d))

/-- Ordered pairs whose second index exceeds the first by at least two. -/
def far (L : Finset Label) := (L ×ˢ L).filter fun x => x.1.1 + 2 ≤ x.2.1

lemma ordered_count (L : Finset Label) : L.card ^ 2 ≤ 2 * (far L).card + 6 * L.card := by
  let G := (far L).image Prod.swap
  let B (i : Label) := ({i} : Finset Label) ×ˢ
    (Icc (i.1 - 1) (i.1 + 1) ×ˢ (univ : Finset Bool))
  have b : (L.biUnion B).card ≤ L.card * 6 := by
    apply card_biUnion_le_card_mul
    intro x _
    simp only [B, card_product, card_singleton, one_mul, Nat.card_Icc, card_univ, Fintype.card_bool]
    omega
  have g : L ×ˢ L ⊆ (far L ∪ G) ∪ L.biUnion B := by
    rintro ⟨x, y⟩ hx
    obtain ⟨i, j⟩ := mem_product.mp hx
    by_cases h : x.1 + 2 ≤ y.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
    by_cases k : y.1 + 2 ≤ x.1
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(y, x), mem_filter.mpr ⟨mem_product.mpr ⟨j, i⟩, k⟩, rfl⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨x, i, mem_product.mpr
      ⟨mem_singleton_self x, mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        mem_univ _⟩⟩⟩)
  have f := (card_le_card g).trans (card_union_le _ _)
  have l := (card_union_le (far L) G).trans (Nat.add_le_add_left card_image_le _)
  rw [sq, ← card_product]
  omega

lemma quotient_le (p : ℕ) (hi : 2 ≤ i) : 9 * quotient p i ≤ p := by
  have h := decay (p := p) (show 1 < i by omega)
  have f := decay (p := p) (show 0 < 1 by decide)
  rw [show quotient p 0 = (p : ℤ) by simp [quotient]] at f
  omega

lemma good_values (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a)
    (hu : u ∈ labels N a) : 9 ≤ quotient p u.1 ∧ 9*|value p N a u| ≤ p + 18 := by
  have h := (in_labels (p := p) ha hu).1
  have l := (ends hn hp ha).1.2
  unfold lowerDigit at l
  have r := quotient_antitone (p := p) h.2
  have top := quotient_le p h.1
  have b := amplitude p N ha u
  omega

/-- A lower bound on the number of distinct sums from separated labels. -/
theorem lower_count (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a) :
    (labels N a).card ^ 2 ≤ 2 * (base p N a + base p N a).card + 6 * (labels N a).card := by
  let L := labels N a
  let f (x : Label × Label) : ZMod p := ((value p N a x.1 + value p N a x.2 : ℤ) : ZMod p)
  have sub : (far L).image f ⊆ base p N a + base p N a := by
    intro x hx
    obtain ⟨⟨u, v⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp h).1
    simp only [f, Int.cast_add]
    exact add_mem_add (in_labels ha hu).2 (in_labels ha hv).2
  have inj : Set.InjOn f (↑(far L)) := by
    rintro ⟨u, v⟩ huv ⟨w, z⟩ hwz eq
    obtain ⟨l, h⟩ := mem_filter.mp huv
    obtain ⟨r, k⟩ := mem_filter.mp hwz
    obtain ⟨hu, hv⟩ := mem_product.mp l
    obtain ⟨hw, hz⟩ := mem_product.mp r
    dsimp only at hu hv hw hz h k
    have bu := good_values hn (by omega) ha hu
    have bv := good_values hn (by omega) ha hv
    have bw := good_values hn (by omega) ha hw
    have bz := good_values hn (by omega) ha hz
    have e : value p N a u + value p N a v = value p N a w + value p N a z := by
      apply unmod _ eq
      dsimp only
      apply abs_lt.mpr
      have t (x : Label) := abs_le.mp (le_refl |value p N a x|)
      have := t u
      have := t v
      have := t w
      have := t z
      omega
    have eu : u = w := by
      rcases le_total u.1 w.1 with le | le
      · exact first_eq ha bv.1 bz.1 h k le e
      exact (first_eq ha bz.1 bv.1 k h le e.symm).symm
    subst w
    have ev := add_left_cancel e
    have last (i j : Label) (hi : 9 ≤ quotient p i.1) (le : i.1 ≤ j.1)
        (e : value p N a i = value p N a j) : i = j := by
      by_contra ne
      have b := apart (N := N) ha hi le ne
      rw [e, sub_self, abs_zero] at b
      omega
    rcases le_total v.1 z.1 with le | le
    · rw [last v z bv.1 le ev]
    rw [last z v bz.1 le ev.symm]
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  exact (ordered_count L).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _)

lemma scales (hn : Nat.log 3 p = N + 2) (hp : 1 < p) :
    (N : ℝ) + 2 ≤ T p ∧ T p ≤ (N : ℝ) + 3 := by
  have h : (Nat.log 3 p : ℝ) ≤ T p := by
    simpa only [Nat.cast_ofNat, logb, T] using natLog_le_logb p 3
  rw [hn] at h
  push_cast at h
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
  rw [hn, show (N + 2).succ = N + 3 by omega] at top
  have pl : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hi := log_le_log pl (show (p : ℝ) ≤ 3 ^ (N + 3) by exact_mod_cast top.le)
  rw [log_pow] at hi
  push_cast at hi
  exact ⟨h, (div_le_iff₀ (log_pos (show (1 : ℝ) < 3 by norm_num))).mpr hi⟩

lemma enough_labels (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a)
    (hN : 1 ≤ N) :
    T p + √(2 * T p) ≤ ((labels N a).card : ℝ) + 10 := by
  let b := min a N
  let c := b + N / step a
  have hb : 1 ≤ b := by unfold b; omega
  have hc : 1 ≤ c := hb.trans (Nat.le_add_right _ _)
  have eq : N / step b = N / step a := by
    rcases le_total a N with l | l
    · rw [show b = a from min_eq_left l]
    rw [Nat.div_eq_of_lt (show N < step b by unfold step b; omega),
      Nat.div_eq_of_lt (show N < step a by unfold step; omega)]
  have k := (budget (N := N) hc).mp ⟨b, hb, by rw [eq]⟩
  have ks : 2 * (N : ℝ) ≤ ((c : ℝ) + 1) * (c + 2) := by exact_mod_cast k.le
  have hi := (scales hn hp).2
  have root : √(2 * T p) ≤ (c : ℝ) + 4 :=
    sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [ks, hi, Nat.cast_nonneg (α := ℝ) c]⟩
  have e : (labels N a).card + 2 = N + c := by
    rw [label_size ha hN]; unfold c b; omega
  have er := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at er
  linarith only [root, hi, er]

/-- Uniform lower bound on the actual squares in this construction,
including any collisions between sums. -/
theorem family_lower (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a) :
    √2 * T p * √(T p) - 40 * T p ≤ ((base p N a + base p N a).card : ℝ) - T p ^ 2 / 2 := by
  have hl : 4 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
  have h := enough_labels hn (by omega) ha (by omega)
  have lo := lower_count hn hp ha
  let v : ℝ := (labels N a).card
  let m : ℝ := (base p N a + base p N a).card
  have bound : v ^ 2 ≤ 2 * m + 6 * v := by unfold v m; exact_mod_cast lo
  have size := label_size ha (by omega : 1 ≤ N)
  have vu : v ≤ 3 * (N : ℝ) := by
    unfold v
    exact_mod_cast (show (labels N a).card ≤ 3 * N by have := Nat.div_le_self N (step a); omega)
  have ht := (scales hn (by omega)).1
  have tp : 2 ≤ T p := by linarith
  have root := sq_sqrt (show 0 ≤ 2 * T p by linarith)
  have sq : (T p + √(2 * T p)) ^ 2 ≤ (v + 10) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) h _
  change √2 * T p * √(T p) - 40 * T p ≤ m - T p ^ 2 / 2
  rw [mul_assoc, mul_comm (T p) (√(T p)), ← mul_assoc, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [bound, sq, root, vu, ht]

end Green27.Second
