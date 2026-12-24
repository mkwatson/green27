/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Paths

@[expose] public section

/-!
# A cyclic ternary seed

`Plan.balance` gives substitutions for the chords, paths and interval.
Theorem `Plan.size` counts the seed including both endpoints of the interval.
-/

namespace Green27.Second.Cycle.Plan

open HFold (quotient lowerDigit)
open Finset
open scoped Pointwise

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {N p i j : ℕ} (P : Plan N)

/-- The cyclic seed of chords, two paths and a central interval. -/
def seed (p : ℕ) : Finset (ZMod p) :=
  ((Icc 1 N).image fun i => (P.chord p i : ZMod p)) ∪
  ((Icc 1 P.k).image fun i => (lowerDigit p (P.negativeIndex i) : ZMod p)) ∪
  ((Icc 1 P.l).image fun i => (quotient p (P.positiveIndex i) : ZMod p)) ∪
  ((Icc (-(quotient p N)) (quotient p N)).image fun z : ℤ => (z : ZMod p))

lemma chord_mem (lo : 1 ≤ i) (hi : i ≤ N) : (P.chord p i : ZMod p) ∈ P.seed p :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨i, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩)))

lemma negative_mem (lo : 1 ≤ i) (hi : i ≤ P.k) : (lowerDigit p
    (P.negativeIndex i) : ZMod p) ∈ P.seed p :=
  mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨i, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩)))

lemma positive_mem (lo : 1 ≤ i) (hi : i ≤ P.l) : (quotient p
    (P.positiveIndex i) : ZMod p) ∈ P.seed p :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩))

lemma interval_mem {v : ℤ} (lo : -quotient p N ≤ v) (hi : v ≤
    quotient p N) : (v : ZMod p) ∈ P.seed p :=
  mem_union_right _ (mem_image.mpr ⟨v, mem_Icc.mpr ⟨lo, hi⟩, rfl⟩)

/-- The residue of `z` has an alternative triple in the cyclic seed. -/
def Good (p : ℕ) (z : ℤ) :=
  ∃ u ∈ P.seed p, ∃ v ∈ P.seed p, ∃ w ∈ P.seed p,
    (z : ZMod p) + z + z = u + v + w ∧ ¬ (u = z ∧ v = z ∧ w = z)

lemma middle (hp : 1 < p) (z : ℤ) (h : -quotient p N < z) (l : z < quotient p N) :
    P.Good p z := by
  have : Fact (1 < p) := ⟨hp⟩
  refine ⟨((z + 1 : ℤ) : ZMod p), P.interval_mem (by omega) (by omega), ((z - 1 : ℤ) : ZMod p),
    P.interval_mem (by omega) (by omega), z, P.interval_mem h.le l.le, ?_, ?_⟩
  · push_cast
    abel
  · rintro ⟨e, -, -⟩
    push_cast at e
    exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

lemma patch (hp : 1 < p) (z u v : ℤ) (hu : (u : ZMod p) ∈ P.seed p)
    (hv : (v : ZMod p) ∈ P.seed p)
    (lo : -quotient p N < 3 * z - (u + v)) (hi : 3 * z - (u + v) < quotient p N) :
    P.Good p z := by
  let w := 3 * z - (u + v)
  by_cases e : (w : ZMod p) = z
  · unfold Good
    rw [← e]
    exact P.middle hp w lo hi
  refine ⟨u, hu, v, hv, w, P.interval_mem lo.le hi.le, ?_, fun h => e h.2.2⟩
  have h : z + z + z = u + v + w := by unfold w; omega
  exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h

lemma bridge (hp : 1 < p) (endp : 27 ≤ quotient p N) (z u : ℤ) (hu : (u : ZMod p) ∈ P.seed p)
    (lo : -quotient p N - 11 ≤ 3 * z - u) (hi : 3 * z - u ≤ quotient p N + 11) :
    P.Good p z :=
  P.patch hp z u ((3 * z - u) / 2) hu (P.interval_mem (by omega) (by omega)) (by omega) (by omega)

lemma chord_good (hp : 1 < p) (endp : 27 ≤ quotient p N) (a : 1 ≤ i) (t : i ≤ N) :
    P.Good p (P.chord p i) := by
  have wide := P.width
  have large := P.large
  have bi := P.correction_bounds p i
  have z : quotient p 0 = p := by simp [quotient]
  by_cases one : i = 1
  · subst i
    have mem : ((P.chord p N + p : ℤ) : ZMod p) ∈ P.seed p := by
      simpa using P.chord_mem (p := p) (i := N) (by omega) le_rfl
    have bn := P.correction_bounds p N
    have d := digit p 0
    rw [zero_add] at d
    have f := digit p P.a
    apply P.bridge hp endp _ _ mem <;> unfold chord <;>
      rw [ite_eq_left (show 1 + P.a ≤ N by omega), ite_eq_right (show ¬ N + P.a ≤ N by omega),
        show N + P.a - N = P.a by omega, add_comm 1 P.a] <;> omega
  have prev := P.chord_mem (p := p) (i := i - 1) (by omega) (by omega)
  have bn := P.correction_bounds p (i - 1)
  have d := digit p (i - 1)
  rw [Nat.sub_add_cancel a] at d
  by_cases le : i + P.a ≤ N
  · have f := digit p (i - 1 + P.a)
    rw [show i - 1 + P.a + 1 = i + P.a by omega] at f
    apply P.bridge hp endp _ _ prev <;> unfold chord <;>
      rw [ite_eq_left le, ite_eq_left (show i - 1 + P.a ≤ N by omega)] <;> omega
  by_cases wrap : i + P.a = N + 1
  · have mem : ((P.chord p (i - 1) - p : ℤ) : ZMod p) ∈ P.seed p := by simpa using prev
    have f := digit p 0
    rw [zero_add] at f
    apply P.bridge hp endp _ _ mem <;> unfold chord <;>
      rw [ite_eq_right le, ite_eq_left (show i - 1 + P.a ≤ N by omega),
        show i + P.a - N = 1 by omega, show i - 1 + P.a = N by omega] <;> omega
  have f := digit p (i - 1 + P.a - N)
  rw [show i - 1 + P.a - N + 1 = i + P.a - N by omega] at f
  apply P.bridge hp endp _ _ prev <;> unfold chord <;>
    rw [ite_eq_right le, ite_eq_right (show ¬ i - 1 + P.a ≤ N by omega)] <;> omega

lemma full (z u v w : ℤ) (hu : (u : ZMod p) ∈ P.seed p)
    (hv : (v : ZMod p) ∈ P.seed p) (hw : (w : ZMod p) ∈ P.seed p)
    (ne : (u : ZMod p) ≠ z) (he : 3 * z = u + v + w) : P.Good p z := by
  have h : z + z + z = u + v + w := by omega
  exact ⟨u, hu, v, hv, w, hw, by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h,
    fun t => ne t.1⟩

lemma negative_good (hp : 1 < p) (endp : 27 ≤ quotient p N) (hi : i < P.k) :
    P.Good p (lowerDigit p (P.negativeIndex (i + 1))) := by
  have width := P.width
  have large := P.large
  have le : P.negativeIndex (i + 1) ≤ N := (P.negative_bounds hi).2.1
  have g := P.negative_step hi
  by_cases h : i < P.d
  · rw [ite_eq_left h] at g
    have mb := P.chord_mem (p := p) (i := P.negativeIndex i + P.a) (by omega) (by omega)
    have ub := P.negative_second p h (by omega)
    have id : P.chord p (P.negativeIndex i + P.a) = quotient p
        (P.negativeIndex i + P.a) - 3 * quotient p (P.negativeIndex (i + 1)) := by
      rw [chord, ite_eq_left (by omega), ub, show P.negativeIndex i + P.a + P.a + 1 =
          P.negativeIndex (i + 1) by omega]
      omega
    by_cases z : i = 0
    · subst i
      have f : P.negativeIndex 0 = 0 := by simp [negativeIndex]
      have sn : P.negativeIndex (0 + 1) < N := by omega
      have ne := (lowerDigit_ne (p := p) sn (by omega)).symm
      have m : (lowerDigit p N : ZMod p) ∈ P.seed p := by
        unfold lowerDigit; exact P.interval_mem (by omega) (by omega)
      apply P.full _ _ _ _ m (P.chord_mem (i := N) (by omega) le_rfl) mb ne
      rw [id, chord, ite_eq_right (show ¬ N + P.a ≤ N by omega),
        show N + P.a - N = P.a by omega, f, zero_add P.a]
      have a : P.correction p N = 0 := by rw [correction, ite_eq_left (by omega)]
      unfold lowerDigit
      omega
    have ne := lowerDigit_ne (p := p) (show P.negativeIndex i < P.negativeIndex (i + 1) by omega)
      (by have := quotient_antitone (p := p) le; omega)
    have yi := (P.negative_bounds hi.le).1
    apply P.full _ _ _ _ (P.negative_mem (i := i) (by omega) hi.le)
      (P.chord_mem (i := P.negativeIndex i) (by omega) (by omega)) mb ne
    rw [id, chord, ite_eq_left (by omega), P.negative_first p h]
    unfold lowerDigit
    omega
  rw [ite_eq_right h] at g
  have := P.dpos
  have yi := (P.negative_bounds hi.le).1
  have small := P.correction_bounds p (P.negativeIndex i)
  have f := digit p (P.negativeIndex i + P.a)
  rw [← g] at f
  apply P.patch hp _ _ _ (P.negative_mem (i := i) (by omega) hi.le)
    (P.chord_mem (i := P.negativeIndex i) (by omega) (by omega)) <;>
    unfold lowerDigit chord <;> rw [ite_eq_left (by omega)] <;> omega

lemma different (endp : 27 ≤ quotient p N) (lt : i < j) (le : j ≤ N) :
    (quotient p j : ZMod p) ≠ quotient p i := by
  intro e
  apply lowerDigit_ne (p := p) lt (by have := quotient_antitone (p := p) le; omega)
  simp only [lowerDigit, Int.cast_neg, e]

lemma positive_good (hp : 1 < p) (endp : 27 ≤ quotient p N) (hi : i < P.l) :
    P.Good p (quotient p (if i = 0 then N else P.positiveIndex i)) := by
  have width := P.width
  have large := P.large
  have le : P.positiveIndex (i + 1) ≤ N := (P.positive_bounds hi).2.1
  have g := P.positive_step hi
  have positive_mem' := P.positive_mem (p := p) (i := i + 1) (by omega) hi
  by_cases h : i < P.e
  · rw [ite_eq_left h] at g
    have mb := P.chord_mem (p := p) (i := P.positiveIndex i + P.a - 1) (by omega) (by omega)
    have ub := P.positive_second p h (by omega)
    have id : P.chord p (P.positiveIndex i + P.a - 1) =
        quotient p (P.positiveIndex i + P.a - 1) - quotient p (P.positiveIndex (i + 1)) +
        (3 * quotient p ((if i = 0 then N - 1 else P.positiveIndex i - 1) + 1) - quotient p
            (if i = 0 then N - 1 else P.positiveIndex i - 1)) := by
      rw [chord, ite_eq_left (by omega), ub, show P.positiveIndex i + P.a - 1 + P.a =
          P.positiveIndex (i + 1) by omega]
    by_cases z : i = 0
    · subst i
      have f : P.positiveIndex 0 = 0 := by simp [positiveIndex]
      have ne := (different endp (show P.positiveIndex (0 + 1) < N by omega) le_rfl).symm
      rw [ite_eq_left rfl]
      apply P.full _ _ _ _ positive_mem' (P.chord_mem (i := N - 1) (by omega) (by omega)) mb ne
      rw [id, chord, ite_eq_right (show ¬ N - 1 + P.a ≤ N by omega),
        show N - 1 + P.a - N = P.a - 1 by omega, f, zero_add P.a, ite_eq_left rfl,
        show N - 1 + 1 = N by omega]
      have a : P.correction p (N - 1) = 0 := by rw [correction, ite_eq_left (by omega)]
      omega
    have wi := (P.positive_bounds hi.le).1
    have pos : 2 ≤ P.positiveIndex i := by
      have mm := Nat.le_mul_of_pos_left (2 * P.a - 1) (show 0 < i by omega)
      rw [P.positive_double h]; omega
    rw [ite_eq_right z]
    apply P.full _ _ _ _ positive_mem' (P.chord_mem (i :=
        P.positiveIndex i - 1) (by omega) (by omega)) mb
      (different endp (by omega) le)
    rw [id, chord, ite_eq_left (by omega), P.positive_first p h (by omega),
      show P.positiveIndex i - 1 + P.a = P.positiveIndex i + P.a - 1 by omega, ite_eq_right z,
          show P.positiveIndex i - 1 + 1 = P.positiveIndex i by omega]
    omega
  rw [ite_eq_right h] at g
  have := P.epos
  have pos : 2 ≤ P.positiveIndex i := by
    have w := Nat.le_mul_of_pos_left P.a (show 0 < i by omega)
    have v := Nat.mul_le_mul_left i (show 5 ≤ P.a by omega)
    unfold positiveIndex
    rw [Nat.add_mul]
    omega
  have small := P.correction_bounds p (P.positiveIndex i - 1)
  have f := digit p (P.positiveIndex i - 1)
  rw [show P.positiveIndex i - 1 + 1 = P.positiveIndex i by omega] at f
  rw [ite_eq_right (show i ≠ 0 by omega)]
  apply P.patch hp _ _ _ positive_mem' (P.chord_mem (i :=
      P.positiveIndex i - 1) (by omega) (by omega)) <;>
    rw [chord, ite_eq_left (by omega), show P.positiveIndex i - 1 + P.a =
        P.positiveIndex (i + 1) by omega] <;> omega

/-- Each seed element has a nonconstant replacement for its triple. -/
theorem balance (hp : 1 < p) (endp : 27 ≤ quotient p N) : IsTernaryBalanced (P.seed p) := by
  have lo : P.Good p (lowerDigit p N) := by
    have h := P.negative_good hp endp (i := P.k - 1) (by have := P.dk; have := P.dpos; omega)
    rw [Nat.sub_add_cancel (P.dpos.trans P.dk), P.negative_end] at h
    exact h
  have hi : P.Good p (quotient p N) := by
    have h := P.positive_good hp endp (i := 0) (P.epos.trans P.el)
    rw [ite_eq_left rfl] at h
    exact h
  intro z hz
  simp only [seed, mem_union, mem_image, mem_Icc] at hz
  rcases hz with ((⟨i, ⟨u, v⟩, rfl⟩ | ⟨i, ⟨u, v⟩, rfl⟩) | ⟨i, ⟨u, v⟩, rfl⟩) | ⟨i, ⟨u, v⟩, rfl⟩
  · exact P.chord_good hp endp u v
  · have g := P.negative_good hp endp (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel u] at g
    exact g
  · rcases v.eq_or_lt with e | e
    · rw [e, P.positive_end]
      exact hi
    have g := P.positive_good hp endp e
    rw [ite_eq_right (show i ≠ 0 by omega)] at g
    exact g
  rcases u.eq_or_lt with g | g
  · subst i; exact lo
  rcases v.eq_or_lt with h | h
  · subst i; exact hi
  exact P.middle hp i g h

/-- The two paths use `a` terms in total and the interval uses at most 161. -/
theorem size (cap : quotient p N ≤ 80) : (P.seed p).card ≤ N + P.a + 161 := by
  have iv : ((Icc (-quotient p N) (quotient p N)).image fun i : ℤ => (i : ZMod p)).card ≤ 161 := by
    apply card_image_le.trans
    rw [Int.card_Icc]
    omega
  unfold seed
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) iv)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) card_image_le) le_rfl)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_image_le
    card_image_le) le_rfl) le_rfl)
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have := P.count
  omega

end Green27.Second.Cycle.Plan
