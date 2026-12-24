/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Winding

@[expose] public section

/-!
# Corrections on the two paths

The lemmas `negative_second` and `positive_second` compute the corrections on double
steps. The first term in each step has correction zero.
-/

namespace Green27.Second.Cycle.Plan

open HFold (quotient)
open Finset
open scoped Pointwise

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {N p i j : ℕ} (P : Plan N)

/-- Index of the negative quotient after `i` steps. -/
def negativeIndex (i : ℕ) := (i + min i P.d) * P.a + i

/-- Index of the positive quotient after `i` steps. -/
def positiveIndex (i : ℕ) := (i + min i P.e) * P.a - i

/-- Signed digit assigned to a chord by the double steps of the two paths. -/
def correction (p i : ℕ) : ℤ :=
  if N - P.a < i then 0
  else if i % P.a < P.d then
    if i % (2 * P.a + 1) = P.a then quotient p (i + P.a) - 3 * quotient p (i + P.a + 1) else 0
  else if i % (2 * P.a - 1) = P.a - 1 then
    let z := if i < P.a then N - 1 else i - P.a
    3 * quotient p (z + 1) - quotient p z
  else 0

/-- Difference of quotients across a cyclic gap with its digit correction. -/
def chord (p i : ℕ) := quotient p i - quotient p (if i + P.a ≤
    N then i + P.a else i + P.a - N) + P.correction p i

lemma correction_bounds (p i : ℕ) : -2 ≤ P.correction p i ∧ P.correction p i ≤ 2 := by
  unfold correction
  split
  · omega
  split
  · have := digit p (i + P.a)
    split <;> omega
  split
  · have := digit p (if i < P.a then N - 1 else i - P.a)
    dsimp only
    omega
  omega

lemma negative_end : P.negativeIndex P.k = N := by simp only [negativeIndex, min_eq_right P.dk, P.y]

lemma positive_end : P.positiveIndex P.l = N := by simp only [positiveIndex,
    min_eq_right P.el, P.w, Nat.add_sub_cancel]

lemma negative_step (_hi : i < P.k) :
    P.negativeIndex (i + 1) = P.negativeIndex i + (if i < P.d then 2 * P.a else P.a) + 1 := by
  unfold negativeIndex
  split
  · rename_i h
    rw [min_eq_left (show i + 1 ≤ P.d by omega), min_eq_left h.le]
    ring
  rename_i h
  rw [min_eq_right (show P.d ≤ i + 1 by omega), min_eq_right (show P.d ≤ i by omega)]
  ring

lemma positive_step (_hi : i < P.l) :
    P.positiveIndex (i + 1) + 1 = P.positiveIndex i + (if i < P.e then 2 * P.a else P.a) := by
  have := P.width
  have h1 : i ≤ (i + min i P.e) * P.a := by
    apply le_trans (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : i + 1 ≤ (i + 1 + min (i + 1) P.e) * P.a := by
    apply le_trans (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_right _ (by omega)
  have id : (i + 1 + min (i + 1) P.e) * P.a =
      (i + min i P.e) * P.a + (if i < P.e then 2 * P.a else P.a) := by
    split
    · rename_i h
      rw [min_eq_left (show i + 1 ≤ P.e by omega), min_eq_left h.le]
      ring
    rename_i h
    rw [min_eq_right (show P.e ≤ i + 1 by omega), min_eq_right (show P.e ≤ i by omega)]
    ring
  unfold positiveIndex
  omega

lemma negative_bounds (hi : i ≤ P.k) : i ≤ P.negativeIndex i ∧ P.negativeIndex i ≤ N ∧
    (i < P.k → P.negativeIndex i < N) := by
  have h := Nat.mul_le_mul_right P.a (Nat.add_le_add hi (min_le_right i P.d))
  have g := P.y
  unfold negativeIndex
  omega

lemma positive_bounds (hi : i ≤ P.l) : i ≤ P.positiveIndex i ∧ P.positiveIndex i ≤ N ∧
    (i < P.l → P.positiveIndex i < N) := by
  have h := Nat.mul_le_mul_right P.a (Nat.add_le_add
    (le_refl P.l) (show min i P.e ≤ P.e from min_le_right _ _))
  have g := P.w
  have f := Nat.mul_le_mul_left (P.l - i) (show 2 ≤ P.a by have := P.width; omega)
  have e := Nat.mul_le_mul_left i (show 2 ≤ P.a by have := P.width; omega)
  rw [mul_two, Nat.sub_mul P.l i P.a] at f
  have mon := Nat.mul_le_mul_right P.a hi
  rw [Nat.add_mul, Nat.add_mul] at h
  rw [Nat.add_mul] at g
  unfold positiveIndex
  rw [Nat.add_mul]
  omega

lemma mod_eq {z u t v : ℕ} (h : z = u + v * t) (lt : u < t) : z % t = u := by
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]

lemma negative_double (hi : i < P.d) : P.negativeIndex i = i * (2 * P.a + 1) := by
  rw [negativeIndex, min_eq_left hi.le]; ring

lemma positive_double (hi : i < P.e) : P.positiveIndex i = i * (2 * P.a - 1) := by
  rw [positiveIndex, min_eq_left hi.le, Nat.mul_sub, Nat.mul_one]
  rw [show (i + i) * P.a = i * (2 * P.a) by ring]

lemma negative_first (p : ℕ) (hi : i < P.d) : P.correction p (P.negativeIndex i) = 0 := by
  have := P.width
  have := P.disjoint
  have g := P.negative_double hi
  have r : P.negativeIndex i % P.a = i := by
    apply mod_eq (v := i + i) _ (by omega)
    rw [g]; ring
  have t : P.negativeIndex i % (2 * P.a + 1) = 0 := by rw [g, Nat.mul_mod_left]
  unfold correction
  rw [r, t, ite_eq_left hi, ite_eq_right (show ¬0 = P.a by omega)]
  simp

lemma negative_second (p : ℕ) (hi : i < P.d) (le : P.negativeIndex i + 2 * P.a + 1 ≤ N) :
    P.correction p (P.negativeIndex i + P.a) =
      quotient p (P.negativeIndex i + P.a + P.a) - 3 * quotient p
          (P.negativeIndex i + P.a + P.a + 1) := by
  have := P.width
  have := P.disjoint
  have g := P.negative_double hi
  have r : (P.negativeIndex i + P.a) % P.a = i := by
    apply mod_eq (v := i + i + 1) _ (by omega)
    rw [g]; ring
  have t : (P.negativeIndex i + P.a) % (2 * P.a + 1) = P.a :=
    mod_eq (v := i) (by rw [g, add_comm]) (by omega)
  unfold correction
  rw [r, t, ite_eq_right (by omega), ite_eq_left hi, ite_eq_left rfl]

lemma positive_first (p : ℕ) (hi : i < P.e) (pos : 0 < i) :
    P.correction p (P.positiveIndex i - 1) = 0 := by
  have := P.width
  have := P.disjoint
  have g := P.positive_double hi
  have m : P.positiveIndex i + i = (i + i) * P.a := by
    rw [g, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel
      (show i ≤ i * (2 * P.a) from Nat.le_mul_of_pos_right _ (by omega))]
    ring
  have r : (P.positiveIndex i - 1) % P.a = P.a - 1 - i := by
    apply mod_eq (v := i + i - 1) _ (by omega)
    have h : (i + i - 1) * P.a + P.a = (i + i) * P.a := by
      rw [← Nat.succ_mul, show (i + i - 1).succ = i + i by omega]
    omega
  have t : (P.positiveIndex i - 1) % (2 * P.a - 1) = 2 * P.a - 2 := by
    apply mod_eq (v := i - 1) _ (by omega)
    have h : (i - 1) * (2 * P.a - 1) + (2 * P.a - 1) = i * (2 * P.a - 1) := by
      rw [← Nat.succ_mul, show (i - 1).succ = i by omega]
    omega
  unfold correction
  rw [r, t, ite_eq_right (show ¬ P.a - 1 - i < P.d by omega), ite_eq_right
      (show ¬ 2 * P.a - 2 = P.a - 1 by omega)]
  simp

lemma positive_second (p : ℕ) (hi : i < P.e) (le : P.positiveIndex i + 2 * P.a ≤ N + 1) :
    P.correction p (P.positiveIndex i + P.a - 1) =
      let z := if i = 0 then N - 1 else P.positiveIndex i - 1
      3 * quotient p (z + 1) - quotient p z := by
  have := P.width
  have := P.disjoint
  have g := P.positive_double hi
  have m : P.positiveIndex i + i = (i + i) * P.a := by
    rw [g, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel
      (show i ≤ i * (2 * P.a) from Nat.le_mul_of_pos_right _ (by omega))]
    ring
  have r : (P.positiveIndex i + P.a - 1) % P.a = P.a - 1 - i := by
    apply mod_eq (v := i + i) _ (by omega)
    omega
  have t : (P.positiveIndex i + P.a - 1) % (2 * P.a - 1) = P.a - 1 :=
    mod_eq (v := i) (by omega) (by omega)
  have e : (if P.positiveIndex i + P.a - 1 < P.a then N -
      1 else P.positiveIndex i + P.a - 1 - P.a) =
      (if i = 0 then N - 1 else P.positiveIndex i - 1) := by
    have f := P.positive_bounds (hi.le.trans P.el)
    split_ifs <;> first | omega | (subst i; simp [positiveIndex] at *; omega)
  unfold correction
  rw [r, t, ite_eq_right (by omega : ¬N - P.a < P.positiveIndex i + P.a - 1),
      ite_eq_right (by omega : ¬ P.a - 1 - i < P.d), ite_eq_left rfl, e]

end Green27.Second.Cycle.Plan
