/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.One

@[expose] public section

/-!
# Signed ternary digits of a pair sum

`identify` determines the code modulo a power of three. Theorem `decode` recovers
each digit at a positive index when the four vertices are distinct.
-/

namespace Green27.Second.Cycle

open HFold (quotient)
open Finset
open scoped Pointwise

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- Ordered source and target indices of one term in the cyclic seed. -/
abbrev Edge := ℕ × ℕ

/-- An ordered pair of directed edges. -/
abbrev Pair := Edge × Edge

/-- The four endpoints of the pair are distinct. -/
def clean (u : Pair) : Prop :=
  u.1.1 ≠ u.2.1 ∧ u.1.2 ≠ u.2.2 ∧ u.1.1 ≠ u.1.2 ∧ u.2.1 ≠ u.2.2 ∧
  u.1.1 ≠ u.2.2 ∧ u.2.1 ≠ u.1.2

/-- Place value of index `i` in the length-`n` code. -/
def weight (n i : ℕ) : ℤ := if i ≤ n then 3 ^ (n - i) else 0

/-- Indicator of a given vertex. -/
def bit (i j : ℕ) : ℤ := if i = j then 1 else 0

/-- Signed excess of sources over targets at a vertex. -/
def coeff (u : Pair) (j : ℕ) :=
  bit u.1.1 j - bit u.1.2 j + (bit u.2.1 j - bit u.2.2 j)

/-- The signed base-three encoding of the four endpoints. -/
def code (u : Pair) (n : ℕ) :=
  weight n u.1.1 - weight n u.1.2 + (weight n u.2.1 - weight n u.2.2)

variable {n p N i j : ℕ} {u v : Pair}

lemma digit_pos (h : clean u) :
    coeff u j = 1 ↔ j = u.1.1 ∨ j = u.2.1 := by
  unfold clean at h
  unfold coeff bit
  split_ifs <;> omega

lemma digit_neg (h : clean u) :
    coeff u j = -1 ↔ j = u.1.2 ∨ j = u.2.2 := by
  unfold clean at h
  unfold coeff bit
  split_ifs <;> omega

lemma unit_digit (h : clean u) : -1 ≤ coeff u j ∧ coeff u j ≤ 1 := by
  unfold clean at h
  unfold coeff bit
  split_ifs <;> omega

lemma next_weight (n i : ℕ) : weight (n + 1) i = 3 * weight n i + bit i (n + 1) := by
  unfold weight bit
  by_cases h : i ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right (by omega),
        show n + 1 - i = n - i + 1 by omega, pow_succ]
    ring
  by_cases e : i = n + 1
  · simp [e]
  rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right e]
  ring

lemma next_code (u : Pair) (n : ℕ) :
    code u (n + 1) = 3 * code u n + coeff u (n + 1) := by
  simp only [code, coeff, next_weight]; ring

/-- Congruent codes of disjoint pairs agree at every positive digit position. -/
lemma decode (hu : clean u) (hv : clean v)
    (key : (3 : ℤ) ^ n ∣ code u n - code v n) (pos : 0 < j) (hi : j ≤ n) :
    coeff u j = coeff v j := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨z, hz⟩ := key
    rw [next_code, next_code, pow_succ, mul_right_comm] at hz
    have := unit_digit (j := n + 1) hu
    have := unit_digit (j := n + 1) hv
    rcases hi.eq_or_lt with e | e
    · rw [e]; omega
    exact ih ⟨z, by omega⟩ (by omega)

lemma same_two {a b c d : ℕ} (ne : a ≠ b) (ne' : c ≠ d) (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) (hd : d ≤ N) (eq : ∀ j, 0 < j → j ≤ N → (j = a ∨ j = b ↔ j = c ∨ j = d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have e1 : a = 0 ∨ a = c ∨ a = d := by
    by_cases f : a = 0
    · exact .inl f
    exact .inr ((eq a (by omega) ha).mp (.inl rfl))
  have e2 : b = 0 ∨ b = c ∨ b = d := by
    by_cases f : b = 0
    · exact .inl f
    exact .inr ((eq b (by omega) hb).mp (.inr rfl))
  have e3 : c = 0 ∨ c = a ∨ c = b := by
    by_cases f : c = 0
    · exact .inl f
    exact .inr ((eq c (by omega) hc).mpr (.inl rfl))
  have e4 : d = 0 ∨ d = a ∨ d = b := by
    by_cases f : d = 0
    · exact .inl f
    exact .inr ((eq d (by omega) hd).mpr (.inr rfl))
  grind

lemma rounding (p : ℕ) (le : i ≤ N) :
    0 ≤ (p : ℤ) * weight N i - 3 ^ N * quotient p i ∧
    (p : ℤ) * weight N i - 3 ^ N * quotient p i ≤ 3 ^ N := by
  have m : (3 : ℤ) ^ i * quotient p i ≤ p := by
    unfold quotient; exact_mod_cast Nat.mul_div_le p (3 ^ i)
  have h : (p : ℤ) < 3 ^ i * (quotient p i + 1) := by
    unfold quotient
    exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < (3 : ℕ) ^ i by positivity)).mp
      (Nat.lt_succ_self (p / 3 ^ i)) |>.trans_eq (mul_comm _ _)
  have e : (3 : ℤ) ^ N = 3 ^ i * weight N i := by rw [weight,
      ite_eq_left le, ← pow_add, Nat.add_sub_of_le le]
  have t : 0 ≤ weight N i := by rw [weight, ite_eq_left le]; positivity
  rw [e]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right m t, mul_le_mul_of_nonneg_right h.le t]

variable (P : Plan N)

/-- Target of the chord starting at index `i`. -/
def endpoint (P : Plan N) (i : ℕ) := if i + P.a ≤ N then i + P.a else i + P.a - N

/-- Integer carried by an edge, including the correction on a chord. -/
def value (P : Plan N) (p : ℕ) (e : Edge) :=
  quotient p e.1 - quotient p e.2 + if e.1 = 0 ∨ e.2 = 0 then 0 else P.correction p e.1

/-- Both endpoints are within the index range. -/
def bounded (N : ℕ) (e : Edge) := e.1 ≤ N ∧ e.2 ≤ N

/-- Integer sum of the two edge values. -/
def total (P : Plan N) (p : ℕ) (u : Pair) := value P p u.1 + value P p u.2

lemma round_edge (p : ℕ) {e : Edge} (b : bounded N e) :
    |(p : ℤ) * (weight N e.1 - weight N e.2) - 3 ^ N * value P p e| ≤ 3 * 3 ^ N := by
  have v := rounding p b.1
  have w := rounding p b.2
  have a : (0 : ℤ) ≤ 3 ^ N := by positivity
  have f := P.correction_bounds p e.1
  unfold value
  apply abs_le.mpr
  split <;> constructor <;>
    linarith only [a, v.1, v.2, w.1, w.2, mul_le_mul_of_nonneg_left f.1 a,
      mul_le_mul_of_nonneg_left f.2 a]

lemma round_pair (p : ℕ) (h : bounded N u.1 ∧ bounded N u.2) :
    |(p : ℤ) * code u N - 3 ^ N * total P p u| ≤ 6 * 3 ^ N := by
  have a := abs_le.mp (round_edge P p h.1)
  have b := abs_le.mp (round_edge P p h.2)
  unfold code total
  apply abs_le.mpr
  constructor <;> linarith only [a, b]

/-- Equal pair sums modulo `p` give equal codes modulo `3 ^ N`. -/
lemma identify (lo : 27 ≤ quotient p N) (h : bounded N u.1 ∧ bounded N u.2)
    (k : bounded N v.1 ∧ bounded N v.2)
    (eq : (total P p u : ZMod p) = total P p v) :
    (3 : ℤ) ^ N ∣ code u N - code v N := by
  have d : ((total P p u - total P p v : ℤ) : ZMod p) = 0 := by simp [eq]
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp d
  have a := abs_le.mp (round_pair P p h)
  have b := abs_le.mp (round_pair P p k)
  have m : 12 * (3 : ℤ) ^ N < p := by
    have c : (3 : ℤ) ^ N * quotient p N ≤ p := by
      unfold quotient; exact_mod_cast Nat.mul_div_le p (3 ^ N)
    exact lt_of_lt_of_le (by rw [mul_comm]; gcongr; omega) c
  refine ⟨z, ?_⟩
  have small : |(p : ℤ) * (code u N - code v N - 3 ^ N * z)| < p := by
    apply abs_lt.mpr
    constructor <;> linarith only [m, a, b, congrArg ((3 : ℤ) ^ N * ·) hz]
  by_contra e
  have nz := sub_ne_zero.mpr e
  have pp : 0 < (p : ℤ) := lt_trans (by positivity) m
  exact small.not_ge (Int.le_of_dvd (abs_pos.mpr (mul_ne_zero pp.ne' nz))
    ((dvd_abs _ _).mpr (dvd_mul_right _ _)))

end Green27.Second.Cycle
