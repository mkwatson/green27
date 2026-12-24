/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
The two-gap construction modifies Zecheng Li's ternary progressions.
-/
module

public import Second.Seed

@[expose] public section

/-!
# Ternary substitutions spanning two gaps

`telescope` absorbs a discarded digit into the second difference term.
The resulting seed satisfies `balance` and the cardinality estimate `count`.
-/

namespace Green27.Second

open HFold (quotient lowerDigit)
open Finset
set_option Elab.async false
set_option maxHeartbeats 900000

variable {p N a : ℕ}

/-- The stride of a double step with gap `a`. -/
def step (a : ℕ) := 2 * a + 1

/-- The digit added to the second difference in a double step. -/
def bump (p N a i : ℕ) : ℤ :=
  if i % step a = (N % step a + a) % step a then
    quotient p (i + a) - 3 * quotient p (i + a + 1)
  else 0

/-- The corrected difference of quotients at indices `i` and `i + a`. -/
def mainTerm (p N a i : ℕ) := quotient p i - quotient p (i + a) + bump p N a i

lemma small (p N a i : ℕ) : 0 ≤ bump p N a i ∧ bump p N a i ≤ 2 := by
  unfold bump
  split
  · exact digit _ _
  · omega

/-- Two consecutive differences advance the negative path by a full stride. -/
lemma telescope (p N : ℕ) (ha : 1 ≤ a) {j : ℕ} (hj : j % step a = N % step a) :
    lowerDigit p j + mainTerm p N a j + mainTerm p N a (j + a) = 3 * lowerDigit p (j + step a) := by
  have h : (j + a) % step a = (N % step a + a) % step a := by
    rw [← hj, Nat.mod_add_mod]
  have ne : j % step a ≠ (N % step a + a) % step a := by
    rw [← h]
    intro e
    have hh := Nat.mod_lt j (show 0 < step a by unfold step; omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show a < step a by unfold step; omega)] at e
    by_cases lo : j % step a + a < step a
    · rw [Nat.mod_eq_of_lt lo] at e
      omega
    have hu : j % step a + a - step a < step a := by unfold step at *; omega
    rw [Nat.mod_eq_sub_mod (show step a ≤ j % step a + a by omega), Nat.mod_eq_of_lt hu] at e
    unfold step at *
    omega
  simp only [mainTerm, bump, ite_eq_right ne, ite_eq_left h, lowerDigit,
      show j + step a = j + a + a + 1 by unfold step; omega]
  omega

/-- The two-gap seed, including the interval joining the final terms. -/
def base (p N a : ℕ) : Finset (ZMod p) :=
  ((range (N + 1)).image fun i => (mainTerm p N a i : ZMod p)) ∪
  ((range (a + 1)).image fun j => (lowerDigit p j : ZMod p)) ∪
  ((range (N / step a + 1)).image fun j => (lowerDigit p (N % step a + j * step a) : ZMod p)) ∪
  ((Icc (lowerDigit p N) (mainTerm p N a N)).image fun z : ℤ => (z : ZMod p))

lemma mainTerm_mem {i : ℕ} (hi : i ≤ N) : (mainTerm p N a i : ZMod p) ∈ base p N a :=
  mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
    mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩

lemma lowerDigit_mem {j : ℕ} (hj : j ≤ a) : (lowerDigit p j : ZMod p) ∈ base p N a :=
  mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
    mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩

lemma jump_mem {i : ℕ} (hi : i ≤ N / step a) :
    (lowerDigit p (N % step a + i * step a) : ZMod p) ∈ base p N a :=
  mem_union_left _ <| mem_union_right _ <|
    mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩

lemma interval_mem {z : ℤ} (hl : lowerDigit p N ≤ z) (hr : z ≤ mainTerm p N a N) :
    (z : ZMod p) ∈ base p N a :=
  mem_union_right _ <| mem_image.mpr ⟨z, mem_Icc.mpr ⟨hl, hr⟩, rfl⟩

lemma quotient_antitone {i j : ℕ} (h : i ≤ j) : quotient p j ≤ quotient p i := by
  unfold quotient
  norm_cast
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 3) h) (by positivity)

lemma ends (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a) :
    (-26 ≤ lowerDigit p N ∧ lowerDigit p N ≤ -9) ∧
        6 ≤ mainTerm p N a N ∧ mainTerm p N a N ≤ 28 := by
  have low : 9 * 3 ^ N ≤ p := by
    simpa [hn, pow_add, mul_comm] using Nat.pow_log_le_self 3 (by omega : p ≠ 0)
  have high : p < 27 * 3 ^ N := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
    rw [hn, show (N + 2).succ = N + 3 by omega, pow_add, mul_comm] at h
    exact h
  have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 3 ^ N)).mpr low
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ N)).mpr high
  have dec := quotient_antitone (p := p) (show N + 1 ≤ N + a by omega)
  have next := digit p N
  have b := small p N a N
  have nn : 0 ≤ quotient p (N + a) := by unfold quotient; positivity
  unfold mainTerm lowerDigit
  unfold quotient at *
  omega

/-- The number of seed elements is at most the sum of the four contributions. -/
theorem count (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a) :
    (base p N a).card ≤ N + a + N / step a + 58 := by
  have h := ends hn hp ha
  have interval : (Icc (lowerDigit p N) (mainTerm p N a N)).card ≤ 55 := by
    rw [Int.card_Icc]
    omega
  unfold base
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (card_union_le _ _) card_image_le) interval)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_image_le
    card_image_le) le_rfl) le_rfl)
  simp only [card_range]
  omega

/-- The interval of the two-gap seed contains two distinct residues. -/
theorem two (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a) :
    2 ≤ (base p N a).card := by
  have : Fact (1 < p) := ⟨hp⟩
  have hb := ends hn hp ha
  exact one_lt_card.mpr ⟨((0 : ℤ) : ZMod p), interval_mem (by omega) (by omega),
    ((1 : ℤ) : ZMod p), interval_mem (by omega) (by omega), by simp⟩

private def Good (C : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C, x + x + x = u + v + w ∧ ¬ (u = x ∧ v = x ∧ w = x)

private lemma interior (hp : 1 < p) (z : ℤ) (hl : lowerDigit p N < z) (hr : z < mainTerm p N a N) :
    Good (base p N a) (z : ZMod p) := by
  have : Fact (1 < p) := ⟨hp⟩
  refine ⟨(z + 1 : ℤ), interval_mem (by omega) (by omega),
    (z - 1 : ℤ), interval_mem (by omega) (by omega), z, interval_mem hl.le hr.le, ?_, ?_⟩
  · push_cast
    abel
  · rintro ⟨h, -, -⟩
    push_cast at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

private lemma correct (hp : 1 < p) (hl : lowerDigit p N ≤ -9) (hr : 6 ≤ mainTerm p N a N)
    (x u v : ℤ) (hu : (u : ZMod p) ∈ base p N a) (hv : (v : ZMod p) ∈ base p N a)
    (lo : -4 ≤ 3 * x - (u + v)) (hi : 3 * x - (u + v) ≤ 4) :
    Good (base p N a) (x : ZMod p) := by
  let z := 3 * x - (u + v)
  by_cases he : (z : ZMod p) = x
  · rw [← he]
    exact interior hp z (by dsimp [z]; omega) (by dsimp [z]; omega)
  · refine ⟨u, hu, v, hv, z, interval_mem (by dsimp [z]; omega)
      (by dsimp [z]; omega), ?_, fun h => he h.2.2⟩
    have hz : x + x + x = u + v + z := by unfold z; omega
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hz

private lemma split_correct (hp : 1 < p) (hl : lowerDigit p N ≤ -9) (hr : 6 ≤ mainTerm p N a N)
    (x u : ℤ) (hu : (u : ZMod p) ∈ base p N a)
    (lo : -8 ≤ 3 * x - u) (hi : 3 * x - u ≤ 8) :
    Good (base p N a) (x : ZMod p) := by
  exact correct hp hl hr x u ((3 * x - u) / 2) hu (interval_mem
      (by omega) (by omega)) (by omega) (by omega)

lemma lowerDigit_ne {i j : ℕ} (lt : i < j) (pos : 0 < quotient p j) :
    (lowerDigit p i : ZMod p) ≠ (lowerDigit p j : ZMod p) := by
  have u : quotient p i ≤ p := by simpa [quotient]
      using (quotient_antitone (p := p) (Nat.zero_le i))
  have d := digit p i
  have e := quotient_antitone (p := p) (show i + 1 ≤ j by omega)
  intro eq
  have z : ((quotient p i - quotient p j : ℤ) : ZMod p) = 0 := by
    unfold lowerDigit at eq
    push_cast at eq ⊢
    exact sub_eq_zero.mpr (neg_inj.mp eq)
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  exact (not_le.mpr (show quotient p i - quotient p j < p by omega)) (Int.le_of_dvd (by omega) dv)

/-- Each seed element has a nonconstant replacement for its triple. -/
theorem balance (hn : Nat.log 3 p = N + 2) (hp : 1 < p) (ha : 1 ≤ a) :
    IsTernaryBalanced (base p N a) := by
  obtain ⟨⟨_, hl⟩, hr, _⟩ := ends hn hp ha
  have y : ∀ i ≤ a, Good (base p N a) (lowerDigit p i : ZMod p) := by
    rintro (_ | i) hi
    · have e : (lowerDigit p 0 : ZMod p) = (0 : ℤ) := by simp [lowerDigit, quotient]
      rw [e]
      exact interior hp 0 (by omega) (by omega)
    · have := digit p i
      apply split_correct hp hl hr _ (lowerDigit p i) (lowerDigit_mem
          (by omega)) <;> unfold lowerDigit <;> omega
  have x : ∀ i ≤ N, Good (base p N a) (mainTerm p N a i : ZMod p) := by
    rintro (_ | i) hi
    · have e : (mainTerm p N a 0 : ZMod p) = ((lowerDigit p a + bump p N a 0 : ℤ) : ZMod p) := by
        simp [mainTerm, lowerDigit, quotient]
      rw [e]
      have := small p N a 0
      have d := digit p (a - 1)
      rw [Nat.sub_add_cancel ha] at d
      apply split_correct hp hl hr _ (lowerDigit p (a - 1)) (lowerDigit_mem
          (by omega)) <;> unfold lowerDigit <;> omega
    · have b := small p N a i
      have c := small p N a (i + 1)
      have d := digit p i
      have f := digit p (i + a)
      apply split_correct hp hl hr _ (mainTerm p N a i) (mainTerm_mem (by omega)) <;>
        unfold mainTerm <;> rw [show i + 1 + a = i + a + 1 by omega] <;> omega
  have jmp : ∀ i ≤ N / step a,
      Good (base p N a) (lowerDigit p (N % step a + i * step a) : ZMod p) := by
    rintro (_ | i) hi
    · rw [Nat.zero_mul, Nat.add_zero]
      let r := N % step a
      by_cases h : r ≤ a
      · exact y r h
      have sr : r < 2 * a + 1 := Nat.mod_lt _ (by unfold step; omega)
      have rn : r ≤ N := Nat.mod_le _ _
      let j := r - (a + 1)
      have e : N % step a = j + a + 1 := by change r = _; unfold j; omega
      rw [e]
      have b := small p N a j
      have d := digit p (j + a)
      apply correct hp hl hr _ (lowerDigit p j) (mainTerm p N a j)
          (lowerDigit_mem (by unfold j; omega))
        (mainTerm_mem (by unfold j; omega)) <;> unfold lowerDigit mainTerm <;> omega
    · let j := N % step a + i * step a
      have le : j + step a ≤ N := by
        rw [show j + step a = N % step a + i.succ * step a by rw [Nat.succ_mul, ← Nat.add_assoc]]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans_eq (Nat.mod_add_div' _ _)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have ja : j + a ≤ N := by unfold step at le; omega
      have eq := telescope p N ha (j := j) (by simp [j])
      have ne := lowerDigit_ne (p := p) (show j < j + step a by unfold step; omega)
        (show 0 < quotient p (j + step a) by
          have := quotient_antitone (p := p) le
          unfold lowerDigit at hl
          omega)
      refine ⟨lowerDigit p j, jump_mem (i := i) (by omega),
          mainTerm p N a j, mainTerm_mem (by omega),
        mainTerm p N a (j + a), mainTerm_mem ja, ?_, fun e => ne e.1⟩
      have e : lowerDigit p (j + step a) + lowerDigit p (j + step a) + lowerDigit p (j + step a) =
          lowerDigit p j + mainTerm p N a j + mainTerm p N a (j + a) := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) e
  intro z hz
  change Good (base p N a) z
  simp only [base, mem_union, mem_image, mem_range, mem_Icc] at hz
  rcases hz with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨v, ⟨lo, up⟩, rfl⟩
  · exact x i (by omega)
  · exact y i (by omega)
  · exact jmp i (by omega)
  · rcases lo.eq_or_lt with h | h
    · rw [← h]
      simpa only [Nat.mod_add_div'] using jmp (N / step a) le_rfl
    rcases up.eq_or_lt with k | k
    · rw [k]
      exact x N le_rfl
    exact interior hp v h k

end Green27.Second
