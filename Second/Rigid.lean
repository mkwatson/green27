/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Counting
public import Stability.Ternary

@[expose] public section

/-!
# A rigid subset of the two-gap seed

`rigid_spine` rules out every nonconstant triple. Theorem `approximate` gives
replacements on the same set with only two generators for the errors.
-/

namespace Green27.Second

open HFold (lowerDigit)
open Finset Referee Half Tableaux Real
open scoped Pointwise Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {p N a i j : ℕ}

/-- Main terms with indices from 2 through the final index. -/
def spine (p N a : ℕ) : Finset (ZMod p) :=
  (Icc 2 N).image fun i => (mainTerm p N a i : ZMod p)

/-- Every representation of three times a point by three elements is constant. -/
def Rigid {G : Type*} [AddCommGroup G] (C : Finset G) :=
  ∀ x ∈ C, ∀ u ∈ C, ∀ v ∈ C, ∀ w ∈ C,
    x + x + x = u + v + w → u = x ∧ v = x ∧ w = x

lemma inside (p N a : ℕ) : spine p N a ⊆ base p N a := by
  intro x h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact mainTerm_mem (mem_Icc.mp hi).2

lemma mainTerm_bounds (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a)
    (hi : i ∈ Icc 2 N) : 6 ≤ mainTerm p N a i ∧ 3 * mainTerm p N a i < p := by
  have h := mem_Icc.mp hi
  have l := (ends hn (by omega) ha).1.2
  unfold lowerDigit at l
  have := quotient_antitone (p := p) h.2
  have := quotient_le p h.1
  have := bounds p N ha i
  omega

lemma spaced (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a)
    (h : i < j) (hj : j ≤ N) : mainTerm p N a j < mainTerm p N a i := by
  have l := (ends hn (by omega) ha).1.2
  unfold lowerDigit at l
  have := quotient_antitone (p := p) hj
  have := decay (p := p) h
  have := bounds p N ha i
  have := bounds p N ha j
  omega

lemma mainTerm_diff (p N a i : ℕ) :
    -8 ≤ 3 * mainTerm p N a (i + 1) - mainTerm p N a i ∧
        3 * mainTerm p N a (i + 1) - mainTerm p N a i ≤ 8 := by
  have := small p N a i
  have := small p N a (i + 1)
  have := digit p i
  have := digit p (i + a)
  unfold mainTerm
  rw [show i + 1 + a = i + a + 1 by omega]
  omega

lemma mainTerm_ne (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a)
    (hi : i ∈ Icc 2 N) (hj : j ∈ Icc 2 N) (lt : i < j) :
    (mainTerm p N a i : ZMod p) ≠ mainTerm p N a j := by
  have b := mainTerm_bounds hn hp ha hi
  have c := mainTerm_bounds hn hp ha hj
  have u := spaced hn hp ha lt (mem_Icc.mp hj).2
  exact fun e => u.ne' (unmod (abs_lt.mpr (by omega)) e)

lemma spine_size (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a) :
    (spine p N a).card = N - 1 := by
  unfold spine
  rw [card_image_of_injOn, Nat.card_Icc]
  · omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with l | l | l
  · exact (mainTerm_ne hn hp ha hi hj l eq).elim
  · exact l
  exact (mainTerm_ne hn hp ha hj hi l eq.symm).elim

/-- Every point of the spine is rigid under exact ternary replacement. -/
theorem rigid_spine (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a) :
    Rigid (spine p N a) := by
  intro x hx u hu v hv w hw eq
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
  have bi := mainTerm_bounds hn hp ha hi
  have bj := mainTerm_bounds hn hp ha hj
  have bk := mainTerm_bounds hn hp ha hk
  have bl := mainTerm_bounds hn hp ha hl
  have e : mainTerm p N a i + mainTerm p N a i + mainTerm p N a i =
      mainTerm p N a j + mainTerm p N a k + mainTerm p N a l := by
    apply unmod (p := p) (abs_lt.mpr (by omega))
    push_cast
    exact eq
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  have d := mainTerm_diff p N a (i - 1)
  rw [Nat.sub_add_cancel (by omega)] at d
  have each (t : ℕ) (h : mainTerm p N a t + 12 ≤ 3 * mainTerm p N a i) :
      mainTerm p N a t ≤ mainTerm p N a i := by
    by_cases eq : t = i
    · rw [eq]
    by_cases lt : i < t
    · have hq := decay (p := p) lt
      have := bounds p N ha t
      have := bounds p N ha i
      omega
    by_cases adj : t = i - 1
    · rw [adj] at h; omega
    have := spaced hn hp ha (show t < i - 1 by omega) (by omega)
    omega
  have := each j (by omega)
  have := each k (by omega)
  have := each l (by omega)
  rw [show mainTerm p N a j = mainTerm p N a i by omega,
      show mainTerm p N a k = mainTerm p N a i by omega,
    show mainTerm p N a l = mainTerm p N a i by omega]
  exact ⟨rfl, rfl, rfl⟩

/-- Two generators for the discrepancies in the approximate substitutions. -/
def errors (p N a : ℕ) : Finset (ZMod p) :=
  {1, ((3 * mainTerm p N a 2 - 3 * mainTerm p N a N : ℤ) : ZMod p)}

lemma small_cost {B : Finset (ZMod p)} (one : 1 ∈ B) (z : ℤ)
    (h : -70 ≤ z) (g : z ≤ 70) : Cost B 70 (z : ZMod p) := by
  have f (n : ℕ) : Cost B n (n : ZMod p) := by
    induction n with
    | zero => simpa using (Cost.zero B 0)
    | succ n ih => simpa using ih.plus (unit one)
  have step := (f z.toNat).minus (f (-z).toNat)
  have eq : ((z.toNat : ℕ) : ZMod p) - (((-z).toNat : ℕ) : ZMod p) = z := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p)
      (show (z.toNat : ℤ) - ((-z).toNat : ℤ) = z by omega)
  rw [eq] at step
  exact step.up Subset.rfl (by omega)

/-- Every spine point has a replacement with error of signed length at most 70. -/
theorem approximate (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p) (ha : 1 ≤ a) (hN : 3 ≤ N) :
    ∀ x ∈ spine p N a, Referee.Ternary (spine p N a) (errors p N a) 10 x := by
  have last : N ∈ Icc 2 N := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have last' : (mainTerm p N a N : ZMod p) ∈ spine p N a := mem_image.mpr ⟨_, last, rfl⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have h := mem_Icc.mp hi
  by_cases eq : i = 2
  · subst i
    refine ⟨_, last', _, last', _, last', (mainTerm_ne hn hp ha hi last (by omega)).symm, ?_⟩
    have u := unit (show ((3 * mainTerm p N a 2 - 3 *
        mainTerm p N a N : ℤ) : ZMod p) ∈ errors p N a by
      simp [errors])
    push_cast at u
    convert u.up Subset.rfl (show 1 ≤ 7 * 10 by decide) using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  have prev : i - 1 ∈ Icc 2 N := mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨mainTerm p N a (i - 1), mem_image.mpr ⟨_, prev, rfl⟩, _, last', _, last',
    mainTerm_ne hn hp ha prev hi (by omega), ?_⟩
  have d := mainTerm_diff p N a (i - 1)
  rw [Nat.sub_add_cancel (by omega)] at d
  have endpt := (ends hn (by omega) ha).2
  have c := small_cost (show (1 : ZMod p) ∈ errors p N a by simp [errors])
    (3 * mainTerm p N a i - (mainTerm p N a (i - 1) + mainTerm p N a N + mainTerm p N a N))
        (by omega) (by omega)
  rw [nsmul_eq_mul]
  push_cast at c ⊢
  exact c

end
end Green27.Second
