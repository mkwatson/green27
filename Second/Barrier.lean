/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Rigid

@[expose] public section

/-!
# Limits of approximate ternary balance

`obstruction` bounds the distance from an admissible square to a rigid core square.
Theorem `rigid_model` verifies the tolerances of the inverse theorem on this example.
-/

namespace Green27.Second

open Finset Referee Half Tableaux Real
open scoped Pointwise Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p N a : ℕ} {δ : ℝ}

/-- The signed sumsets of the two error generators grow at most polynomially. -/
theorem error_volume (p N a t : ℕ) :
    (t • signed (errors p N a)).card ≤ (5 + t) ^ 5 := by
  have card : (errors p N a).card ≤ 2 := card_le_two
  have h := Mixed.ways_bound _ card t
  unfold Mixed.ways at h
  rw [← Nat.choose_symm_add] at h
  exact h.trans (Nat.choose_le_pow _ _)

lemma error_log (hn : Nat.log 3 p = N + 2) (hp : 81 ≤ p)
    (slack : 64 * √(T p) ≤ δ * T p) (a : ℕ) :
    log ((((N + 3) * 10) • signed (errors p N a)).card : ℝ) ≤ 2 * δ * log p := by
  let t := (N + 3) * 10
  have b := error_volume p N a t
  have u : 0 < (t • signed (errors p N a)).card := card_pos.mpr
    ⟨0, Cost.zero _ _⟩
  have h := log_le_log (Nat.cast_pos.mpr u) (Nat.cast_le (α := ℝ) |>.mpr b)
  rw [Nat.cast_pow, log_pow] at h
  have sc := (scales hn (by omega)).1
  have tp : 0 < T p := by linarith
  have x : 0 < ((5 + t : ℕ) : ℝ) := by positivity
  have lt : ((5 + t : ℕ) : ℝ) ≤ 25 * T p := by unfold t; push_cast; linarith
  have rt : √((5 + t : ℕ) : ℝ) ≤ 5 * √(T p) := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [sq_sqrt tp.le, lt]
  have v := log_le_sub_one_of_pos (sqrt_pos.mpr x)
  rw [log_sqrt x.le] at v
  have log3 : 1 / 2 ≤ log 3 := by
    have g := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)
    rw [log_inv] at g
    linarith
  have de : 0 ≤ δ * T p := (by positivity : 0 ≤ 64 * √(T p)).trans slack
  have re : δ * T p * log 3 = δ * log p := by
    rw [mul_assoc, T, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  change log ((t • signed (errors p N a)).card : ℝ) ≤ _
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h, v, rt, slack, re, mul_le_mul_of_nonneg_left log3 de, sqrt_nonneg (T p)]

/-- An admissible square has a rigid core meeting the approximate ternary conditions.
The number of sums outside the core square has order `T^(3/2)`. -/
theorem obstruction (hp : p.Prime) (large : 243 ≤ p) (ht : 256 ≤ T p)
    (slack : 64 * √(T p) ≤ δ * T p) :
    ∃ A C B : Finset (ZMod p), ∃ k : ℕ,
      2 ≤ A.card ∧ NoUniqueSums A ∧ (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 ∧
      C ⊆ A ∧ C + C ⊆ A ∧ T p - 4 ≤ C.card ∧ (C.card : ℝ) ≤ T p ∧
      (distance A (Lift.square C 0) : ℝ) ≤ 12 * T p * √(T p) ∧
      (√2 * T p * √(T p) - 41 * T p ≤ (distance A (Lift.square C 0) : ℝ)) ∧
      (∃ D : Finset (ZMod p), A = D + D ∧ IsTernaryBalanced D) ∧
      Rigid C ∧ B.card ≤ 2 ∧ (∀ x ∈ C, Referee.Ternary C B 10 x) ∧
      T p ≤ 2 * (k : ℝ) ∧ log (((k * 10) • signed B).card : ℝ) ≤ 2 * δ * log p := by
  have : Fact p.Prime := ⟨hp⟩
  have lg : 5 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 5 ≤ p by omega)
  let N := Nat.log 3 p - 2
  have hn : Nat.log 3 p = N + 2 := by unfold N; omega
  have hN : 3 ≤ N := by omega
  obtain ⟨a, ha, up⟩ := choose_stride hn hp.one_lt (by omega)
  let D := base p N a
  let C := spine p N a
  let A := D + D
  have sub : C ⊆ D := inside _ _ _
  have zd : (0 : ZMod p) ∈ D := by
    have e := ends hn hp.one_lt ha
    simpa using (interval_mem (p := p) (a := a) (N := N) (z := 0) (by omega) (by omega))
  have ca : C ⊆ A := fun x hx => by simpa using add_mem_add (sub hx) zd
  have incl : C + C ⊆ A := add_subset_add sub sub
  have sz : 2 ≤ A.card := (two hn hp.one_lt ha).trans card_le_card_add_self
  have good : NoUniqueSums A := (balance hn hp.one_lt ha).add_self (by omega)
  have sc := scales hn hp.one_lt
  have cs : (C.card : ℝ) = (N : ℝ) - 1 := by
    rw [show C.card = N - 1 from spine_size hn (by omega) ha, Nat.cast_sub (by omega), Nat.cast_one]
  have ct : T p - 4 ≤ (C.card : ℝ) := by linarith
  have tp : 0 < T p := by linarith
  have rt : 16 ≤ √(T p) := le_sqrt_of_sq_le (by linarith)
  have rt2 := sq_sqrt tp.le
  have small : 16 * √(T p) ≤ T p := by nlinarith only [rt, rt2]
  have d : (D.card : ℝ) ≤ T p + 6 * √(T p) := by
    have r : √(2 * T p) ≤ 2 * √(T p) := sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [rt2, tp]⟩
    exact up.trans (by linarith only [rt, r])
  have cap : (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 := by
    have g : 2 * (A.card : ℝ) ≤ (D.card : ℝ) * (D.card + 1) := by
      unfold A; exact_mod_cast Lift.triangular D
    have h := mul_le_mul d (add_le_add_left d 1) (add_nonneg
        (Nat.cast_nonneg _) zero_le_one) (Nat.cast_nonneg _ |>.trans d)
    linarith only [g, h, rt2, small, ht, mul_le_mul_of_nonneg_right slack tp.le,
      mul_le_mul_of_nonneg_right rt tp.le]
  refine ⟨A, C, errors p N a, N + 3, sz, good, cap, ca, incl, ct, by linarith, ?_,
    ?_, ⟨D, rfl, balance hn hp.one_lt ha⟩, rigid_spine hn (by omega) ha,
        card_le_two, approximate hn (by omega) ha hN,
    by push_cast; linarith, error_log hn (by omega) slack a⟩
  all_goals
    have e (U : Finset (ZMod p)) : Lift.square U 0 = U + U := by simp [Lift.square]
    rw [distance, e C, sdiff_eq_empty_iff_subset.mpr incl, card_empty, add_zero]
  swap
  · have lo : √2 * T p * √(T p) - 40 * T p ≤ (A.card : ℝ) - T p ^ 2 / 2 :=
      family_lower hn (by omega) ha
    have cc : 2 * ((C + C).card : ℝ) ≤ (C.card : ℝ) * (C.card + 1) := by
      exact_mod_cast Lift.triangular C
    have c1 : (C.card : ℝ) ≤ T p := by linarith
    have c2 := mul_le_mul c1 (add_le_add_left c1 1)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one) tp.le
    rw [card_sdiff_of_subset incl, Nat.cast_sub (card_le_card incl)]
    linarith only [cc, lo, c2, tp]
  have g := removed_pairs (t := 0) sub
  rw [e D, e C] at g
  have cost := Nat.cast_le (α := ℝ) |>.mpr g
  rw [Nat.cast_mul, Nat.cast_sub (card_le_card sub)] at cost
  have prod := mul_le_mul (show (D.card : ℝ) - C.card ≤ 7 * √(T p) by linarith only [d, ct, rt])
    (show (D.card : ℝ) ≤ (3 / 2) * T p by linarith only [d, small])
    (Nat.cast_nonneg _) (by positivity)
  exact cost.trans (prod.trans (by nlinarith only [mul_nonneg tp.le (sqrt_nonneg (T p))]))

/-- The rigid core itself can serve as both sets in the approximate model. -/
theorem rigid_model (hp : p.Prime) (large : 243 ≤ p) (ht : 256 ≤ T p)
    (slack : 64 * √(T p) ≤ δ * T p) :
    ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ NoUniqueSums A ∧
      (A.card : ℝ) ≤ (1 / 2 + δ) * T p ^ 2 ∧ TernaryModel A δ ∧
      ∃ C B : Finset (ZMod p), ∃ k : ℕ, C ⊆ A ∧ Rigid C ∧
        (1 - 520 * δ) * T p ≤ C.card ∧ (C.card : ℝ) ≤ (1 + 3 * δ) * T p ∧
        (distance A (Lift.square C 0) : ℝ) ≤ 2080 * δ * T p ^ 2 ∧
        (∀ x ∈ C, Referee.Ternary C B 10 x) ∧ midpoints C = ∅ ∧
        T p ≤ 2 * (k : ℝ) ∧ log (((k * 10) • signed B).card : ℝ) ≤ 2 * δ * log p := by
  obtain ⟨A, C, B, k, sz, ok, cap, sub, _, lc, uc, d, _, _, rig, _, rule, kl, lg⟩ :=
    obstruction hp large ht slack
  have z : midpoints C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨m, u, mu, v, mv, ne, e⟩ := mem_filter.mp h
    exact ne (rig x m u mu v mv x m (congrArg (· + x) e)).1
  have rt : 16 ≤ √(T p) := le_sqrt_of_sq_le (by linarith)
  have l : (1 - 520 * δ) * T p ≤ C.card := by linarith only [rt, slack, lc]
  have u : (C.card : ℝ) ≤ (1 + 3 * δ) * T p := by linarith only [rt, slack, uc]
  have tp : 0 ≤ T p := by linarith
  have g := mul_le_mul_of_nonneg_right slack tp
  have f := mul_nonneg tp (sqrt_nonneg (T p))
  have d' : (distance A (Lift.square C 0) : ℝ) ≤ 2080 * δ * T p ^ 2 := by linarith only [g, d, f]
  refine ⟨A, sz, ok, cap, ⟨C, C, B, 0, 10, k, Subset.rfl, sub, l, u, ?_, d', rule, ?_, kl, lg⟩,
    C, B, k, sub, rig, l, u, d', rule, z, kl, lg⟩
  · linarith only [g, d, f]
  rw [z, card_empty, Nat.cast_zero]
  linarith only [slack, rt]

end
end Green27.Second
