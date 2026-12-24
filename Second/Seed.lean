/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import HFold.Bound

@[expose] public section

/-!
# From ternary balance to unordered representations

`IsTernaryBalanced.add_self` applies the pairing lemma to a seed in prime characteristic
greater than three. The conclusion concerns representations. Admissibility also requires
a nonempty seed.
-/

namespace Green27.Second

open Finset
open scoped Pointwise

/-- Each point admits a representation of its triple other than three copies of itself. -/
def IsTernaryBalanced {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
    x + x + x = u + v + w ∧ ¬ (u = x ∧ v = x ∧ w = x)

variable {p : ℕ} [Fact p.Prime]

private lemma outside_pair (hp : 3 < p) {x u v w : ZMod p} (z : ZMod p)
    (eq : x + x + x = u + v + w) (ne : ¬ (u = x ∧ v = x ∧ w = x)) :
    (u ≠ x ∧ u ≠ z) ∨ (v ≠ x ∧ v ≠ z) ∨ (w ≠ x ∧ w ≠ z) := by
  have inj (n : ℕ) (hn : 0 < n) (lt : n < p) (h : (n : ZMod p) * x = n * z) : x = z :=
    mul_left_cancel₀ (fun e => Nat.not_dvd_of_pos_of_lt hn lt
      ((ZMod.natCast_eq_zero_iff n p).mp e)) h
  by_contra bad
  have cases' (y : ZMod p) (h : ¬ (y ≠ x ∧ y ≠ z)) : y = x ∨ y = z := by tauto
  have hu := cases' u (by tauto)
  have hv := cases' v (by tauto)
  have hw := cases' w (by tauto)
  have xz : x ≠ z := by
    intro e
    rw [← e] at hu hv hw
    exact ne ⟨hu.elim id id, hv.elim id id, hw.elim id id⟩
  apply xz
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;>
    rw [hu, hv, hw] at eq
  · exact (ne ⟨hu, hv, hw⟩).elim
  all_goals first
    | linear_combination eq
    | apply inj 2 (by decide) (by omega); simp only [Nat.cast_ofNat]; linear_combination eq
    | apply inj 3 (by decide) hp; simp only [Nat.cast_ofNat]; linear_combination eq

/-- A balanced seed has a sumset with no uniquely represented sums. -/
theorem IsTernaryBalanced.add_self {S : Finset (ZMod p)} (h : IsTernaryBalanced S)
    (hp : 3 < p) : NoUniqueSums (S + S) := by
  apply HFold.pairing_transfer_rel (S := S) Subset.rfl
  intro x hx y hy
  obtain ⟨u, hu, v, hv, w, hw, eq, ne⟩ := h x hx
  rcases outside_pair hp (x + x - y) eq ne with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨u, v, w, eq, a, fun e => b (eq_sub_iff_add_eq.mpr e),
      add_mem_add hu hy, add_mem_add hv hw⟩
  · exact ⟨v, u, w, by rw [eq, add_comm u v], a, fun e => b (eq_sub_iff_add_eq.mpr e),
      add_mem_add hv hy, add_mem_add hu hw⟩
  · exact ⟨w, u, v, by rw [eq]; abel, a, fun e => b (eq_sub_iff_add_eq.mpr e),
      add_mem_add hw hy, add_mem_add hu hv⟩

/-- The ternary digit discarded in passing from index `i` to `i + 1`. -/
lemma digit (p i : ℕ) :
    0 ≤ HFold.quotient p i - 3 * HFold.quotient p (i + 1) ∧
      HFold.quotient p i - 3 * HFold.quotient p (i + 1) ≤ 2 := by
  simp only [HFold.quotient, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

end Green27.Second
