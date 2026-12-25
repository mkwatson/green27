/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Basic
public import HFold.Unrestricted

@[expose] public section
namespace Green27.Groups
open Filter Real Finset
noncomputable section

theorem subgroup_upper (G : Type*) [AddCommGroup G] [Finite G] {p : ℕ}
    (prime : p.Prime) (large : 3 ≤ p) (dvd : p ∣ Nat.card G) :
    Green27.minimum G ≤ natMin p := by
  obtain ⟨f, hf⟩ := prime_embedding G prime dvd
  obtain ⟨A, eq, sz, nus⟩ := prime_minimum p prime large
  obtain ⟨B, cb, ok⟩ := transfer f hf nus
  exact (min_le (by omega) ok).trans_eq (cb.trans eq)

/-- Uniform in the rank, exponent, size and shape of the other primary factors. -/
theorem lower_all (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (G : Type*) [AddCommGroup G] [Finite G], N ≤ q G →
      ∀ A : Finset G, 2 ≤ A.card → NoUniqueSums A →
      (1/2-ε)*(log (q G)/log 3)^2 ≤ (A.card:ℝ) := by
  classical
  obtain ⟨N, fit⟩ := eventually_atTop.mp (Referee.Dyadic.parameters_exist ε he)
  refine ⟨N, ?_⟩
  intro G _ _ h A sz ok
  by_cases hi : (A.card:ℝ) ≤ (log (q G)/log 3)^2
  · have lo := Color.group_lower_explicit A (card_pos.mp (by omega)) ok
    obtain ⟨_, H⟩ := fit (q G) h A.card lo hi
    exact Referee.finite_lower rfl sz ((Fidelity.same_pairs _).mpr ok) he H
  exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [he])) (not_le.mp hi).le

theorem abelian : AbelianLaw := by
  intro ε he
  obtain ⟨L, lo⟩ := lower_all ε he
  have bound := Referee.minimum_upper ε he
  rw [Fidelity.primesAtTop, eventually_inf_principal] at bound
  obtain ⟨U, up⟩ := eventually_atTop.mp bound
  refine ⟨max 3 (max L U), ?_⟩
  intro G _ _ h
  have h3 : 3 ≤ q G := by omega
  have dv : q G ∣ Nat.card G := Nat.minFac_dvd _
  have big := h3.trans (Nat.le_of_dvd Nat.card_pos dv)
  have pr := leastPrime G (by omega)
  obtain ⟨A, eq, sz, ok⟩ := attained G big
  have lower := lo G (by omega) A sz ok
  rw [eq] at lower
  have upper := up (q G) (by omega) pr
  rw [Fidelity.same_minimum pr h3] at upper
  exact ⟨lower, (Nat.cast_le.mpr (subgroup_upper G pr h3 dv)).trans upper⟩

end
end Green27.Groups
