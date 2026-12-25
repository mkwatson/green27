/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import HFold.Separate
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Clearing all divisors at a packing step

`clear_cost` replaces divided marks by a single rescaled alphabet.
The common denominator multiplies the word length.
-/

namespace Green27.Referee

open Finset Half Tableaux
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000

variable {p h r : ℕ} {B : Finset (ZMod p)} {x : ZMod p}

/-- Common denominator for the integers from one through `6 ^ h`. -/
def common (h : ℕ) := (6 ^ h).factorial

/-- Image of the marks under division by the common denominator. -/
def scaled (B : Finset (ZMod p)) (h : ℕ) :=
  B.image (fun b => (common h : ZMod p)⁻¹ * b)

lemma one_mark (pr : p.Prime) (den : 6 ^ h < p) (m : x ∈ divisions B h) :
    Cost (scaled B h) (common h) x := by
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨j, hj, hx⟩ := mem_biUnion.mp m
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
  have le : j ≤ 6 ^ h := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases eq : j = 0
  · have bad : ¬ (Nat.card (ZMod p)).Coprime 0 := by
      rw [Nat.card_zmod, Nat.coprime_zero_right]
      exact pr.ne_one
    rw [eq, undo, dite_eq_right bad, AddMonoidHom.zero_apply]
    exact Cost.zero _ _
  have pos : 0 < j := Nat.pos_of_ne_zero eq
  have fact (s : ℕ) (lt : s < p) : (s.factorial : ZMod p) ≠ 0 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (fun e => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) lt
        ((ZMod.natCast_eq_zero_iff _ _).mp e)) (ih (by omega))
  have d : (common h : ZMod p) ≠ 0 := fact _ den
  have jn : (j : ZMod p) ≠ 0 := fun e =>
    Nat.not_dvd_of_pos_of_lt pos (le.trans_lt den) ((ZMod.natCast_eq_zero_iff _ _).mp e)
  obtain ⟨k, hk⟩ := (show j ∣ common h from Nat.dvd_factorial pos le)
  have kl : k ≤ common h := hk.symm ▸ Nat.le_mul_of_pos_left k pos
  have cast : (common h : ZMod p) = (j : ZMod p) * k := by rw [hk, Nat.cast_mul]
  have id : (j : ZMod p)⁻¹ * b = k • ((common h : ZMod p)⁻¹ * b) := by
    rw [nsmul_eq_mul, ← mul_assoc]
    congr 1
    apply mul_right_cancel₀ d
    rw [mul_assoc, inv_mul_cancel₀ d, mul_one]
    rw [cast, inv_mul_cancel_left₀ jn]
  have u : ((common h : ZMod p)⁻¹ * b) ∈ scaled B h := mem_image_of_mem _ hb
  have cop := Nat.coprime_of_lt_minFac eq ((le.trans_lt den).trans_eq (zmod_minFac pr).symm)
  have div := undo_apply j cop ((j : ZMod p)⁻¹ * b)
  rw [nsmul_eq_mul, mul_inv_cancel_left₀ jn] at div
  rw [div, id]
  exact Cost.up (P := scaled B h) (r := k)
    (nsmul_mem_nsmul (Color.mem_signed u)) Subset.rfl kl

/-- Every word of divided marks can be expressed over the rescaled alphabet. -/
theorem clear_cost (pr : p.Prime) (den : 6 ^ h < p) (m : Cost (divisions B h) r x) :
    Cost (scaled B h) (r * common h) x := by
  have sub : signed (divisions B h) ⊆ common h • signed (scaled B h) := by
    intro u hu
    rcases mem_insert.mp hu with rfl | g
    · exact Cost.zero _ _
    rcases mem_union.mp g with pos | neg
    · exact one_mark pr den pos
    obtain ⟨b, hb, rfl⟩ := mem_neg.mp neg
    simpa only [Cost, zero_add, zero_sub] using
      ((Cost.zero (scaled B h) 0).minus (one_mark pr den hb))
  rw [Cost, mul_comm r, mul_nsmul]
  exact nsmul_subset_nsmul sub (Color.signed_zero _ |> zero_mem_nsmul) le_rfl m
end
end Green27.Referee
