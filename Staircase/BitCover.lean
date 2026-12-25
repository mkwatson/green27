/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.PolyCover

@[expose] public section

open Finset
open scoped Pointwise Classical
namespace Green27.Catch
open Half Tableaux
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
variable {n t p : ℕ} {A : Finset G}
private lemma dyadic (d : ℕ) (h : 12 ≤ d) : (d+1)*200 < 2^d := by
  induction d, h using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have step : d+1+1 ≤ (d+1)+(d+1) := Nat.add_le_add_left (Nat.succ_pos d) _
    apply lt_of_le_of_lt (Nat.mul_le_mul_right 200 step)
    rw [add_mul, pow_succ, mul_two]
    exact Nat.add_lt_add ih ih

def bits (n : ℕ) := Nat.log 2 n + 1

private lemma power_bound {m : ℕ} (h : 4096 ≤ m) : (m+1)^200 ≤ 2^m := by
  have hm : 2^12 ≤ m+1 := h.trans (Nat.le_succ m)
  have hd : 12 ≤ Nat.log 2 (m+1) := Nat.le_log_of_pow_le (by decide : 1 < 2) hm
  have d := (dyadic _ hd).trans_le (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m))
  have b := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le 200
  rw [← pow_mul] at b
  exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ d))

lemma bit_scale (hl : 4096 ≤ Nat.log 2 n) (np : n ≠ 0) :
    1000 ≤ bits n ∧ bits n ^ 200 ≤ n ∧ n < 2^(bits n) :=
  ⟨(show 1000 ≤ 4096 by decide).trans (hl.trans (Nat.le_succ _)),
    (power_bound hl).trans (Nat.pow_log_le_self 2 np),
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

set_option exponentiation.threshold 4096 in
/-- Uniform cover at the bit length of the input cardinality. -/
theorem bit_cover (pr : (Nat.card G).minFac = p) (nus : NoUniqueSums A) (size : 2^4096 ≤ A.card)
    (small : ∀ Q : Finset G, (Q.card*(bits A.card)^5)^2 ≤ 600008^2*A.card →
      (((1+A.card)*2^(6*(bits A.card)^4)) • signed Q).card < p) :
    let t := bits A.card
    ∃ B P : Finset G, ∃ j : ℕ,
      B.card^2 ≤ 16*A.card*t^200 ∧ (P.card*t^5)^2 ≤ 600008^2*A.card ∧
      (j*t)^2 ≤ 9000000^2*A.card ∧
      ((2^(6*t^4) : ℕ) • signed P).card ≤ 2^j ∧
      Covers A (B+B) P (2^(6*t^4)) := by
  obtain ⟨ht, lo, lg⟩ := bit_scale (n := A.card) (Nat.le_log_of_pow_le
      (by decide : 1 < 2) size)
      (Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) _) size))
  exact poly_cover pr nus ht lo lg small

end
end Green27.Catch
