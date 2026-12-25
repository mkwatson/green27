/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.SquareCover

@[expose] public section

/-! With t equal to the bit length, the errors have sublinear entropy on the square-root scale. -/
open Finset
open scoped Pointwise Classical

namespace Green27.Catch
open Half Tableaux
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
variable {n t K p : ℕ} {A : Finset G}

lemma choose_scale (ht : 1000 ≤ t) (low : t^200 ≤ n) :
    ∃ K, 1 ≤ K ∧ n ≤ K^2*t^200 ∧ (K*t^100)^2 ≤ 4*n := by
  have tp : 1 ≤ t := by omega
  have np : 1 ≤ n := (one_le_pow₀ tp).trans low
  have ex : ∃ k, n ≤ k^2*t^200 :=
    ⟨n, (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (one_le_pow₀ tp))⟩
  let k := Nat.find ex
  have a : n ≤ k^2*t^200 := Nat.find_spec ex
  have kp : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega] at a
    simp at a
    omega
  refine ⟨k, kp, a, ?_⟩
  by_cases eq : k=1
  · rw [eq, one_mul, ← pow_mul]
    change t^200 ≤ 4*n
    omega
  have small : (k-1)^2*t^200 < n :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  calc
    _ ≤ (2*(k-1)*t^100)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = 4*((k-1)^2*t^200) := by ring
    _ ≤ 4*n := by omega

lemma rad_orbit (ht : 1000 ≤ t) (lg : n < 2^t) : (1+n)*radius n t ≤ 2^(6*t^4) := by
  have tp : 1 ≤ t := by omega
  have rt : rate n ≤ 2^(2*t) := by
    rw [two_mul, pow_add]
    have le : 200 ≤ 2^t := by
      exact le_trans (by decide : 200 ≤ (2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.mul_le_mul le (by omega)
  have e : t*block t+3 ≤ 3*t^3 := by
    have := Nat.le_self_pow (show 3 ≠ 0 by decide) t
    unfold block
    linarith
  calc
    _ ≤ rate n * radius n t := Nat.mul_le_mul_right _ (by unfold rate; omega)
    _ = rate n ^ (t*block t+3) := (pow_succ' _ (t*block t+2)).symm
    _ ≤ (2^(2*t))^(t*block t+3) := Nat.pow_le_pow_left rt _
    _ ≤ (2^(2*t))^(3*t^3) := Nat.pow_le_pow_right (by positivity) e
    _ = _ := by rw [← pow_mul]; congr 1; ring

lemma price {G : Type*} [AddCommGroup G] [DecidableEq G] (P : Finset G)
    (ht : 1000 ≤ t) (hk : 1 ≤ K) (lg : n < 2^t)
    (sk : (K*t^100)^2 ≤ 4*n) (cp : P.card ≤ 300004*(K*t^95)) :
    ∃ j : ℕ, (j*t)^2 ≤ 9000000^2*n ∧
      ((2^(6*t^4) : ℕ) • signed P).card ≤ 2^j := by
  have tp : 1 ≤ t := by omega
  have ck : 1 ≤ K*t^95 := Nat.mul_pos hk (one_le_pow₀ tp)
  have c : (signed P).card ≤ 600009*(K*t^95) := by
    have := Color.signed_card P
    have := card_erase_add_one (Color.signed_zero P)
    omega
  have a : (signed P).card ≤ 2^(6*t^4) := by
    have h : 600009 ≤ t^5 := by
      have l : 1000^2 ≤ t^2 := Nat.pow_le_pow_left ht _
      exact le_trans (by omega : 600009 ≤ t^2) (Nat.pow_le_pow_right tp (by decide))
    have le : t+2 ≤ 6*t^4 := by have := Nat.le_self_pow (by decide : 4 ≠ 0) t; omega
    calc
      _ ≤ t^5*(K*t^95) := c.trans (Nat.mul_le_mul_right _ h)
      _ = K*t^100 := by ring
      _ ≤ (K*t^100)^2 := Nat.le_self_pow (by decide) _
      _ ≤ 4*n := sk
      _ ≤ 2^(t+2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) le
  have b : (signed P).card + 2^(6*t^4) ≤ 2^(7*t^4) := by
    have c' : 6*t^4+1 ≤ 7*t^4 := by have := one_le_pow₀ tp (n := 4); omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) c')
    rw [pow_succ 2 (6*t^4)]
    omega
  refine ⟨7*t^4*(signed P).card, ?_, ?_⟩
  · have bound : 7*t^4*(signed P).card*t ≤ 4500000*(K*t^100) := by
      calc
        _ ≤ 7*t^4*(600009*(K*t^95))*t := by gcongr
        _ = 4200063*(K*t^100) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    apply (Nat.pow_le_pow_left bound 2).trans
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ sk).trans_eq (by ring)
  have count := card_nsmul_le_choose (signed P) (2^(6*t^4))
  rw [← Nat.choose_symm_add] at count
  rw [pow_mul 2 (7*t^4)]
  exact count.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left b _))

/-- All sufficiently large sizes admit a square cover with common errors.
The hypotheses on t hold, for instance, at the bit length of a large size. -/
theorem poly_cover (pr : (Nat.card G).minFac = p) (nus : NoUniqueSums A)
    (ht : 1000 ≤ t) (low : t^200 ≤ A.card) (lg : A.card < 2^t)
    (small : ∀ Q : Finset G, (Q.card*t^5)^2 ≤ 600008^2*A.card →
      (((1+A.card)*2^(6*t^4)) • signed Q).card < p) :
    ∃ B P : Finset G, ∃ j : ℕ,
      B.card^2 ≤ 16*A.card*t^200 ∧ (P.card*t^5)^2 ≤ 600008^2*A.card ∧
      (j*t)^2 ≤ 9000000^2*A.card ∧
      ((2^(6*t^4) : ℕ) • signed P).card ≤ 2^j ∧
      Covers A (B+B) P (2^(6*t^4)) := by
  obtain ⟨K, hk, up, sk⟩ := choose_scale ht low
  have safe (Q : Finset G) (c : Q.card ≤ 4*(K*t^95)) :
      (radius A.card t • signed Q).card < p := by
    have h : (Q.card*t^5)^2 ≤ 600008^2*A.card := by
      calc
        _ ≤ (4*(K*t^95)*t^5)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ c) _
        _ = 4^2*(K*t^100)^2 := by ring
        _ ≤ 4^2*(4*A.card) := Nat.mul_le_mul_left _ sk
        _ ≤ _ := by omega
    have l : radius A.card t ≤ 2^(6*t^4) :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+A.card)).trans (rad_orbit ht lg)
    exact (card_le_card (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero Q)
      (l.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+A.card))))).trans_lt (small Q h)
  obtain ⟨B, P, cb, cp, cv⟩ := square_cover pr nus ht hk up lg safe
  obtain ⟨j, cj, price'⟩ := price P ht hk lg sk cp
  refine ⟨B, P, j, ?_, ?_, cj, price', ?_⟩
  · calc
      _ ≤ (2*(K*t^200))^2 := Nat.pow_le_pow_left cb _
      _ = 4*(K*t^100)^2*t^200 := by ring
      _ ≤ 4*(4*A.card)*t^200 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (300004*(K*t^95)*t^5)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ cp) _
      _ = 300004^2*(K*t^100)^2 := by ring
      _ ≤ 300004^2*(4*A.card) := Nat.mul_le_mul_left _ sk
      _ = _ := by ring
  intro x hx
  obtain ⟨y, hy, e⟩ := cv x hx
  exact ⟨y, hy, e.up Subset.rfl ((Nat.le_mul_of_pos_left _
      (by omega : 0 < 1+A.card)).trans (rad_orbit ht lg))⟩

end
end Green27.Catch
