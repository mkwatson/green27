/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Count
public import Groups.Asymptotic

@[expose] public section
namespace Green27.Groups.Packing
open Finset Filter Real Referee Referee.Dyadic
open scoped Classical
noncomputable section

/-- For fixed c and D, a signed alphabet of c times the square root costs
fewer than n/d bits at length Dn, once n is large enough. -/
lemma cheap (c D d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Mixed.ways (c*(Nat.sqrt n+1)) (D*n) ≤ 2^(n/d) := by
  obtain ⟨u,hu,g,du⟩ := ((eventually_ge_atTop 1).and
    ((exponential (60*d) 1).and (eventually_ge_atTop D))).exists
  rw [pow_one] at g
  let m := B u
  have mp : 0 < m := bp _
  have dm : D ≤ m := du.trans (by
    exact (Nat.le_mul_of_pos_left u (by positivity : 0 < 60*d)).trans g)
  have cost : (2*u+3)*6*d ≤ m := by
    apply le_trans _ g
    nlinarith only [Nat.mul_le_mul_right d hu, Nat.zero_le d]
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop ((2*c*m)^2)] with n mn sz
  let b := n/m+1
  have nb : n ≤ m*b := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul mp).mp (show n/m < b from Nat.lt_succ_self _)).le
  have small : c*(Nat.sqrt n+1) ≤ b := by
    have le : 2*c*m ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using sz)
    have hp : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by have := mp.trans_le mn; omega)
    apply le_trans _ (Nat.le_succ _)
    apply (Nat.le_div_iff_mul_le mp).mpr
    calc
      _ ≤ c*(2*Nat.sqrt n)*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (2*c*m)*Nat.sqrt n := by ring
      _ ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ le
      _ ≤ n := by simpa [sq] using Nat.sqrt_le' n
  apply (ways_mono small (le_refl (D*n))).trans
  unfold Mixed.ways
  rw [←Nat.choose_symm_add]
  have ub : 2*b+1+D*n ≤ B (2*u+1)*(2*b+1) := by
    have eq : B (2*u+1) = 2*(m*m) := by
      unfold m B
      rw [pow_succ',two_mul u,pow_add]
    rw [eq]
    have l : D*n ≤ m*m*b := (Nat.mul_le_mul dm nb).trans_eq (mul_assoc _ _ _).symm
    have k : 1 ≤ m*m := Nat.mul_pos mp mp
    nlinarith only [l,k,Nat.mul_le_mul_right b k,Nat.zero_le b]
  apply (choose_bound ub).trans
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h : 1 ≤ n/m := (Nat.le_div_iff_mul_le mp).mpr (by simpa using mn)
  have le : 2*b+1 ≤ 6*(n/m) := by unfold b; omega
  calc
    _ ≤ (2*u+3)*(6*(n/m))*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left _ le)
    _ = (2*u+3)*6*d*(n/m) := by ring
    _ ≤ m*(n/m) := Nat.mul_le_mul_right _ cost
    _ ≤ _ := Nat.mul_div_le _ _

lemma error_small (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, errorCount d n ≤ 2^(n/d) := by
  filter_upwards [cheap (budget d*2048) (10*7^d*(4*budget d)) d hd] with n h
  unfold errorCount errorLetters errorLength
  rwa [←mul_assoc (budget d),show 10*n*7^d*(4*budget d)=10*7^d*(4*budget d)*n by ring]

lemma root_count (a n : ℕ) :
    let b := n/B a+1
    Mixed.ways (7*b) (10*n) ≤ 2^((a+3)*(15*b)) := by
  intro b
  have en : n ≤ B a*b := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul (bp _)).mp (show n/B a < b from Nat.lt_succ_self _)).le
  have small : 2*(7*b)+1+10*n ≤ B (a+1)*(2*(7*b)+1) := by
    rw [show B (a+1)=2*B a from pow_succ' _ _]
    have l := bp a
    nlinarith only [en,l,Nat.mul_le_mul_right b (bp a),Nat.zero_le b]
  unfold Mixed.ways
  rw [←Nat.choose_symm_add]
  have bb : 2*(7*b)+1 ≤ 15*b := by have : 1 ≤ b := Nat.succ_pos _; omega
  exact (choose_bound small).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left (a+3) bb))

end
end Green27.Groups.Packing
