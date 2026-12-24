/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Reserves
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Green27.Referee.Dyadic
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
variable {a b i t x y r s p n l z w u e : ℕ}

/-- Count in bits, with the number of letters in the lower index. -/
lemma choose_bound (g : x ≤ B l*y) : U (x.choose y) ((l+2)*y) := by
  have h : (x:ℝ) ≤ (2:ℝ)^l*y := by unfold B at g; exact_mod_cast g
  have e : exp (y:ℝ) ≤ (2:ℝ)^(2*y) := by
    rw [← le_log_iff_exp_le (by positivity), log_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_comm 2, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [log_two_gt_d9])
  have f : (x.choose y:ℝ) ≤ (2:ℝ)^((l+2)*y) := calc
    _ ≤ (x:ℝ)^y / (y.factorial:ℝ) := Nat.choose_le_pow_div _ _
    _ ≤ ((2:ℝ)^l*y)^y / y.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = ((2:ℝ)^l)^y * ((y:ℝ)^y / y.factorial) := by rw [mul_pow, mul_div_assoc]
    _ ≤ ((2:ℝ)^l)^y * exp y := mul_le_mul_of_nonneg_left
      (pow_div_factorial_le_exp _ (by positivity) y) (by positivity)
    _ ≤ _ := by
      rw [add_mul, pow_add, pow_mul 2 l]
      exact mul_le_mul_of_nonneg_left e (by positivity)
  unfold U B
  exact_mod_cast f

lemma ways_short (l0 : 1 ≤ l) (lt : l ≤ t)
    (hx : x ≤ 2*part t l) (hy : U y (200*t+5000*l)) :
    U (Mixed.ways x y) (fee l t) := by
  have cost := ways_mono hx (le_refl y)
  apply U.pre _ cost
  unfold Mixed.ways
  rw [← Nat.choose_symm_add]
  let r := 2*(2*part t l)+1
  have g : r+y ≤ B (5003*l)*r := by
    have yr : U r (200*t+5000*l) :=
      (two.mul (two.mul (ub (200*t-l)))).inc.weaken
    have top := yr.add hy
    have small : part t l ≤ r := by unfold r; omega
    apply le_trans _ (Nat.mul_le_mul_left _ small)
    unfold part
    rw [← ba]
    exact top.weaken
  refine (choose_bound g).weaken ?_
  have pr : 0 < part t l := bp _
  exact (Nat.mul_le_mul (show 5003*l+2 ≤ 5005*l by omega)
    (show r ≤ 5*part t l by unfold r; omega)).trans
      ((show 5005*l*(5*part t l) = 25025*l*part t l by ring).le.trans
        (Nat.mul_le_mul_right _ (by omega)))

lemma Scale.mbig (H : Scale a t n p) (hi : i ≤ 2*rounds a+5) :
    1000000*(mult a i)^2*B a ≤ t :=
  le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (multi a (hi.trans (by omega))) _))) H.enormous

lemma Scale.marks_light (H : Scale a t n p) (hi : i ≤ 2*rounds a+5)
    (mark : u*t^5 ≤ mult a i*unit t) (len : U y (20*expn a t i)) :
    U (Mixed.ways u y) (part t a) := by
  have e := H.mbig hi
  have h := mp a i
  have t0 := H.t0
  have mt : mult a i ≤ t :=
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide :
      0 < 1000000))).trans ((Nat.le_mul_of_pos_right _ (bp a)).trans e)
  have us : u ≤ unit t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos H.tp 5)
    rw [mul_comm (unit t)]
    exact mark.trans (Nat.mul_le_mul_right _ (mt.trans (Nat.le_self_pow (by decide) _)))
  have un := (two.mul ((ub (200*t)).pre us)).inc
  have yb := (un.add len).weaken (show max (1+200*t+1) (20*expn a t i)+1 ≤ 21*expn a t i by
    have := H.tiny i; omega)
  unfold Mixed.ways
  rw [← Nat.choose_symm_add]
  have q := Nat.choose_le_pow (2*u+1+y) (2*u+1)
  refine (yb.pow (2*u+1)).pre q |>.weaken ?_
  have t5 : t^5 ≤ unit t := (H.poly (j := 5) (x := t) (by omega)).weaken
  have l : (2*u+1)*t^5 ≤ 3*mult a i*unit t := by
    have f := t5.trans (Nat.le_mul_of_pos_left _ h)
    rw [add_mul, one_mul, mul_assoc, mul_assoc]
    omega
  have sub := unit_split (show a ≤ 200*t by have := H.at'; omega)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos H.tp 5)
  calc
    _ = 21*expn a t i*((2*u+1)*t^5) := mul_assoc _ _ _
    _ ≤ 21*expn a t i*(3*mult a i*unit t) := Nat.mul_le_mul_left _ l
    _ = (63*(mult a i)^2*B a)*part t a*t^4 := by unfold expn; rw [mul_assoc (63*_ ), sub]; ring
    _ ≤ t*part t a*t^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 63 ≤ 1000000 by decide))).trans e))
    _ = _ := by ring

lemma Scale.safe (H : Scale a t n p) (g : room a t i u e) :
    Mixed.ways u ((order t+order t)*((2*n+1)*e)) < Relative.lower p (order t) ∧
    Mixed.ways u ((1+n)*e) < p := by
  obtain ⟨hi, x, y⟩ := g
  change U (e+1) (expn a t i) at y
  have tt := H.t0
  have tl := H.tiny i
  have small : part t a < unit t := bl (by have := H.ap; omega)
  have own := ub (200*t+205)
  have e' := y.pre (Nat.le_succ _)
  constructor
  · apply lt_of_le_of_lt _ H.lower_bound
    apply le_trans _ (bm small.le)
    exact H.marks_light (by omega : i ≤ 2*rounds a+5) x
      (((own.add own).mul (((two.mul H.nu).inc).mul e')).weaken)
  apply lt_of_le_of_lt _ H.primeSize
  apply le_trans _ (bm small.le)
  exact H.marks_light (by omega : i ≤ 2*rounds a+5) x (((one.add H.nu).mul e').weaken)

end
end Green27.Referee.Dyadic
