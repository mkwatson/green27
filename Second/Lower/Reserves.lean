/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Scales

@[expose] public section

/-!
# Paying for the common denominator

`Scale.advance` shows that each move respects the bounds on the number of marks
and the logarithm of the word length, including the factorial in the division step.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U bp ba bm smallB ub one two unit trials singles c)
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {a b i t x y r s p n l z w u e : ℕ}

lemma mult_pos (a i : ℕ) : 0 < mult a i := bp _

lemma mult_lower (a i : ℕ) : B 500 ≤ mult a i := bm (by omega)

lemma ht_le_mult (a i : ℕ) : ht a ≤ mult a i := (smallB _).le.trans (bm (by omega))

lemma mult_next (a i) : mult a (i + 1) = B 500 * mult a i := by
  unfold mult
  rw [← ba, show 500 * (i + 1 + 1) + 10 * ht a = 500 + (500 * (i + 1) + 10 * ht a) by omega]

lemma mult_mono (a : ℕ) (h : i ≤ r) : mult a i ≤ mult a r := bm (by omega)

set_option exponentiation.threshold 500 in
lemma mult_large (a i : ℕ) : 1000000000000 ≤ mult a i :=
  le_trans (show 1000000000000 ≤ B 500 by decide) (mult_lower _ _)

lemma Scale.start (H : Scale a t n p) (g : (u * (Catch.bits n) ^ 5) ^ 2 ≤ 600008 ^ 2 * n) :
    room a t 0 u (2 ^ (6 * (Catch.bits n) ^ 4)) := by
  have hu : U n (400 * t + 400) := (ub _).pre H.hi.le |>.weaken
  have hh : U (u * (Catch.bits n) ^ 5) (200 * t + 220) :=
    U.square (g.trans ((((show U 600008 20 by decide).pow 2).mul hu).le)) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H.bits.1 5))
    apply hh.le.trans
    rw [ba, mul_comm]
    exact Nat.mul_le_mul_right _ ((bm (by decide : 220 ≤ 500)).trans (mult_lower a 0))
  refine (ub (6 * (Catch.bits n) ^ 4)).inc.weaken ?_
  have e := Nat.pow_le_pow_left H.bits.2 4
  rw [mul_pow] at e
  have h := Nat.mul_le_mul_right (t ^ 4) (mult_large a 0)
  have pos := pow_pos H.t_pos 4
  omega

lemma Scale.marks (H : Scale a t n p) :
    ((plan a t).j + 1) * (plan a t).jointCost * t ^ 5 ≤ unit t ∧
    (plan a t).j * (plan a t).singleCost * t ^ 5 ≤ unit t ∧
    (plan a t).testCost * t ^ 5 ≤ unit t := by
  have tp := H.t_pos
  have poly := (H.poly (x := 1000000 * t) (j := 7) le_rfl).le
  rw [mul_pow] at poly
  have one : ((4000 * t + 1) * (10 * (4000 * t * (4 * 2))) * t ^ 5) ≤ B t := by
    have h := Nat.mul_le_mul_right (10 * (4000 * t * (4 * 2)) * t ^ 5)
        (show 4000 * t + 1 ≤ 4001 * t by omega)
    rw [mul_assoc]
    exact h.trans ((show 4001 * t * (10 * (4000 * t * (4 * 2)) * t ^ 5) =
      (4001 * 10 * 4000 * (4 * 2)) * t ^ 7 by ring).le.trans
        ((Nat.mul_le_mul_right _
            (by decide : 4001 * 10 * 4000 * (4 * 2) ≤ 1000000 ^ 7)).trans poly))
  have h : ((plan a t).j + 1) * (plan a t).jointCost * t ^ 5 ≤ unit t := by
    change (4000 * t + 1) * (10 * (4000 * t * (4 * B (199 * t + 1)))) * t ^ 5 ≤ B (200 * t)
    rw [ba, show B 1 = 2 by rfl, show 200 * t = 199 * t + t by omega, ba]
    apply le_trans _ (Nat.mul_le_mul_left _ one)
    exact le_of_eq (by ring)
  refine ⟨h, le_trans ?_ h, le_trans ?_ h⟩
  · apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul (Nat.le_succ _)
    exact Nat.mul_le_mul_right _ (by decide : 5 ≤ 10)
  apply Nat.mul_le_mul_right
  change 80 * (4000 * t * c t) ≤ (4000 * t + 1) * (10 * (4000 * t * (4 * c t)))
  apply le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ 4000 * t + 1 by omega))
  exact le_of_eq (by ring)

/-- Exponent bounding one plus the radius in base two. -/
def expn (a t i : ℕ) := mult a i * t ^ 4

lemma radius_lower (a t i : ℕ) : 1000000000 * t ≤ expn a t i :=
  Nat.mul_le_mul ((show 1000000000 ≤ 1000000000000 by decide).trans (mult_large a _))
    (Nat.le_self_pow (by decide) _)

set_option exponentiation.threshold 500 in
lemma radius_growth (a t i : ℕ) : 100 * expn a t i ≤ expn a t (i + 1) := by
  unfold expn
  rw [mult_next, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 100 ≤ B 500 by decide))

lemma Scale.trial (H : Scale a t n p) (i : ℕ) : U (rate n ^ trials t) (expn a t i) := by
  have f : U (rate n) (500 * t) := ((show U 1000 10 by decide).mul
    (((two.mul H.nu).add (show U 3 2 by decide)).add (show U 4 2 by decide))).weaken
    (by have := H.ten_thousand_le; omega)
  refine (f.pow _).weaken ?_
  rw [trials, show 500 * t * (4000 * t) = 2000000 * t ^ 2 by ring]
  exact Nat.mul_le_mul ((by decide : 2000000 ≤ 1000000000000).trans (mult_large a _))
    (Nat.pow_le_pow_right H.t_pos (by decide))

lemma Scale.project (H : Scale a t n p) (h : U (e + 1) (3 * expn a t i)) :
    U (outer (level n e) + 1) (5 * expn a t i) := by
  have g := radius_lower a t i
  have tt := H.ten_thousand_le
  have c := ((two.mul H.nu).add (show U 3 2 by decide)).add (show U 4 2 by decide)
  exact ((show U 200 8 by decide).mul (c.mul h).inc).inc.weaken

set_option exponentiation.threshold 500 in
lemma Scale.advance (H : Scale a t n p) {v : ℕ} (hi : i < 2 * rounds a + 4)
    (room' : room a t i u e) (mv : (plan a t).ScaledMove n u e v r) :
    room a t (i + 1) v r := by
  obtain ⟨_, mark, len⟩ := room'
  change U (e + 1) (expn a t i) at len
  have h := radius_lower a t i
  have tt := H.ten_thousand_le
  have use := radius_growth a t i
  have add (x) (small : x * t ^ 5 ≤ unit t) :
      (u + x) * t ^ 5 ≤ 2 * (mult a i * unit t) := by
    rw [add_mul, two_mul]
    exact Nat.add_le_add mark (small.trans (Nat.le_mul_of_pos_left _ (mult_pos _ _)))
  have prod (v x) (vv : v ≤ u + x) (sm : x * t ^ 5 ≤ unit t) :
      v * t ^ 5 ≤ mult a (i + 1) * unit t := by
    rw [mult_next, mul_assoc]
    exact (Nat.mul_le_mul_right _ vv).trans ((add x sm).trans
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ B 500)))
  have joint : (plan a t).j * (plan a t).jointCost * t ^ 5 ≤ unit t :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans H.marks.1
  have rate' := (H.trial i).mul (len.add len)
  have initial : U (rate n ^ trials t * (e + e + 1)) (3 * expn a t i) :=
    (rate'.pre (Nat.mul_le_mul_left _ (by omega))).weaken
  have out := H.project (len.weaken (show expn a t i ≤ 3 * expn a t i by omega))
  refine ⟨by omega, ?_⟩
  change _ ∧ U _ (expn a t (i + 1))
  cases mv with
  | singles x y => exact ⟨prod _ _ x H.marks.2.1, (initial.pre y).weaken⟩
  | pack x y => exact ⟨prod _ _ x joint, (initial.pre y).weaken⟩
  | pair x y z =>
    have big := H.marks.1
    rw [add_mul, one_mul] at big
    exact ⟨prod _ _ (z.trans ((Nat.add_le_add_right x _).trans_eq (add_assoc _ _ _))) big,
      (H.project (initial.pre y)).weaken⟩
  | tests x => exact ⟨prod _ _ x H.marks.2.2, out.weaken⟩
  | divide x y =>
    refine ⟨prod _ _ (y.trans x) H.marks.2.2, ?_⟩
    have a6 := (show U 6 3 by decide).pow (ht a)
    have a7 := (show U 7 3 by decide).pow (ht a)
    have small : mult a i ≤ expn a t i := Nat.le_mul_of_pos_right _ (pow_pos H.t_pos _)
    have hsm := (ht_le_mult a i).trans small
    have grow := (two.mul (two.mul (two.mul ((a6.mul a7).mul
      (out.pre (Nat.le_succ _))))))
    have fac : U (common (ht a)) (expn a t i) := by
      have g : 3 * ht a * 6 ^ ht a ≤ mult a i :=
        ((show U (3 * ht a) (3 * ht a) from (smallB _).le).mul a6).weaken (by omega)
      exact ((a6.pow (6 ^ ht a)).pre (Nat.factorial_le_pow _)).weaken (g.trans small)
    exact (((len.pre (Nat.le_succ _)).add grow).mul fac).inc.weaken

end
end Green27.Referee.Cleared
