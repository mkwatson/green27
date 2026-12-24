/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Compression

@[expose] public section

/-!
# Size of the final encoding

`Scale.spending` bounds the number of choices outside the main ternary digits
at the final precision.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U ba ub two unit part order cut widthPin count fee ways_short len
  length)
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {a b i t x y r s p n l z w u e : ℕ}

/-- Number of initial labels charged in the final count. -/
def root (a t v y : ℕ) :=
  let m := (plan a t).m
  width m + (v - y) + (loss m + cut t)

/-- Edge allowance in excess of twice the size of the input set. -/
def excess (a t y : ℕ) :=
  let m := (plan a t).m
  y * width m + (y * (misses m + threshold m) + y * (misses m + threshold m)) +
    2 * (y * threshold m)

/-- Root count including the allowance for exceptional rows. -/
def allRoots (a t v y : ℕ) := root a t v y + y * Slots.threshold (plan a t).m / (cut t + 1)

/-- Factor in the count contributed by the choices outside the ternary digits. -/
def spend (a t v y b L : ℕ) :=
  chargeWays v b (allRoots a t v y) L (ht a) (order t) (count a) (widthPin t) (part t a)

variable {v : ℕ}

lemma Scale.root_bound (H : Scale a t n p) (few : v - y ≤ (plan a t).bad + (plan a t).weakLimit) :
    U (root a t v y) (200 * t - (a + 900)) := by
  have g := H.tall
  have u := H.accuracy
  have s := ub (200 * t - (a + 1024))
  have sm : U (v - y) (200 * t - (a + 1000)) :=
    ((((two.mul s).add (show U 3 2 by decide)).add (s.add (ub (160 * t)))).pre few).weaken
  exact ((H.width.add sm).add (H.loss.add (ub (100 * t)))).weaken

lemma Scale.excess_bound (H : Scale a t n p) (vy : y ≤ Cleared.cap t) :
    excess a t y ≤ (part t a) ^ 2 := by
  have high := H.tall
  have pos := H.accuracy
  have hy := H.cap.pre vy
  have s := hy.mul (H.misses.add H.threshold)
  unfold part
  rw [sq, ← ba]
  exact (((hy.mul H.width).add (s.add s)).add (two.mul (hy.mul H.threshold))).weaken

lemma Scale.roots (H : Scale a t n p) (small : v ≤ Cleared.cap t) (yv : y ≤ v)
    (few : v - y ≤ (plan a t).bad + (plan a t).weakLimit) :
    (2 * v + Cleared.ht a * (allRoots a t v y + 2)) / Cleared.ht a ≤ 2 * part t a := by
  have g := H.tall
  have u := H.accuracy
  have bv : U v (200 * t + 512) := small
  have c : U (y * Slots.threshold (plan a t).m / (cut t + 1)) (150 * t) :=
    ((bv.pre yv).mul H.threshold).div (Nat.le_succ (B (100 * t)))
  have d := ((H.root_bound few).add c).add two
  have f := (two.mul bv).add ((ub (a + 1024)).mul d)
  have h : U ((2 * v + Cleared.ht a * (allRoots a t v y + 2)) / Cleared.ht a) (200 * t - a) :=
    f.div (le_refl (B (a + 1024)))
  exact h.le.trans (Nat.le_mul_of_pos_left _ (by decide))

set_option exponentiation.threshold 500 in
lemma Scale.spending (H : Scale a t n p) (g : room a t i u e)
    (small : v ≤ Cleared.cap t) (yv : y ≤ v)
    (few : v - y ≤ (plan a t).bad + (plan a t).weakLimit)
    (extra : b ≤ u + (plan a t).testCost) :
    U (Cleared.spend a t v y b (outer (level n e))) (4 * fee a t) := by
  obtain ⟨hi, marks, rad⟩ := g
  have ht' := H.tall
  have pos := H.accuracy
  have big' := radius_lower a t i
  have next := radius_growth a t i
  have rb := H.project (rad.weaken (by unfold expn; omega : mult a i * t ^ 4 ≤ 3 * expn a t i))
  have rb' := rb.pre (Nat.le_succ _)
  have more : b * t ^ 5 ≤ mult a (i + 1) * unit t := by
    apply (Nat.mul_le_mul_right _ extra).trans
    rw [add_mul, mult_next, mul_assoc]
    have h := H.marks.2.2.trans (Nat.le_mul_of_pos_left _ (mult_pos a i))
    exact (Nat.add_le_add marks h).trans ((two_mul _).ge.trans
      (Nat.mul_le_mul_right _ (show 2 ≤ B 500 by decide)))
  have len' := length H.a_pos t
  have words : U (len a t + 6 * v + len a t) (200 * t + 5000 * a) :=
    ((len'.add ((show U 6 3 by decide).mul (show U v (200 * t + 512) from small))).add len').weaken
  have bits := ways_short H.a_pos H.a_le_t (H.roots small yv few) words
  have depth : Cleared.ht a ≤ expn a t i :=
    (ht_le_mult _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos H.t_pos _))
  have h1 := H.marks_light (by omega : i + 1 ≤ 2 * rounds a + 5) more
    (((words.mul ((show U 7 3 by decide).pow (Cleared.ht a))).mul rb').weaken)
  have h2 := H.marks_light (by omega : i + 1 ≤ 2 * rounds a + 5) more ((len'.mul rb').weaken)
  have light : part t a ≤ fee a t := Nat.le_mul_of_pos_left _ (by omega)
  exact (((bits.mul h1).mul h2).mul (H.pins (by omega) H.a_le_t)).weaken

end
end Green27.Referee.Cleared
