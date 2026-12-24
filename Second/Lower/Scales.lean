/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Second.Lower.Powers

@[expose] public section

/-!
# Size bounds for the descent

`Scale.steps` bounds the number of reductions. The lemma `Scale.density`
controls the sparse case before the final count.
-/

namespace Green27.Referee.Cleared

open Green27.Referee.Dyadic (B U bp ba bm ub two unit part seed trials singles size d)
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {a b i t x y r s p n l z w u e : ℕ}

lemma Scale.seed_size (H : Scale a t n p) (h : x ^ 2 ≤ 16 * n * (Catch.bits n) ^ 200) :
    x + 1 ≤ seed t := by
  have ht := H.ten_thousand_le
  have hn : U n (400 * t + 400) := (ub _).pre H.hi.le |>.weaken
  have est := ((show U 16 4 by decide).mul hn).mul
    (H.poly (j := 200) (show Catch.bits n ≤ 1000000 * t from H.bits.2.trans (by omega)))
  have g : U x (201 * t - 1) := U.square (h.trans est.le) (by omega)
  exact g.inc.weaken

lemma Scale.cap (H : Scale a t n p) : U (Cleared.cap t) (201 * t) :=
  (ub _).weaken (by have := H.ten_thousand_le; omega)

lemma Scale.denom (H : Scale a t n p) : 6 ^ ht a < p :=
  lt_of_le_of_lt (((show U 6 3 by decide).pow _).weaken
    (show 3 * ht a ≤ unit t by
      have g := (show U 3 2 by decide).mul (ub (a + 1024))
      exact g.weaken (by have := H.tall; have := H.ten_thousand_le; omega))).le H.primeSize

lemma Scale.row (H : Scale a t n p) (hx : U x (1000 * t)) (hy : U y (300 * t)) :
    (plan a t).rowOK x y := by
  change x * y ^ 4 * d t ^ 5 < 4 ^ trials t
  rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul]
  exact ((hx.mul (hy.pow 4)).mul ((ub (2 * t)).pow 5)).lt
    (by unfold trials; have := H.t_pos; omega)

lemma Scale.few (H : Scale a t n p) : 7 ^ trials t * n ≤ 8 ^ trials t * singles t := by
  have h : n ≤ B (500 * t) := H.nu.weaken
  have m : B (500 * t) * 7 ^ trials t ≤ 8 ^ trials t := by
    rw [trials, show 4000 * t = 8 * (500 * t) by ring, pow_mul 7 8, pow_mul 8 8]
    rw [B, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ h).trans (m.trans (Nat.le_mul_of_pos_right _ (bp _)))

lemma Scale.steps (_H : Scale a t n p) : Cleared.cap t ≤ rounds a * (save a t + 1) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  unfold rounds save part
  rw [← ba]
  exact bm (by omega)

lemma Scale.test (H : Scale a t n p) : U (2 * (plan a t).m + 1) (11 * t) :=
  (two.mul ((show U 5 3 by decide).mul ((ub (2 * t)).pow 5))).inc.weaken
      (by have := H.ten_thousand_le; omega)

lemma Scale.width (H : Scale a t n p) : U (Referee.width (plan a t).m) (22 * t) :=
  (H.test.pow 2).weaken

lemma Scale.misses (H : Scale a t n p) : U (Referee.misses (plan a t).m) (45 * t) :=
  (H.width.add (H.test.pow 4)).inc.weaken (by have := H.ten_thousand_le; omega)

lemma Scale.threshold (H : Scale a t n p) : U (Slots.threshold (plan a t).m) (45 * t) :=
  (H.width.add (two.mul (H.test.pow 4).inc)).weaken (by have := H.ten_thousand_le; omega)

lemma Scale.loss (H : Scale a t n p) : U (Referee.loss (plan a t).m) (57 * t) := by
  have g := (H.misses.add H.threshold).add ((H.threshold.add H.threshold).mul H.test)
  have j := (H.test.inc.mul H.threshold.inc).add (two.mul g)
  exact j.weaken (by have := H.ten_thousand_le; omega)

lemma Scale.absorb (H : Scale a t n p) : 2 * freeCount (plan a t).m ≤ singles t :=
  (two.mul (((H.test.pow 2).add (H.test.pow 3)).add (H.test.pow 4))).weaken
    (by have := H.ten_thousand_le; omega)

lemma Scale.select (H : Scale a t n p) (hv : y ≤ seed t) (h : size t < x) (xn : x ≤ n) :
    n * (y * Referee.misses (plan a t).m + y * Referee.misses (plan a t).m) ^ 6 *
      (2 * (Nat.log 2 (16 * x) + 1)) ^ 6 < x ^ 6 := by
  have ht := H.ten_thousand_le
  have v : U y (201 * t) := hv
  have u := v.mul H.misses
  have deg : Nat.log 2 (16 * x) ≤ 4 + 401 * t := by
    have hn := (show U 16 4 by decide).mul (H.nu.pre xn)
    exact (Nat.log_mono_right hn.le).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have f : U (2 * (Nat.log 2 (16 * x) + 1)) t := H.lin (by omega)
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left h (by decide : 6 ≠ 0))
  unfold size B
  rw [← pow_mul]
  exact ((H.nu.mul ((u.add u).pow 6)).mul (f.pow 6)).weaken

lemma Scale.density (H : Scale a t n p) :
    U ((plan a t).thin) (400 * t - a) := by
  have g := H.tall
  have k := H.accuracy
  have sc : U (save a t) (200 * t - (a + 1024)) := ub _
  have b := (two.mul sc).add (show U 3 2 by decide)
  have v := sc.add (ub (160 * t))
  have l : U ((plan a t).weakLimit) (200 * t - (a + 1024) + 1) := v.weaken
  have u := ((two.mul (H.loss.add l)).add H.width).add H.threshold
  have j := two.mul (H.misses.add (H.test.mul H.threshold))
  have floor : U (densityFloor (plan a t).m (plan a t).weakLimit) (200 * t - (a + 1000)) :=
    (u.add j).weaken
  have d := ub (200 * t + 512)
  exact ((d.mul floor).add (b.mul d)).weaken

end
end Green27.Referee.Cleared
