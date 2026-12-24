/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Accounting

@[expose] public section

namespace Green27.Referee.Dyadic
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
variable {a b i t x y r s p n l z w u e : ℕ}

variable {v : ℕ} {ε : ℝ}

lemma logU (h : U x y) : log (x:ℝ) ≤ y*log 2 := by
  have le : log (x:ℝ) ≤ log (B y:ℝ) := by
    rcases Nat.eq_zero_or_pos x with eq|pos
    · simpa [eq] using log_natCast_nonneg (B y)
    exact log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr h.le)
  simpa only [B, Nat.cast_pow, Nat.cast_ofNat, log_pow] using le

def total (a t n v y b e : ℕ) :=
  expense n v y b (plan a t).m (outer (level n e)) (cut t) (ht a) (order t)
    (count a) (widthPin t) (part t a)

def charge (a t n : ℕ) := (√(2*(n:ℝ))+6*(fee a t:ℝ))*log 3

lemma cost_form (a t n v y b e : ℕ) :
    total a t n v y b e =
    (√(2*(n:ℝ)+(excess a t y:ℝ))+(root a t v y:ℝ))*log 3 +
      log (spend a t v y b (outer (level n e))) := by
  unfold total expense
  simp only [spend, allRoots, root, excess, add_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

lemma Scale.cost (H : Scale a t n p) (g : room a t i u e)
    (small : v ≤ Dyadic.cap a t) (yv : y ≤ v)
    (few : v-y ≤ (plan a t).bad+(plan a t).weakLimit)
    (extra : b ≤ u+(plan a t).testCost) :
    total a t n v y b e ≤ charge a t n := by
  rw [cost_form]
  have f : part t a ≤ fee a t := Nat.le_mul_of_pos_left _ (by have := H.ap; omega)
  have rt : root a t v y ≤ fee a t := le_trans (H.rootBound few |>.weaken).le f
  have el : (excess a t y:ℝ) ≤ (fee a t:ℝ)^2 := by
    exact_mod_cast (H.excessBound (yv.trans small)).trans (Nat.pow_le_pow_left f 2)
  have sl : √(2*(n:ℝ)+(excess a t y:ℝ)) ≤ √(2*(n:ℝ))+(fee a t:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity)]
    exact (add_le_add_right el _).trans (by have : 0 ≤ 2 * √(2*(n:ℝ)) * fee a t := by positivity
                                            linarith only [this])
  have lg := logU (H.spending g small yv few extra)
  rw [Nat.cast_mul, Nat.cast_ofNat] at lg
  have three : 0 < log 3 := log_pos (by norm_num)
  have bit := lg.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 3)) (by positivity))
  have add := mul_le_mul_of_nonneg_right (add_le_add sl (Nat.cast_le.mpr rt)) three.le
  exact (add_le_add add bit).trans_eq (by unfold charge; ring)

lemma Scale.cost_small (H : Scale a t n p)
    (tiny : 600000*(a:ℝ) ≤ ε*(B a:ℝ)) (he : 0 < ε) :
    charge a t n ≤ (1+ε)*√(2*(n:ℝ))*log 3 := by
  have s : (unit t:ℝ) ≤ √(2*(n:ℝ)) := by
    apply le_sqrt_of_sq_le
    exact_mod_cast (H.lower.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have h : 6*(fee a t:ℝ) ≤ ε*(unit t:ℝ) := by
    rw [← unit_split (show a ≤ 200*t by have := H.at'; omega), fee]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (α := ℝ) (part t a))]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left s he.le))

lemma Scale.cost_binom (H : Scale a t n p) :
    charge a t n < log ((order t+order t).choose (order t)) := by
  have hn : U n (400*t+400) := (ub _).pre H.hi.le |>.weaken
  have hn' : 2*n ≤ B (200*t+201)^2 := by rw [sq, ← ba]; exact (two.mul hn).weaken
  have sq : √(2*(n:ℝ)) ≤ (B (200*t+201):ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hn'⟩
  have eq : order t = 16*B (200*t+201) := by
    rw [order, show 200*t+205=4+(200*t+201) by omega, ba]; rfl
  have lt : 2*(B (200*t+201)+6*fee a t) < order t := by
    have g := H.cheap le_rfl H.at'
    have c : unit t ≤ B (200*t+201) := bm (by omega)
    omega
  have real' : 2*(√(2*(n:ℝ))+6*(fee a t:ℝ)) < (order t:ℝ) := by
    have r : 2*((B (200*t+201):ℝ)+6*(fee a t:ℝ)) < (order t:ℝ) := by exact_mod_cast lt
    linarith only [r, sq]
  have log3 : log 3 ≤ 2*log 2 := by
    have l := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [log_pow, Nat.cast_ofNat] at l
    exact l
  have lower : B (order t) ≤ (order t+order t).choose (order t) := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
        B] using ThreeReps.exp_le_central (order t)
  apply lt_of_lt_of_le _ (log_le_log (Nat.cast_pos.mpr (bp _)) (Nat.cast_le.mpr lower))
  rw [B, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left log3
    (by positivity : (0:ℝ) ≤ √(2*(n:ℝ))+6*(fee a t:ℝ)))
  rw [← mul_assoc, mul_comm _ 2]
  exact mul_lt_mul_of_pos_right real' (log_pos (by norm_num))

end
end Green27.Referee.Dyadic
