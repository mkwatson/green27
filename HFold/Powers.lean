/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Arithmetic
public import ThreeReps.Staircase

@[expose] public section

/-! Explicit dyadic parameters. The large scale t grows with n. The
accuracy index a is fixed first. -/
namespace Green27.Referee.Dyadic
open Finset Slots Real Filter
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
def B (i : ℕ) := (2:ℕ)^i
def U (x i : ℕ) := x ≤ B i
instance (x i : ℕ) : Decidable (U x i) := inferInstanceAs (Decidable (x ≤ B i))
variable {a b i t x y r s p n : ℕ}
lemma bp (i) : 0 < B i := pow_pos (by decide) _
lemma ba (i j) : B (i+j) = B i * B j := pow_add _ _ _
lemma bm (h : i ≤ t) : B i ≤ B t := Nat.pow_le_pow_right (by decide) h
lemma bl (h : i < t) : B i < B t := Nat.pow_lt_pow_right (by decide) h
lemma smallB (i) : i < B i := Nat.lt_two_pow_self
lemma U.le (h : U x i) : x ≤ B i := h
lemma U.weaken (h : U x i) (f : i ≤ t := by omega) : U x t := h.le.trans (bm f)
lemma U.lt (h : U x i) (f : i < t := by omega) : x < B t := h.le.trans_lt (bl f)
lemma U.pre (h : U x i) (f : y ≤ x) : U y i := f.trans h.le
lemma U.mul (h : U x i) (g : U y t) : U (x*y) (i+t) := by
  unfold U; rw [ba]; exact Nat.mul_le_mul h g
lemma U.add (h : U x i) (g : U y t) : U (x+y) (max i t+1) := by
  unfold U; rw [ba]
  change x+y ≤ _*2
  rw [mul_two]
  exact Nat.add_le_add (h.weaken (le_max_left _ _)) (g.weaken (le_max_right _ _))
lemma U.pow (h : U x i) (r : ℕ) : U (x^r) (i*r) := by
  unfold U B; rw [pow_mul]; exact Nat.pow_le_pow_left h _
lemma ub (i) : U (B i) i := le_rfl
lemma one : U 1 0 := by decide
lemma two : U 2 1 := by decide
lemma U.inc (h : U x i) : U (x+1) (i+1) := (h.add one).weaken
lemma U.square (h : x^2 ≤ B i) (le : i ≤ t*2) : U x t := by
  have hh := h.trans (bm le)
  unfold B at hh
  rw [pow_mul] at hh
  unfold U B
  exact le_of_not_gt (fun h => hh.not_gt (Nat.pow_lt_pow_left h (by decide)))

def ht (a : ℕ) := B (40*a)
def rounds (a : ℕ) := B (50*a)
def factor (a : ℕ) := B (10*ht a)
def mult (a i : ℕ) := factor a ^ (i+1)
def big (a : ℕ) := mult a (2*rounds a+6)
def unit (t : ℕ) := B (200*t)
def part (t a : ℕ) := B (200*t-a)
def cap (a t : ℕ) := B (200*t+4*a)
def order (t : ℕ) := B (200*t+205)
def seed (t : ℕ) := B (201*t)
def trials (t : ℕ) := 4000*t
def singles (t : ℕ) := B (160*t)
def size (t : ℕ) := B (390*t)
def d (t : ℕ) := B (2*t)
def c (t : ℕ) := B (199*t+1)
def save (a t : ℕ) := part t (40*a)
def cut (t : ℕ) := B (100*t)
def widthPin (t : ℕ) := B (195*t)
def count (a : ℕ) := 1000*a
def fee (a t : ℕ) := 100000*a*part t a

def room (a t i u e : ℕ) :=
  i ≤ 2*rounds a+4 ∧ u*t^5 ≤ mult a i * unit t ∧ U (e+1) (mult a i*t^4)

def plan (a t : ℕ) : Parameters :=
  ⟨c t, d t, trials t, order t, trials t, ht a, cut t, seed t, cap a t, singles t,
    size t, save a t, rounds a, room a t⟩

structure Scale (a t n p : ℕ) : Prop where
  accuracy : 5000 ≤ a
  tall : 1000*a ≤ t
  growth : (1000000*t)^500 ≤ B t
  enormous : 1000000*(big a)^2*B a ≤ t
  lo : B (400*t) ≤ n
  hi : n < B (400*(t+1))
  primeSize : B (unit t) < p
  accuracySize : 10000000*a ≤ B a

lemma Scale.t0 (H : Scale a t n p) : 10000 ≤ t := by have := H.accuracy; have := H.tall; omega
lemma Scale.tp (H : Scale a t n p) : 0 < t := by have := H.t0; omega
lemma Scale.ap (H : Scale a t n p) : 0 < a := by have := H.accuracy; omega
lemma Scale.at' (H : Scale a t n p) : a ≤ t := by have := H.tall; omega
set_option exponentiation.threshold 500 in
lemma Scale.poly (H : Scale a t n p) {x j : ℕ} (hx : x ≤ 1000000*t) (hj : j ≤ 500 := by decide) :
    U (x^j) t := (Nat.pow_le_pow_left hx _).trans
  ((Nat.pow_le_pow_right (by have := H.tp; omega) hj).trans H.growth)
lemma Scale.lin (H : Scale a t n p) {x : ℕ} (hx : x ≤ 1000000*t) : U x t :=
  by simpa only [pow_one] using H.poly (j := 1) hx
lemma Scale.nu (H : Scale a t n p) : U n (401*t) :=
  (ub _).pre H.hi.le |>.weaken (by have := H.t0; omega)
lemma Scale.lower (H : Scale a t n p) : (unit t)^2 ≤ n := by
  rw [unit, sq, ← ba, show 200*t+200*t=400*t by omega]
  exact H.lo
lemma Scale.bits (H : Scale a t n p) : t ≤ Catch.bits n ∧ Catch.bits n ≤ 401*t := by
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) H.lo
  have g : Nat.log 2 n < 400*(t+1) :=
    Nat.lt_of_not_ge fun h => H.hi.not_ge ((bm h).trans
      (Nat.pow_log_le_self _ (ne_of_gt ((bp _).trans_le H.lo))))
  unfold Catch.bits
  have := H.t0
  omega
lemma Scale.lower_bound (H : Scale a t n p) : B (unit t) < Relative.lower p (order t) := by
  apply lt_min H.primeSize
  have g : B (order t) ≤ (order t+order t).choose (order t) := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul,
        B] using ThreeReps.exp_le_central (order t)
  exact (bl (bl (by omega : 200*t < 200*t+205))).trans_le g

lemma unit_split (h : a ≤ 200*t) : B a * part t a = unit t := by
  rw [part, ← ba, Nat.add_sub_of_le h, unit]

lemma fee_mono (ha : 1 ≤ a) (ab : a ≤ b) (bt : b ≤ t) : fee b t ≤ fee a t := by
  induction b, ab using Nat.le_induction with
  | base => exact le_rfl
  | @succ b hab ih =>
    have eq : part t b = 2*part t (b+1) := by
      unfold part
      rw [show 200*t-b=1+(200*t-(b+1)) by omega, ba]; rfl
    apply le_trans _ (ih (by omega))
    unfold fee
    rw [eq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

lemma Scale.cheap (H : Scale a t n p) {l : ℕ} (al : a ≤ l) (lt : l ≤ t) :
    10*fee l t < unit t := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 10 (fee_mono H.ap al lt))
  rw [← unit_split (show a ≤ 200*t by omega), fee, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by have := H.accuracySize; have := H.ap; omega) (bp _)
end
end Green27.Referee.Dyadic
