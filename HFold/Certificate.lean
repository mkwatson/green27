/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Relative

/-! A finite bound from a two-alphabet cover. Its right side uses only
integer parameters, sizes, and the multiset of radices. -/
@[expose] public section

namespace Green27.Mixed
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def ways (b t : ℕ) := (2*b+1+t).choose t

lemma ways_bound {b : ℕ} (V : Finset G) (le : V.card ≤ b) (t : ℕ) :
    (t • signed V).card ≤ ways b t := by
  have := Color.signed_card V
  have := card_erase_add_one (Color.signed_zero V)
  exact (card_nsmul_le_choose _ _).trans (Nat.choose_le_choose _ (by omega))

/-- V contains the free names. W supplies the signed alphabet.
R consists of exceptional roots. P records errors of radius L. -/
structure Data (G : Type*) where
  V : Finset G
  W : Finset G
  R : Finset G
  P : Finset G
  radix : G → ℕ
  d : ℕ
  L : ℕ
  k : ℕ
  j : ℕ
  r : ℕ
  q : ℕ

namespace Data
variable (C : Data G)

structure Valid (A : Finset G) : Prop where
  covers : A ⊆ C.V + (signed C.W + C.L • signed C.P)
  zero : 0 ∈ C.W
  root : 0 ∈ C.R
  lo : ∀ x, 0 < C.radix x
  hi : ∀ x, C.radix x ≤ 6
  depth : 0 < C.d
  move : ∀ x ∈ C.W \ C.R, ∃ y, y ≠ x ∧ Links C.radix C.W C.P C.L x y
  far : ∀ x ∈ C.W \ C.R, ∀ a ∈ C.W, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6^C.d →
    ¬ Half.Cost C.P (2*(6^C.d*7^C.d*C.L)) (j • (x-a))
  order : 0 < C.k
  width : 0 < C.r
  size : C.V.card ≤ C.r^2
  contraction : 9^C.j*C.V.card ≤ 16^C.j*C.q

def length := (C.k+C.k)*10^C.j
def total := C.length+6*C.W.card+C.length
def roots := (2*C.W.card+C.d*(C.R.card+2))/C.d
def pins := C.j*(2048*C.r)+C.q

def bound := (∏ a ∈ C.W, C.radix a) * ways C.roots C.total *
  ways C.P.card (C.total*7^C.d*C.L) * ways C.P.card (C.length*C.L) *
  ways C.pins C.length

theorem count [Finite G] {A : Finset G} (ne : A.Nonempty) (nus : NoUniqueSums A)
    (v : C.Valid A) :
    Relative.lower (Nat.card G).minFac C.k ≤ C.bound := by
  have z : 0 ∈ signed C.W + C.L • signed C.P := by
    simpa using add_mem_add (Color.signed_zero C.W) (Half.Cost.zero C.P C.L)
  have sym : -(signed C.W + C.L • signed C.P) = signed C.W + C.L • signed C.P := by
    rw [neg_add, ← neg_nsmul, Color.symm, Color.symm]
  obtain ⟨D, cD, lower⟩ := Relative.compress ne nus v.order
      v.width z sym v.covers v.size v.contraction
  obtain ⟨B, cB, h⟩ := signed_growth v.zero v.root v.lo v.hi v.depth v.move v.far
  have cb : B.card ≤ C.roots := (Nat.le_div_iff_mul_le v.depth).mpr (by rwa [mul_comm])
  have hm : (C.length • signed C.W).card ≤
      (∏ a ∈ C.W, C.radix a) * ways C.roots C.total * ways C.P.card (C.total*7^C.d*C.L) :=
    (h C.length).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (ways_bound B cb _)) (ways_bound C.P le_rfl _))
  rw [nsmul_add, nsmul_add, ← mul_nsmul] at lower
  apply lower.trans
  apply card_add_le.trans
  apply Nat.mul_le_mul _ (ways_bound D cD _)
  apply card_add_le.trans
  apply Nat.mul_le_mul hm
  rw [mul_comm C.L]
  exact ways_bound C.P le_rfl _

def Efficient (ε : ℝ) (n : ℕ) :=
  C.bound < (C.k+C.k).choose C.k ∧
  log C.bound ≤ (1+ε)*√(2*(n:ℝ))*log 3

theorem lower [Finite G] {p : ℕ} {A : Finset G} (hp : (Nat.card G).minFac = p)
    (ne : A.Nonempty) (nus : NoUniqueSums A) (B : Data G)
    (v : B.Valid A) {ε : ℝ} (hε : 0 < ε) (small : B.Efficient ε A.card) :
    (1/2-ε)*(log p/log 3)^2 ≤ (A.card:ℝ) := by
  have le := B.count ne nus v
  rw [hp, Relative.lower] at le
  have top : p ≤ B.bound := (min_le_iff.mp le).resolve_right (not_le.mpr small.1)
  have hlog := (log_le_log (Nat.cast_pos.mpr (show 0 < p by rw [← hp]; exact Nat.minFac_pos _)) (Nat.cast_le.mpr top)).trans small.2
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have hsq := pow_le_pow_left₀ (div_nonneg (log_natCast_nonneg _) h3.le)
    ((div_le_iff₀ h3).mpr hlog) 2
  rw [mul_pow, sq_sqrt (by positivity)] at hsq
  by_cases val : 0 ≤ 1/2-ε
  · apply (mul_le_mul_of_nonneg_left hsq val).trans
    have hv : (1/2-ε)*(1+ε)^2*2 ≤ 1 := by
      nlinarith only [sq_nonneg ε, show 0 ≤ ε^3 by positivity]
    linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) A.card)]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge val) (sq_nonneg _)).trans (by positivity)

end Data

private lemma log_ratio : 3*log 2 ≤ 2*log 3 := by
  have h := log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 ≤ 3^2)
  rw [log_pow, log_pow] at h
  norm_num at h
  exact h

/-- The degree and doubled-letter counts pay for the mixed radices. -/
theorem radix_cost {b d : ℝ} (hb : 0 ≤ b) (h : b ≤ d) :
    (d+b)*log 2 ≤ √(d*(d+b))*log 3 ∧
    d*log 2+b*log 3 ≤ √(d^2+2*d*b)*log 3 := by
  have hd := hb.trans h
  have ha : 0 ≤ log 3 := log_nonneg (by norm_num)
  constructor
  · calc
      _ ≤ ((d+b)*(2/3))*log 3 := by
        linarith only [mul_le_mul_of_nonneg_left log_ratio (add_nonneg hd hb)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by
        nlinarith only [mul_nonneg (add_nonneg hd hb) (sub_nonneg.mpr h),
          mul_nonneg hd (add_nonneg hd hb)])) ha
  calc
    _ ≤ (d*(2/3)+b)*log 3 := by linarith only [mul_le_mul_of_nonneg_left log_ratio hd]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr h), mul_nonneg hd (sub_nonneg.mpr h),
        sq_nonneg d])) ha

end
end Green27.Mixed
