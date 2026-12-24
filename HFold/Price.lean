/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Assign
public import HFold.Setup

@[expose] public section

/-! A uniform upper bound on the digit product for both kinds of cover. -/
namespace Green27.Referee
open Finset Half Cover Slots Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N T W S U R : Finset G} {m e r t k d : ℕ} {rad : G → ℕ}

def overhead (V Y : Finset G) (m k : ℕ) :=
  width m + (V \ Y).card + (loss m+k)
def allowance (A Y : Finset G) (m : ℕ) :=
  2*A.card + Y.card*width m +
    (Y.card*(misses m+threshold m) + Y.card*(misses m+threshold m)) +
    2*(Y.card*threshold m)

def price (A V Y : Finset G) (m k : ℕ) :=
  (√(allowance A Y m : ℝ)+(overhead V Y m k : ℝ))*Real.log 3

omit [AddCommGroup G] [DecidableEq G] in
lemma ample (i : loss m < I.card) (n : loss m < N.card) : abundant I N m := by
  let v := misses m+(2*m+1)*threshold m
  have big : 2*(v+threshold m) ≤ loss m := by
    unfold loss budget cost v
    rw [add_mul (threshold m) (threshold m), mul_comm (threshold m) (2*m+1)]
    omega
  have u := Nat.mul_lt_mul_of_pos_left (big.trans_lt n) (Nat.zero_lt_of_lt i)
  have w := Nat.mul_lt_mul_of_pos_left (big.trans_lt i) (Nat.zero_lt_of_lt n)
  change I.card*v+N.card*v+I.card*threshold m < I.card*N.card
  nlinarith only [u, w, Nat.zero_le (N.card*threshold m)]

lemma Tests.ceiling (H : Tests A V Y P D Q B e r m) :
    (graph A P Y e).card ≤ allowance A Y m :=
  H.upper.trans (by unfold allowance; omega)

omit [AddCommGroup G] in
lemma prod_modes {E : Finset G} (sub : E ⊆ W) (c : ℕ) :
    (∏ x ∈ W, modes E c x) = 2^W.card*c^E.card := by
  have eq (x : G) : modes E c x = 2*(if x ∈ E then c else 1) := by
    unfold modes; split <;> simp_all
  simp only [eq, prod_mul_distrib, prod_const]
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, prod_const]

omit [AddCommGroup G] in
lemma log_modes {E : Finset G} (sub : E ⊆ W) {c : ℕ} (pos : 0 < c) :
    log (∏ x ∈ W, modes E c x : ℕ) = W.card * log 2 + E.card * log c := by
  rw [prod_modes sub, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity), log_pow, log_pow]

lemma Tests.allocate (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (row : Rows A (V+V) P e r) (cv : Covers A (V+V) P e)
    (ne : Y.Nonempty) (deg : ∀ a ∈ Y, loss m < (neighbors A P Y e a).card)
    (far : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬Cost B (outer r) (2 • (u-v))) (k : ℕ) :
    ∃ W R : Finset G, ∃ rad : G → ℕ, Assignment A V Y B W R rad (outer r) ∧
      R.card ≤ overhead V Y m k + Y.card*threshold m/(k+1) ∧
      log (∏ x ∈ W, rad x : ℕ) ≤ price A V Y m k := by
  have big (a) (ha : a ∈ Y) : 2*misses m < (neighbors A P Y e a).card :=
    lt_of_le_of_lt (by unfold loss budget cost; omega) (deg a ha)
  obtain ⟨I, N, C⟩ := H.cut ex ne big
  have ny := card_le_card C.side
  have iy := card_le_card C.inside
  have dn : loss m < N.card := by
    obtain ⟨a, ha, eq⟩ := C.active
    rw [eq]
    exact deg _ ha
  have p3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  by_cases few : I.card ≤ loss m+k
  · refine ⟨V, V \ Y, fun _ => 3, H.dense_assign ex C cv,
      by apply le_trans _ (Nat.le_add_right _ _); unfold overhead; omega, ?_⟩
    have bound : V.card ≤ N.card + overhead V Y m k := by
      have := C.size
      have := card_sdiff_add_card_eq_card (C.inside.trans H.good)
      unfold overhead
      omega
    have nd : N.card^2 ≤ allowance A Y m := by
      simpa [sq] using (C.charge4 (Nat.zero_le _)).trans H.ceiling
    have sd : (N.card:ℝ) ≤ √(allowance A Y m : ℝ) :=
      le_sqrt_of_sq_le (by exact_mod_cast nd)
    rw [prod_const, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    apply mul_le_mul_of_nonneg_right _ p3
    exact (show (V.card:ℝ) ≤ ↑N.card + ↑(overhead V Y m k) by exact_mod_cast bound).trans
      (by gcongr)
  have hi := lt_of_not_ge few
  obtain ⟨W, _, c, eo, ow, asgn, cw, co, en, charge⟩ :=
    H.assign ex row C (ample ((Nat.le_add_right _ _).trans_lt hi) dn) hi far
  have size : W.card ≤ N.card+overhead V Y m k := by unfold overhead; omega
  refine ⟨W, _, _, asgn, ?_, ?_⟩
  · have on : core A P I N e k ⊆ N := filter_subset _ _
    have mis : (N \ core A P I N e k).card ≤ Y.card*threshold m/(k+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (co.trans (Nat.mul_le_mul_right _ iy))
    rw [card_sdiff_of_subset on] at mis
    rw [card_sdiff_of_subset ow]
    omega
  let E := Referee.heavy A V P B I N e r k
  have er : (E.card:ℝ) ≤ (N.card:ℝ) := by exact_mod_cast en
  have cost := Mixed.radix_cost (Nat.cast_nonneg E.card) er
  have costW : (W.card:ℝ)*log 2 ≤ N.card*log 2 + (overhead V Y m k:ℝ)*log 3 := by
    have b : (W.card:ℝ) ≤ N.card + (overhead V Y m k:ℝ) := by exact_mod_cast size
    apply le_trans (mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num) (by norm_num)) (Nat.cast_nonneg _))
  unfold price
  rw [add_mul]
  rcases charge with ⟨rfl, le⟩|⟨rfl, le⟩
  · rw [log_modes (eo.trans ow) (by decide)]
    have b : (N.card:ℝ)*(N.card+(E.card:ℝ)) ≤ (allowance A Y m:ℝ) := by
      exact_mod_cast le.trans H.ceiling
    have h := cost.1.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt b) p3)
    push_cast
    change (W.card:ℝ)*log 2 + (E.card:ℝ)*log 2 ≤ _
    linarith only [h, costW]
  rw [log_modes (eo.trans ow) (by decide)]
  have b : N.card^2+2*N.card*E.card ≤ allowance A Y m := by
    apply le.trans
    unfold allowance
    exact Nat.add_le_add (Nat.add_le_add H.upper
      (Nat.add_le_add (Nat.mul_le_mul_right _ ny) (Nat.mul_le_mul_right _ ny)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ iy))
  have bn : (N.card:ℝ)^2+2*N.card*(E.card:ℝ) ≤ (allowance A Y m:ℝ) := by exact_mod_cast b
  have h := cost.2.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt bn) p3)
  push_cast
  change (W.card:ℝ)*log 2 + (E.card:ℝ)*log 3 ≤ _
  linarith only [h, costW]

end
end Green27.Referee
