/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.BoardNet

/-! Group the reductions into phases in which the centre count halves. -/
@[expose] public section

namespace Green27.Catch
open Finset Half Tableaux
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V S P : Finset G} {r t K q : ℕ}

def Finished (A S P : Finset G) (r K t : ℕ) :=
  S.card ≤ t^200 ∨ ∃ k, 1 ≤ k ∧ k ≤ K ∧ 2*(k^2*t^199) ≤ S.card ∧
    S.card ≤ k^2*t^200 ∧ Quiet S P (length A.card r) k t

omit [AddCommGroup G] [DecidableEq G] in
private lemma scale (ht : 1000 ≤ t) (high : S.card ≤ K^2*t^200) (low : t^200 < S.card) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧ 2*(k^2*t^199) ≤ S.card ∧ S.card ≤ k^2*t^200 := by
  have ex : ∃ k, S.card ≤ k^2*t^200 := ⟨K, high⟩
  let k := Nat.find ex
  have a : S.card ≤ k^2*t^200 := Nat.find_spec ex
  have b : k ≤ K := Nat.find_min' ex high
  have lo : 1 < k := by
    by_contra! h
    have cap := a.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
    simp at cap
    omega
  have small : (k-1)^2*t^200 < S.card :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  refine ⟨k, by omega, b, le_trans ?_ small.le, a⟩
  have e : k^2 ≤ 4*(k-1)^2 :=
    (Nat.pow_le_pow_left (by omega : k ≤ 2*(k-1)) 2).trans_eq (by ring)
  calc
    _ ≤ 2*(4*(k-1)^2*t^199) := by gcongr
    _ = (k-1)^2*(8*t^199) := by ring
    _ ≤ (k-1)^2*(t*t^199) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

def rate (n : ℕ) := 200*(n+1)
def block (t : ℕ) := 2*t^2

private lemma phase (ht : 1000 ≤ t) (hk : 1 ≤ K) (upper : A.card ≤ K^2*t^200)
    (j : ℕ) (sub : S ⊆ A) (cov : Covers A S P r) (rp : 1 ≤ r) :
    ∃ V ⊆ S, ∃ Q : Finset G, ∃ l, Q.card ≤ P.card+j*(2*(K*t^92)) ∧ 1 ≤ l ∧
      l ≤ rate A.card ^ j * r ∧ Covers A V Q l ∧
      (Finished A V Q l K t ∨ (block t+j)*V.card ≤ block t*S.card) := by
  have tp : 1 ≤ t := by omega
  induction j generalizing S P r with
  | zero => exact ⟨S, Subset.rfl, P, r, by simp, rp, by simp, cov, .inr (by simp)⟩
  | succ j ih =>
    by_cases stop : Finished A S P r K t
    · have a : 1 ≤ rate A.card := by unfold rate; omega
      exact ⟨S, Subset.rfl, P, r, by omega, rp, Nat.le_mul_of_pos_left _
          (one_le_pow₀ a), cov, .inl stop⟩
    obtain ⟨k, kp, kk, lo, hi⟩ := scale ht ((card_le_card sub).trans upper)
      (lt_of_not_ge fun h => stop (.inl h))
    have notquiet : ¬Quiet S P (length A.card r) k t :=
      fun h => stop (.inr ⟨k, kp, kk, lo, hi, h⟩)
    unfold Quiet at notquiet
    push Not at notquiet
    obtain ⟨D, cd, drop⟩ := notquiet
    let b := 12*length A.card r+10
    obtain ⟨U, us, le, next⟩ := step S (P ∪ D) b 0
    let M := insert 0 (P ∪ D)
    have cm : M.card ≤ P.card + 2*(K*t^92) := by
      have a : 1 ≤ K*t^92 := Nat.mul_pos hk (one_le_pow₀ tp)
      have c := cd.trans (Nat.mul_le_mul_right (t^92) kk)
      exact (card_insert_le _ _).trans ((Nat.add_le_add_right
          (card_union_le _ _) _).trans (by omega))
    have cv : Covers A U M (rate A.card * r) := by
      intro x hx
      obtain ⟨s, hs, cs⟩ := cov x hx
      obtain ⟨u, hu, cu⟩ := next s hs
      refine ⟨u, hu, ?_⟩
      have inc : P ⊆ M := subset_union_left.trans (subset_insert _ _)
      rw [← sub_add_sub_cancel x s u]
      refine ((cs.up inc le_rfl).plus cu).up Subset.rfl ?_
      unfold rate b length Net.reach
      nlinarith
    have cut : block t*U.card+S.card ≤ block t*S.card := by
      have d : 2*U.card + k^2*t^198 ≤ 2*S.card :=
        (Nat.add_le_add_left drop.le _).trans le
      have e := Nat.mul_le_mul_left (t^2) d
      rw [mul_add, show t^2*(k^2*t^198)=k^2*t^200 by ring] at e
      unfold block
      linarith only [e, hi]
    obtain ⟨V, vu, Q, l, cq, lp, ll, cover, done⟩ := ih (us.trans sub) cv
        (by unfold rate; exact Nat.mul_pos (by omega) rp)
    refine ⟨V, vu.trans us, Q, l, ?_, lp, ?_, cover, ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [pow_succ, mul_assoc]; exact ll
    rcases done with ok|bound
    · exact .inl ok
    right
    have vv := card_le_card (vu.trans us)
    rw [← Nat.add_assoc, add_mul, one_mul]
    omega

theorem pack (ht : 1000 ≤ t) (hk : 1 ≤ K) (upper : A.card ≤ K^2*t^200)
    (q : ℕ) (sub : S ⊆ A) (cov : Covers A S P r) (rp : 1 ≤ r) (lg : S.card < 2^q) :
    ∃ V ⊆ S, ∃ Q : Finset G, ∃ l, Q.card ≤ P.card+q*block t*(2*(K*t^92)) ∧ 1 ≤ l ∧
      l ≤ rate A.card ^ (q*block t) * r ∧ Covers A V Q l ∧ Finished A V Q l K t := by
  induction q generalizing S P r with
  | zero =>
    refine ⟨S, Subset.rfl, P, r, by simp, rp, by simp, cov, .inl ?_⟩
    rw [pow_zero] at lg
    omega
  | succ q ih =>
    obtain ⟨U, us, M, b, cm, bp, bm, cv, done⟩ := phase ht hk upper (block t) sub cov rp
    rw [Nat.succ_mul, add_mul, pow_add, mul_assoc (rate A.card ^ _)]
    rcases done with ok|cut
    · refine ⟨U, us, M, b, by omega, bp, ?_, cv, ok⟩
      apply bm.trans
      exact Nat.le_mul_of_pos_left _ (by unfold rate; positivity)
    have half : 2*U.card ≤ S.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < block t by
        unfold block
        exact Nat.mul_pos (by decide) (pow_pos (by omega) _))
      exact le_trans (by ring_nf; exact le_rfl) cut
    rw [pow_succ] at lg
    obtain ⟨V, vu, Q, l, cq, lp, ll, cl, ok⟩ := ih (us.trans sub) cv bp (by omega)
    exact ⟨V, vu.trans us, Q, l, by omega, lp, ll.trans (Nat.mul_le_mul_left _ bm), cl, ok⟩

end
end Green27.Catch
