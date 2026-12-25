/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Staircase.WordCounts
public import SpotProgram.QuietPack

@[expose] public section

/-! A square cover with a small common set of signed errors. -/
open Finset
open scoped Pointwise Classical

namespace Green27.Catch
open Half Tableaux
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
variable {p K t r : ℕ} {A V P : Finset G}

omit [Finite G] in
private lemma transfer (cov : Covers A V P r) {Q B : Finset G} {l R : ℕ}
    (inc : P ⊆ Q) (next : Covers V (B+B) Q l) (rad : r+l ≤ R) :
    Covers A (B+B) Q R := by
  intro x hx
  obtain ⟨y, hy, e⟩ := cov x hx
  obtain ⟨z, hz, d⟩ := next y hy
  refine ⟨z, hz, ?_⟩
  rw [← sub_add_sub_cancel x y z]
  exact ((e.up inc le_rfl).plus d).up Subset.rfl rad

private lemma finish (pr : (Nat.card G).minFac = p) (nus : NoUniqueSums A) (ht : 1000 ≤ t) (hk : 1 ≤ K)
    (lg : A.card < 2^t) (sub : V ⊆ A) (cov : Covers A V P r) (rp : 1 ≤ r)
    (sm : (((3*A.card+3)*r) • signed P).card < p)
    (endp : Finished A V P r K t) :
    ∃ B Q : Finset G, B.card ≤ 2*(K*t^200) ∧ Q.card ≤ P.card + 300000*(K*t^95) ∧
      Covers A (B+B) Q (rate A.card ^ 2 * r) := by
  have tp : 1 ≤ t := by omega
  have cap : 1 ≤ K*t^200 := Nat.mul_pos hk (one_le_pow₀ tp)
  have rle : r ≤ rate A.card ^ 2 * r := Nat.le_mul_of_pos_left _ (by unfold rate; positivity)
  rcases endp with small|⟨k, kp, kk, lo, hi, quiet⟩
  · have vs := small.trans (Nat.le_mul_of_pos_left _ hk)
    let B := insert (0:G) V
    refine ⟨B, P, (card_insert_le _ _).trans (by omega), by omega, ?_⟩
    intro x hx
    obtain ⟨z, hz, e⟩ := cov x hx
    have a := add_mem_add (show z ∈ B from mem_insert_of_mem hz)
        (show 0 ∈ B from mem_insert_self _ _)
    exact ⟨z, by simpa using a, e.up Subset.rfl rle⟩
  obtain ⟨Y, h⟩ := Board.of_quiet pr nus ht kp lo hi
      ((card_le_card sub).trans_lt lg) sub cov quiet sm
  have eq : length A.card r = (2*A.card+3)*r := rfl
  by_cases b : Pool P Y (length A.card r) k t
  · obtain ⟨D, B, cd, cb, next⟩ := h.cover b
    have cc := cb.trans (Nat.mul_le_mul kk (Nat.pow_le_pow_right tp (show 197 ≤ 200 by decide)))
    have dd := cd.trans (Nat.mul_le_mul_right _ kk)
    refine ⟨B, P ∪ D, by omega, (card_union_le _ _).trans (by omega), ?_⟩
    apply transfer cov subset_union_left next
    rw [eq]
    unfold rate
    nlinarith [Nat.zero_le (A.card^2*r)]
  obtain ⟨D, _, cd, next⟩ := h.basis b
  have dd : D.card ≤ 300000*(K*t^95) := by
    apply cd.trans
    rw [show 300000*t*(k*t^94)=300000*(k*t^95) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul kk (Nat.pow_le_pow_right tp (by decide)))
  refine ⟨{0}, P ∪ D, by rw [card_singleton]; omega, (card_union_le _ _).trans
    (Nat.add_le_add_left dd _), ?_⟩
  have cv : Covers V (({0}:Finset G)+{0}) (P ∪ D) (2*V.card*(8*length A.card r+1)) :=
    fun x hx => ⟨0, by simp, by rw [sub_zero]; exact next x hx⟩
  apply transfer cov subset_union_left cv
  rw [eq]
  unfold rate
  have vv := Nat.mul_le_mul_right (8*((2*A.card+3)*r)+1) (Nat.mul_le_mul_left 2 (card_le_card sub))
  nlinarith only [vv, rp, Nat.mul_le_mul_left A.card rp,
      Nat.zero_le (A.card^2*r), Nat.zero_le A.card]

def radius (n t : ℕ) := rate n ^ (t*block t+2)

/-- At every admissible scale, all points are covered. No condition on the
number of missing pair sums or on minimality is used. -/
theorem square_cover (pr : (Nat.card G).minFac = p) (nus : NoUniqueSums A) (ht : 1000 ≤ t) (hk : 1 ≤ K)
    (upper : A.card ≤ K^2*t^200) (lg : A.card < 2^t)
    (small : ∀ Q : Finset G, Q.card ≤ 4*(K*t^95) →
      (radius A.card t • signed Q).card < p) :
    ∃ B P : Finset G, B.card ≤ 2*(K*t^200) ∧ P.card ≤ 300004*(K*t^95) ∧
      Covers A (B+B) P (radius A.card t) := by
  have start : Covers A A ∅ 1 := fun x hx => ⟨x, hx, by rw [sub_self]; exact Cost.zero _ _⟩
  obtain ⟨V, va, Q, l, cq, lp, ll, cv, done⟩ := pack ht hk upper t Subset.rfl start le_rfl lg
  have cost : Q.card ≤ 4*(K*t^95) := by
    apply cq.trans
    rw [card_empty, zero_add]
    unfold block
    exact le_of_eq (by ring)
  have le : rate A.card ^ 2 * l ≤ radius A.card t := by
    unfold radius
    rw [pow_add, mul_comm]
    rw [mul_one] at ll
    exact Nat.mul_le_mul_right _ ll
  have len : (3*A.card+3)*l ≤ radius A.card t :=
    (Nat.mul_le_mul_right l (show 3*A.card+3 ≤ rate A.card ^ 2 by unfold rate; nlinarith)).trans le
  have sm := (card_le_card (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero Q) len)).trans_lt
    (small Q cost)
  obtain ⟨B, P, cb, cp, cover⟩ := finish pr nus ht hk lg va cv lp sm done
  refine ⟨B, P, cb, by omega, ?_⟩
  intro x hx
  obtain ⟨z, hz, e⟩ := cover x hx
  exact ⟨z, hz, e.up Subset.rfl le⟩

end
end Green27.Catch
