/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Absorb
public import HFold.PairCover

@[expose] public section

/-! One common iteration handles the packing of test names and the
absorption of the leftover single names. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A Z W S T P Q U X V : Finset G} {m r e q n j c d b k : ℕ}

def level (n e : ℕ) := (Net.reach n+4)*(e+1)
def rate (n : ℕ) := 1000*(Net.reach n+4)

lemma levels (n e : ℕ) :
    Net.reach n*e+3*e ≤ level n e ∧ 4*e ≤ level n e ∧
    e+2*outer (level n e)+1 ≤ rate n*(e+1) := by
  unfold level outer rate
  simp only [mul_assoc, mul_add, add_mul, mul_one]
  omega

def Stage (S P : Finset G) (e n m j : ℕ) (X Q : Finset G) (r : ℕ) :=
  X ⊆ S ∧ P ⊆ Q ∧ e ≤ r ∧ Q.card ≤ P.card+j*m ∧ r+1 ≤ rate n^j*(e+1)

lemma iterate {done' : Prop} (A U S P : Finset G) (e m j b : ℕ)
    (cv : Covers A (U ∪ S) P e) (shrink : 7^j*S.card ≤ 8^j*b)
    (stop : ∀ X Q r, Stage S P e A.card m j X Q r → Covers A (U ∪ X) Q r → X.card ≤ b → done')
    (step : ∀ X Q r, Stage S P e A.card m j X Q r → Covers A (U ∪ X) Q r → b < X.card →
      done' ∨ ∃ T ⊆ X, ∃ B : Finset G, Q ⊆ B ∧ B.card ≤ Q.card + m ∧
        8*T.card ≤ 7*X.card ∧ Covers A (U ∪ T) B (r+2*outer (level A.card r))) :
    done' := by
  have go (l : ℕ) (hl : l ≤ j) (X Q : Finset G) (r : ℕ)
      (st : Stage S P e A.card m (j-l) X Q r) (cover : Covers A (U ∪ X) Q r)
      (bound : 7^l*X.card ≤ 8^l*b) : done' := by
    induction l generalizing X Q r with
    | zero =>
      simp only [pow_zero, one_mul] at bound
      exact stop X Q r st cover bound
    | succ l ih =>
      obtain ⟨xs, pq, le, num, rad⟩ := st
      have up : Stage S P e A.card m j X Q r := ⟨xs, pq, le, num.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _),
        rad.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
            (by unfold rate; omega) (Nat.sub_le _ _)))⟩
      by_cases small : X.card ≤ b
      · exact stop _ _ _ up cover small
      rcases step _ _ _ up cover (lt_of_not_ge small) with f|⟨T, tx, B, qb, sz, cut, next⟩
      · exact f
      apply ih (by omega) T B _ _ next
      · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
        rw [pow_succ, pow_succ] at bound
        have h := Nat.mul_le_mul_left (7^l) cut
        nlinarith only [bound, h]
      rw [Stage, show j-l=j-(l+1)+1 by omega, add_mul, one_mul, pow_succ']
      refine ⟨tx.trans xs, pq.trans qb, by omega, by omega, ?_⟩
      rw [mul_assoc]
      exact (levels _ _).2.2.trans (Nat.mul_le_mul_left _ rad)
  exact go j le_rfl S P e ⟨Subset.rfl, Subset.rfl, le_rfl, by simp, by simp⟩ cv shrink

def Safe (A P : Finset G) (r k : ℕ) [Finite G] :=
  ((k+k) • ((2*A.card+1) • (r • signed P))).card < Relative.lower (Nat.card G).minFac k

/-- A finite absorption theorem. Every intermediate projection is justified
by a cardinality inequality, also when the singles have shrunk. -/
theorem absorb_all [Finite G] (nus : NoUniqueSums A) (sa : S ⊆ A)
    (cv : Covers A ((W+Z) ∪ S) P e) (z : 0 ∈ W) (wz : W ⊆ Z)
    (hc : (Z ∪ S).card ≤ c*d) (pc : 0 < c) (pd : 0 < d)
    (hq : (S - 4 • (Z ∪ S)).card*d^5 < 4^q)
    (shrink : 7^j*S.card ≤ 8^j*b) (lb : 2*freeCount (5*d^5) ≤ b) (hk : 0 < k)
    (safe : ∀ Q : Finset G, Q.card ≤ P.card+j*(5*(q*(4*c))) → ∀ r, r+1 ≤ rate A.card^j*(e+1) →
      Safe A Q r k) :
    ∃ U ⊆ S, U.card ≤ b ∧ ∃ Q : Finset G, ∃ r : ℕ,
      Stage S P e A.card (5*(q*(4*c))) j U Q r ∧ Covers A (W+(Z ∪ U)) Q r := by
  apply iterate A (W+Z) S P e (5*(q*(4*c))) j b cv shrink
  · intro X Q r st f sz
    refine ⟨X, st.1, sz, Q, r, st, fun a ha => ?_⟩
    obtain ⟨y, hy, h⟩ := f a ha
    refine ⟨y, ?_, h⟩
    rcases mem_union.mp hy with y|y
    · exact add_subset_add Subset.rfl subset_union_left y
    simpa using add_mem_add z (mem_union_right Z y)
  intro X Q r st f sz
  have sub : Z ∪ X ⊆ Z ∪ S := union_subset_union Subset.rfl st.1
  have cnt := card_le_card (sub_subset_sub st.1 (nsmul_subset_nsmul_left (n := 4) sub))
  obtain ⟨D, ds, h⟩ := matching (Z ∪ X) X Q (level A.card r) (mem_union_left _ (wz z))
    ((card_le_card sub).trans hc) pc pd ((Nat.mul_le_mul_right _ cnt).trans_lt hq)
  have row := rows nus f hk ((Nat.le_add_right _ _).trans (levels _ _).1)
    (safe Q st.2.2.2.1 r st.2.2.2.2)
  obtain ⟨T, tx, s, cov⟩ := shrink_singles f z wz
      (show Q ⊆ Q ∪ D from subset_union_left) (st.1.trans sa)
    row h (lb.trans sz.le) le_rfl
  exact .inr ⟨T, tx, Q ∪ D, subset_union_left, (card_union_le _ _).trans
    (Nat.add_le_add_left ds _), s, cov⟩

end
end Green27.Referee
