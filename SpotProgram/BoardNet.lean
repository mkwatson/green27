/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.TwoRows

/-! Build projected rows with the second output genuinely changed. -/
@[expose] public section

namespace Green27.Catch
open Finset Half Tableaux
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
variable {p r k t : ℕ} {A V P : Finset G}

def length (n r : ℕ) := Net.reach n * r

lemma Board.of_quiet (pr : (Nat.card G).minFac = p) (nus : NoUniqueSums A)
    (ht : 1000 ≤ t) (hk : 1 ≤ k) (lower : 2*(k^2*t^199) ≤ V.card)
    (size : V.card ≤ k^2*t^200) (lg : V.card < 2^t)
    (sub : V ⊆ A) (cov : Covers A V P r) (st : Quiet V P (length A.card r) k t)
    (small : (((3*A.card+3)*r) • signed P).card < p) :
    ∃ Y, Board V P Y (length A.card r) k t := by
  let _ := Fintype.ofFinite G
  let E := r • signed P
  have h0 : 0 ∈ E := Cost.zero _ _
  have hn : -E = E := by unfold E; rw [← neg_nsmul, Color.symm]
  apply clean ht hk lower size lg st
  intro x hx y hy
  obtain ⟨l, hl, close⟩ := Net.closed h0 (sub hx)
  let U := Net.ball A E x l
  let W := Net.ball A E y 1
  have ex : HasExit A U W := by
    by_contra no
    have cl : Hankel.Closed U W := by
      intro a ha b hb
      obtain ⟨c, hc, d, hd, e, ne⟩ := nus a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      have inside := Classical.byContradiction fun h => no ⟨a, ha, b, hb, c, hc, d, hd, e, h⟩
      rcases inside with ⟨cu, dw⟩|⟨du, cw⟩
      · exact ⟨c, cu, d, dw, e, fun z => ne (.inl ⟨z, add_left_cancel (by rwa [← z] at e)⟩)⟩
      have e' := e.trans (add_comm _ _)
      exact ⟨d, du, c, cw, e', fun z => ne (.inr ⟨z, add_left_cancel (by rwa [← z] at e')⟩)⟩
    have cu : U.card ≤ A.card := card_filter_le _ _
    have sz : (1 • U).card < (1+A.card).choose 1 := by rw [one_nsmul, Nat.choose_one_right]; omega
    have b := Hankel.orbit_order (show U.Nonempty from ⟨_, Net.center h0 (sub hx) _⟩)
      (show W.Nonempty from ⟨_, Net.center h0 (sub hy) _⟩) cl (by decide : 0 < 1) sz
    rw [pr, one_nsmul] at b
    have cv : Covers W {y} P r := by
      intro u hu
      refine ⟨y, mem_singleton_self _, ?_⟩
      simpa only [one_nsmul, E, Cost] using (mem_filter.mp hu).2
    apply small.not_ge
    apply b.trans
    apply card_le_card_of_injOn (fun u => u-(x+A.card • y))
    · intro u hu
      obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.mp hu
      obtain ⟨z, hz, h⟩ := project cv hv
      have ze : z=A.card • y := by simpa using hz
      subst z
      have ea : Cost P (l*r) (a-x) := by
        unfold Cost
        rw [mul_smul]
        exact (mem_filter.mp ha).2
      change Cost P ((3*A.card+3)*r) (a+v-(x+A.card • y))
      rw [add_sub_add_comm]
      have le : l*r + A.card*r ≤ (3*A.card+3)*r := by
        rw [← add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      exact (ea.plus h).up Subset.rfl le
    exact fun _ _ _ _ e => sub_left_inj.mp e
  obtain ⟨a, ha, b, hb, na, nb, e⟩ := Net.row h0 hn cov hl close ex
  have cost : Cost P (length A.card r) (x+y-(a+b)) := by
    unfold Cost length
    rw [mul_smul]
    exact e
  exact ⟨a, b, ha, hb, na, nb, cost.up Subset.rfl⟩

end
end Green27.Catch
