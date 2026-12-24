/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.CoverCycles

/-! An alternative representation changing the two projected sums. -/
@[expose] public section

namespace Green27.Cover
open Finset Half Tableaux
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {p r : ℕ} {V P A : Finset G} {x y : G}

def fibre (A P : Finset G) (r : ℕ) (x : G) := A.filter fun u => Cost P r (u-x)
def occupied (A P : Finset G) (r : ℕ) (x : G) := (fibre A P r x).Nonempty

lemma present (hx : x ∈ A) : occupied A P r x :=
  ⟨x, mem_filter.mpr ⟨hx, by rw [sub_self]; exact Cost.zero _ _⟩⟩

def Exchanges (A V P : Finset G) (r : ℕ) :=
  ∀ s t, occupied A P r s → occupied A P r t →
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, ∃ e ∈ V,
    Cost P (4*r) (s+t-(a+b+(c+e))) ∧
    occupied A P r (a+b) ∧ occupied A P r (c+e) ∧
    ¬ ((a+b=s ∧ c+e=t) ∨ (a+b=t ∧ c+e=s))

private lemma orbit {A P : Finset (ZMod p)} (pr : p.Prime) (x y : ZMod p)
    (nx : occupied A P r x) (ny : occupied A P r y)
    (closed : Hankel.Closed (fibre A P r x) (fibre A P r y)) :
    p ≤ (((1+A.card)*r) • signed P).card := by
  have : Fact p.Prime := ⟨pr⟩
  have sz : (1 • fibre A P r x).card < (1+A.card).choose 1 := by
    rw [one_nsmul, Nat.choose_one_right]
    have le : (fibre A P r x).card ≤ A.card := card_filter_le _ _
    omega
  have b := Hankel.orbit_order nx ny closed (by decide : 0 < 1) sz
  rw [Nat.card_zmod, pr.minFac_eq, one_nsmul] at b
  have cv : Covers (fibre A P r y) {y} P r :=
    fun u hu => ⟨_, mem_singleton_self _, (mem_filter.mp hu).2⟩
  apply b.trans
  apply card_le_card_of_injOn (fun u => u-(x+A.card • y))
  · rintro u hu
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.mp hu
    obtain ⟨z, hz, h⟩ := project cv hv
    have ze : z=A.card • y := by simpa using hz
    subst z
    change a+v-(x+A.card • y) ∈ ((1+A.card)*r) • signed P
    rw [add_mul, one_mul, add_sub_add_comm]
    exact Cost.plus (mem_filter.mp ha).2 h
  intro _ _ _ _ e
  exact sub_left_inj.mp e

lemma sum_exit {A V P : Finset (ZMod p)} (pr : p.Prime)
    (nus : NoUniqueSums A) (h : Covers A V P r)
    (small : (((1+A.card)*r) • signed P).card < p) :
    ∀ s t, occupied A P r s → occupied A P r t →
    ∃ z ∈ V, ∃ w ∈ V, Cost P (4*r) (s+t-(z+w)) ∧
      occupied A P r z ∧ occupied A P r w ∧ ¬ ((z=s ∧ w=t) ∨ (z=t ∧ w=s)) := by
  intro s t ns nt
  have out : HasExit A (fibre A P r s) (fibre A P r t) := by
    by_contra no
    apply small.not_ge (orbit pr s t ns nt _)
    intro x hx y hy
    obtain ⟨u, hu, v, hv, e, ne⟩ := nus x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have inside := Classical.byContradiction fun hn => no ⟨x, hx, y, hy, u, hu, v, hv, e, hn⟩
    rcases inside with ⟨su, tv⟩|⟨sv, tu⟩
    · exact ⟨u, su, v, tv, e, fun z => ne (.inl ⟨z, add_left_cancel (by rwa [← z] at e)⟩)⟩
    have e' := e.trans (add_comm _ _)
    exact ⟨v, sv, u, tu, e', fun z => ne (.inr ⟨z, add_left_cancel (by rwa [← z] at e')⟩)⟩
  obtain ⟨x, hx, y, hy, u, hu, v, hv, e, no⟩ := out
  obtain ⟨z, hz, eu⟩ := h u hu
  obtain ⟨w, hw, ev⟩ := h v hv
  have bu : u ∈ fibre A P r z := mem_filter.mpr ⟨hu, eu⟩
  have bv : v ∈ fibre A P r w := mem_filter.mpr ⟨hv, ev⟩
  refine ⟨z, hz, w, hw, ?_, ⟨u, bu⟩, ⟨v, bv⟩, ?_⟩
  · have eq : s+t-(z+w) = (u-z+(v-w))-(x-s+(y-t)) := by
      rw [← add_sub_add_comm u, ← add_sub_add_comm x, e]; abel
    rw [eq, show 4*r=r+r+(r+r) by omega]
    exact (eu.plus ev).minus (Cost.plus (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
  · exact no (.inl ⟨bu, bv⟩)
  · exact no (.inr ⟨bv, bu⟩)

lemma exchanges {A V P : Finset (ZMod p)} (pr : p.Prime)
    (nus : NoUniqueSums A) (h : Covers A (V+V) P r)
    (small : (((1+A.card)*r) • signed P).card < p) : Exchanges A V P r := by
  intro s t ns nt
  obtain ⟨u, hu, v, hv, e, f⟩ := sum_exit pr nus h small _ _ ns nt
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hv
  exact ⟨a, ha, b, hb, c, hc, d, hd, e, f⟩

end
end Green27.Cover
