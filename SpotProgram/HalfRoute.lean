/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfPack

/-! Projecting sumsets onto a cover. -/
@[expose] public section

namespace Green27.Half
open Finset
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {C D P S V : Finset G} {x : G} {k n r : ℕ}

def Covers (C V P : Finset G) (r : ℕ) : Prop :=
  ∀ x ∈ C, ∃ a ∈ V, Cost P r (x-a)

theorem project (h : Covers D V P r) (hx : x ∈ n • D) :
    ∃ a ∈ n • V, Cost P (n*r) (x-a) := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul, mem_zero] at hx
    subst x
    exact ⟨0, by simp, by rw [sub_self]; exact Cost.zero _ _⟩
  | succ n ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨u, hu, y, hy, rfl⟩ := mem_add.mp hx
    obtain ⟨a, ha, he⟩ := ih hu
    obtain ⟨b, hb, hb'⟩ := h _ hy
    refine ⟨a+b, add_mem_add ha hb, ?_⟩
    rw [Nat.succ_mul, show u+y-(a+b) = u-a+(y-b) by abel]
    exact he.plus hb'

lemma outsider (hx : x ∈ n • D) (hn : x ∉ n • C) :
    ∃ z ∈ D, z ∉ C ∧ ∃ w ∈ (n-1) • D, x = z+w := by
  induction n generalizing x with
  | zero => exact False.elim (hn (by simpa using hx))
  | succ n ih =>
    rw [succ_nsmul] at hx hn
    obtain ⟨u, hu, y, hy, rfl⟩ := mem_add.mp hx
    by_cases hc : y ∈ C
    case neg => exact ⟨y, hy, hc, u, hu, add_comm _ _⟩
    have hnot : u ∉ n • C := fun h => hn (add_mem_add h hc)
    have hpos : 1 ≤ n := by
      by_contra! e
      rw [show n = 0 by omega] at hu hnot
      exact hnot (by simpa using hu)
    obtain ⟨z, hz, nz, w, hw, rfl⟩ := ih hu hnot
    have h := add_mem_add hw hy
    rw [← succ_nsmul, Nat.sub_add_cancel hpos] at h
    exact ⟨z, hz, nz, w+y, h, add_assoc _ _ _⟩

def Arrow (V P : Finset G) (k L : ℕ) (a b : G) : Prop :=
  ∃ v ∈ (k-1) • V, Cost P L (k • a - (b+v))

end
end Green27.Half
