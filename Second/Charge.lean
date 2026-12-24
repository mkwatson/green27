/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Stability.Ternary

@[expose] public section

/-!
# Counting alternative representations outside a square

`charge` bounds the number of pairs requiring an outside summand when each such
summand has bounded multiplicity. Theorem `cost_after_deletions` includes missing sums.
-/

namespace Green27.Second

open Finset Referee Lift
open scoped Pointwise Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A C : Finset G} {x y u v t : G} {h : ℕ}

/-- The triple of `x` has only the constant representation in `C`. -/
def IsRigidAt (C : Finset G) (x : G) :=
  ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, x + x + x = i + j + k → i = x ∧ j = x ∧ k = x

/-- Pairs whose two prescribed sums require a representation outside the square. -/
def demand (A C : Finset G) (t : G) :=
  (C ×ˢ C).filter fun z =>
    IsRigidAt C z.1 ∧ z.1 + z.1 + t ∈ A ∧ z.1 + z.2 + t ∈ A ∧
    z.1 + z.1 + z.1 + z.2 ∉ (4 : ℕ) • (C.erase z.2)

/-- Pairs for which `e` can serve as a summand in an alternative representation. -/
def served (A C : Finset G) (t e : G) :=
  (demand A C t).filter fun z => (z.1 + z.1 + t) + (z.1 + z.2 + t) - e ∈ A

lemma internal (d : (x, y) ∈ demand A C t)
    (hu : u ∈ square C t) (hv : v ∈ square C t)
    (eq : (x + x + t) + (x + y + t) = u + v) :
    (x + x + t = u ∧ x + y + t = v) ∨ (x + x + t = v ∧ x + y + t = u) := by
  obtain ⟨_, nt, _, _, no⟩ := mem_filter.mp d
  obtain ⟨_, sa, rfl⟩ := mem_image.mp hu
  obtain ⟨_, sb, rfl⟩ := mem_image.mp hv
  obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp sa
  obtain ⟨c, hc, e, he, rfl⟩ := mem_add.mp sb
  have r : x + x + x + y = a + b + (c + e) := by
    suffices g : (x + x + x + y) + (t + t) = (a + b + (c + e)) + (t + t) from add_right_cancel g
    convert eq using 1 <;> abel
  by_cases ay : a = y
  · subst a
    obtain ⟨rfl, rfl, rfl⟩ := nt b hb' c hc e he (add_right_cancel
      (show x + x + x + y = b + c + e + y by rw [r]; abel))
    exact .inr ⟨rfl, by abel⟩
  by_cases by' : b = y
  · subst b
    obtain ⟨rfl, rfl, rfl⟩ := nt a ha c hc e he (add_right_cancel
      (show x + x + x + y = a + c + e + y by rw [r]; abel))
    exact .inr ⟨rfl, rfl⟩
  by_cases cy : c = y
  · subst c
    obtain ⟨rfl, rfl, rfl⟩ := nt a ha b hb' e he (add_right_cancel
      (show x + x + x + y = a + b + e + y by rw [r]; abel))
    exact .inl ⟨rfl, by abel⟩
  by_cases ey : e = y
  · subst e
    obtain ⟨rfl, rfl, rfl⟩ := nt a ha b hb' c hc (add_right_cancel
      (show x + x + x + y = a + b + c + y by rw [r]; abel))
    exact .inl ⟨rfl, rfl⟩
  exfalso
  apply no
  change x + x + x + y ∈ (4 : ℕ) • C.erase y
  rw [r, show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]
  exact add_mem_add (add_mem_add (mem_erase.mpr ⟨ay, ha⟩) (mem_erase.mpr ⟨by', hb'⟩))
    (add_mem_add (mem_erase.mpr ⟨cy, hc⟩) (mem_erase.mpr ⟨ey, he⟩))

/-- A uniform bound on the pairs served by one outside point bounds total demand. -/
theorem charge (ok : NoUniqueSums A)
    (cap : ∀ e ∈ A \ square C t, (served A C t e).card ≤ h) :
    (demand A C t).card ≤ (A \ square C t).card * h := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul _ _ _ cap)
  rintro ⟨x, y⟩ d
  obtain ⟨_, _, hx, hy, _⟩ := mem_filter.mp d
  obtain ⟨u, hu, v, hv, eq, diff⟩ := ok _ hx _ hy
  apply mem_biUnion.mpr
  by_cases p : u ∈ square C t
  · have nv : v ∉ square C t := fun hv => diff (internal d p hv eq)
    refine ⟨v, mem_sdiff.mpr ⟨hv, nv⟩, mem_filter.mpr ⟨d, ?_⟩⟩
    rw [eq, add_sub_cancel_right]
    exact hu
  refine ⟨u, mem_sdiff.mpr ⟨hu, p⟩, mem_filter.mpr ⟨d, ?_⟩⟩
  rw [eq, add_sub_cancel_left]
  exact hv

/-- The incidence bound with the deleted sums added to the size of the set. -/
theorem cost_after_deletions (ok : NoUniqueSums A)
    (cap : ∀ e ∈ A \ square C t, (served A C t e).card ≤ h) :
    (demand A C t).card + (C + C).card * h ≤
      (A.card + (square C t \ A).card) * h := by
  have z := charge ok cap
  have s : (square C t).card = (C + C).card := card_image_of_injective _
      (fun _ _ e => add_right_cancel e)
  have e : (A \ square C t).card + (C + C).card = A.card + (square C t \ A).card := by
    have l := card_sdiff_add_card_inter A (square C t)
    have r := card_sdiff_add_card_inter (square C t) A
    rw [inter_comm] at r
    omega
  rw [← e, add_mul]
  exact Nat.add_le_add_right z _

end
end Green27.Second
