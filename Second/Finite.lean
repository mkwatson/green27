/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Jump

@[expose] public section

/-!
# Explicit constructions in prime fields

Four eight-element seeds give upper bounds at 421, 463, 467 and 491.
Theorem `seven` gives a small counterexample to the converse of the pairing lemma.
-/

namespace Green27.Second

open scoped Pointwise

set_option maxRecDepth 64000
set_option maxHeartbeats 3000000
set_option Elab.async false

private lemma example_bound {p k : ℕ} (C : Finset (ZMod p)) (hp : p.Prime) (h : 3 < p)
    (b : IsTernaryBalanced C) (two : 2 ≤ C.card) (c : (C + C).card = k) : natMin p ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.sInf_le ⟨C + C, c, c ▸ two.trans Finset.card_le_card_add_self, b.add_self h⟩

/-- An eight-element seed gives an admissible set of size 35 modulo 421. -/
theorem natMin_421_le : natMin 421 ≤ 35 :=
  example_bound {0, 1, 4, 10, 31, 94, 281, 416} (by decide +kernel) (by decide)
    (by unfold IsTernaryBalanced; decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An eight-element seed gives an admissible set of size 36 modulo 463. -/
theorem natMin_463_le : natMin 463 ≤ 36 :=
  example_bound {0, 1, 4, 12, 36, 103, 309, 458} (by decide +kernel) (by decide)
    (by unfold IsTernaryBalanced; decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An eight-element seed gives an admissible set of size 36 modulo 467. -/
theorem natMin_467_le : natMin 467 ≤ 36 :=
  example_bound {0, 1, 4, 12, 36, 104, 312, 462} (by decide +kernel) (by decide)
    (by unfold IsTernaryBalanced; decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An eight-element seed gives an admissible set of size 35 modulo 491. -/
theorem natMin_491_le : natMin 491 ≤ 35 :=
  example_bound {0, 4, 12, 36, 109, 328, 485, 490} (by decide +kernel) (by decide)
    (by unfold IsTernaryBalanced; decide +kernel) (by decide +kernel) (by decide +kernel)

open Finset
local instance (C : Finset (ZMod 7)) : Decidable (IsTernaryBalanced C) := by
  unfold IsTernaryBalanced; infer_instance

/-- At seven a minimum square exists, but no balanced seed gives a square of that size. -/
theorem seven :
    natMin 7 = 5 ∧
    (∃ C : Finset (ZMod 7), (C + C).card = 5 ∧ NoUniqueSums (C + C)) ∧
    ∀ C : Finset (ZMod 7), (C + C).card = 5 → ¬ IsTernaryBalanced C := by
  let C : Finset (ZMod 7) := {0, 1, 2}
  have sz : (C + C).card = 5 := by unfold C; decide +kernel
  have ok : NoUniqueSums (C + C) := by unfold C NoUniqueSums; decide +kernel
  have lo : ∀ A ∈ (univ : Finset (ZMod 7)).powerset,
      2 ≤ A.card → A.card < 5 → ¬ NoUniqueSums A := by
    unfold NoUniqueSums
    decide +kernel
  have fail : ∀ D ∈ (univ : Finset (ZMod 7)).powerset,
      (D + D).card = 5 → ¬ IsTernaryBalanced D := by
    decide +kernel
  refine ⟨?_, ⟨C, sz, ok⟩, fun D => fail D (mem_powerset.mpr (subset_univ _))⟩
  have has : 5 ∈ {n : ℕ | ∃ A : Finset (ZMod 7), A.card = n ∧ 2 ≤ n ∧ NoUniqueSums A} :=
    ⟨C + C, sz, by decide, ok⟩
  refine le_antisymm (Nat.sInf_le has) ?_
  obtain ⟨A, ha, h2, good⟩ := Nat.sInf_mem ⟨5, has⟩
  exact le_of_not_gt fun h =>
    lo A (mem_powerset.mpr (subset_univ _)) (ha.symm ▸ h2) (ha.trans_lt h) good

end Green27.Second
