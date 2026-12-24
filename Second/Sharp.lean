/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import Second.Edges
public import Second.Counting

@[expose] public section

/-!
# Counting distinct sums on the cycle

`lower_count` discards pairs sharing a vertex and counts the remaining sums.
Theorem `family_lower` yields the matching coefficient one for every plan.
-/

namespace Green27.Second.Cycle

open HFold (quotient)
open Finset Real Referee
open scoped Pointwise Classical
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {N i j p : ℕ} {e f : Edge} (P : Plan N)

/-- Four possible edges incident to a nonzero vertex. -/
def touch (P : Plan N) (j : ℕ) : Finset Edge :=
  {(j, 0), (0, j), (j, endpoint P j), (back P j, j)}

lemma four (j : ℕ) : (touch P j).card ≤ 4 := by
  unfold touch
  refine (card_insert_le _ _).trans ?_
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
  simp

lemma hits (ne : j ≠ 0) (h : f ∈ edges P) (eq : j = f.1 ∨ j = f.2) : f ∈ touch P j := by
  have b := (edge_info P h).2.2
  rcases f with ⟨a, c⟩
  dsimp at eq b
  simp only [touch, mem_insert, mem_singleton, Prod.mk.injEq]
  grind

lemma excluded :
    (N + P.a) ^ 2 ≤ (proper P).card + (N + P.a) * 8 + P.a ^ 2 := by
  let H (e : Edge) := ({e} : Finset Edge) ×ˢ (touch P e.1 ∪ touch P e.2)
  have bound : ((edges P).biUnion H).card ≤ (edges P).card * 8 := by
    apply card_biUnion_le_card_mul
    intro e _
    unfold H
    rw [card_product, card_singleton, one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (four P _) (four P _))
  have part : edges P ×ˢ edges P ⊆
      (proper P ∪ (edges P).biUnion H) ∪ (extra P ×ˢ extra P) := by
    rintro ⟨e, f⟩ h
    obtain ⟨a, b⟩ := mem_product.mp h
    by_cases z : (e.1 = 0 ∨ e.2 = 0) ∧ (f.1 = 0 ∨ f.2 = 0)
    · exact mem_union_right _ (mem_product.mpr ⟨is_extra P a z.1, is_extra P b z.2⟩)
    apply mem_union_left
    by_cases c : clean (e, f)
    · exact mem_union_left _ (mem_filter.mpr ⟨h, c⟩)
    apply mem_union_right
    refine mem_biUnion.mpr ⟨e, a, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩
    have m := (edge_info P a).2.1
    have n := (edge_info P b).2.1
    simp only [clean] at c
    have s : (e.1 ≠ 0 ∧ (e.1 = f.1 ∨ e.1 = f.2)) ∨ (e.2 ≠ 0 ∧ (e.2 = f.1 ∨ e.2 = f.2)) := by grind
    exact mem_union.mpr (s.imp (fun g => hits P g.1 b g.2) (fun g => hits P g.1 b g.2))
  have hi := (card_le_card part).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left bound _)) _))
  rw [card_product, card_product, edge_count, aux_count] at hi
  simpa only [sq] using hi

lemma counted (lo : 27 ≤ quotient p N) :
    (proper P).card ≤ (P.seed p + P.seed p).card * 2 := by
  let F (z : ZMod p) := (proper P).filter (fun u => (total P p u : ZMod p) = z)
  have all : proper P ⊆ (P.seed p + P.seed p).biUnion F := by
    intro u h
    obtain ⟨a, b⟩ := mem_product.mp (mem_filter.mp h).1
    refine mem_biUnion.mpr ⟨(total P p u : ZMod p), ?_, mem_filter.mpr ⟨h, rfl⟩⟩
    rw [total, Int.cast_add]
    exact add_mem_add (inside P p a) (inside P p b)
  refine (card_le_card all).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro z _
  rcases (F z).eq_empty_or_nonempty with e | ⟨u, hu⟩
  · simp [e]
  have a := mem_filter.mp hu
  refine (card_le_card (t := {u, u.swap}) ?_).trans card_le_two
  intro v hv
  have b := mem_filter.mp hv
  simpa only [mem_insert, mem_singleton] using recover P lo a.1 b.1 (a.2.trans b.2.symm)

/-- The number of distinct sums after allowing for all pairs with shared vertices. -/
theorem lower_count (lo : 27 ≤ quotient p N) :
    N ^ 2 + 2 * N * P.a ≤ 2 * (P.seed p + P.seed p).card + 8 * (N + P.a) := by
  linarith only [excluded P, counted P lo]

/-- Every cyclic plan has second-order coefficient at least one in the limit inferior. -/
theorem family_lower (hn : Nat.log 3 p = N + 3) (hp : 1 < p) :
    T p * √(T p) - 18 * T p ≤ ((P.seed p + P.seed p).card : ℝ) - T p ^ 2 / 2 := by
  have cap := lower_count P (ends hn hp).1
  have low := necessary (k := P.k) (l := P.l) (by rw [P.count]; have := P.width; omega)
    (show P.k + P.d ≤ 2 * P.k by have := P.dk; omega)
    (show P.l + P.e ≤ 2 * P.l by have := P.el; omega) P.y P.w
  rw [P.count] at low
  have g := scales (show Nat.log 3 p = N + 1 + 2 by omega) hp
  push_cast at g
  have lm : (N : ℝ) ≤ (P.a : ℝ) ^ 2 := by exact_mod_cast low
  have width : 5 ≤ (P.a : ℝ) := by exact_mod_cast P.width
  have top : (P.a : ℝ) ≤ N := by exact_mod_cast (show P.a ≤ N by have := P.large; omega)
  have root : √(T p) ≤ (P.a : ℝ) + 1 :=
    sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [lm, width, g.2]⟩
  have tp : 0 ≤ T p := by linarith
  have t : T p ≤ (N : ℝ) + 4 := by linarith only [g.2]
  have nat := Nat.cast_le (α := ℝ) |>.mpr cap
  push_cast at nat
  linarith only [nat, top, g.1, pow_le_pow_left₀ tp t 2,
    mul_le_mul t root (sqrt_nonneg _) (by positivity), width]

end Green27.Second.Cycle
