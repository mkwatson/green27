/-
Copyright (c) 2026 Mark Watson. Released under the MIT license.
-/
module

public import SpotProgram.Cube
public import SpotProgram.SumCounts
public import HFold.Endpoint

@[expose] public section

/-!
# Ternary digit collisions on small sets

A disjoint collection of collisions decreases the number of digit sums.
Iterating after moving the matched letters into the auxiliary alphabet
bounds the full set of letters involved, including overlapping relations.
-/

namespace Green27.Beat
open Finset Half Extremal Tableaux Real Referee
open scoped Pointwise Classical
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {P S : Finset G} {r : ℕ}

/-- Greedily remove disjoint small supports, charging the removed vertices against the digit image. -/
lemma match_clashes (C P : Finset G) (r : ℕ) :
    ∃ M ⊆ C, (∀ S ⊆ C \ M, S.card ≤ 8 → ¬ Clash S P r) ∧
      ∃ Q : Finset G, cube C 3 ⊆ Q + (C.card*r) • signed P ∧
        log Q.card + M.card/60000 ≤ C.card * log 3 := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : ∃ B ⊆ C, B.card ≤ 8 ∧ Clash B P r
    case neg =>
      refine ⟨∅, empty_subset _, fun S hs small hit =>
        h ⟨S, hs.trans sdiff_subset, small, hit⟩, cube C 3, ?_, ?_⟩
      · intro x hx
        exact mem_add.mpr ⟨_, hx, _, Cost.zero _ _, add_zero x⟩
      simpa using cube_log C (by decide : 0 < 3)
    obtain ⟨B, bc, small, hit⟩ := h
    have lt : C \ B ⊂ C := by
      obtain ⟨_, _, _, _, ⟨a, ha, _⟩, _⟩ := hit
      exact (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨a, bc ha, fun g => (mem_sdiff.mp g).2 ha⟩
    obtain ⟨M, sub, clear, Q, cov, size⟩ := ih _ lt
    obtain ⟨U, lift, price⟩ := Extremal.prune hit small
    refine ⟨B ∪ M, union_subset bc (sub.trans sdiff_subset), ?_, U + Q, ?_, ?_⟩
    · intro S hs few
      apply clear S _ few
      intro x hx
      obtain ⟨hc, hn⟩ := mem_sdiff.mp (hs hx)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hc, fun hb => hn (mem_union_left _ hb)⟩,
        fun hm => hn (mem_union_right _ hm)⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (split_cube bc 3 hx)
      obtain ⟨u, hu, e, he, rfl⟩ := mem_add.mp (lift ha)
      obtain ⟨v, hv, f, hf, rfl⟩ := mem_add.mp (cov hb)
      have sum := (show Cost P r e from he).plus (show Cost P ((C \ B).card*r) f from hf)
      have le : r + (C \ B).card*r ≤ C.card*r := by
        rw [add_comm, ← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by have := card_lt_card lt; omega)
      exact mem_add.mpr ⟨_, add_mem_add hu hv, _, sum.up Subset.rfl le, by abel⟩
    have card : ((B ∪ M).card : ℝ) ≤ B.card + (M.card : ℝ) := by exact_mod_cast card_union_le B M
    have eq : ((C \ B).card : ℝ) + B.card = (C.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card bc
    linarith only [size, price, Green27.log_add U Q, card, congrArg (· * log 3) eq]

private lemma digit_cost (B : Finset G) (h : B ⊆ P) {f : G → ℕ}
    (cap : ∀ x ∈ B, f x < 3) : Cost P (2*B.card) (valOn B f) := by
  induction B using Finset.induction_on with
  | empty => simp only [valOn, sum_empty]; exact Cost.zero _ _
  | @insert x B hx ih =>
    obtain ⟨xp, bp⟩ := insert_subset_iff.mp h
    have a : Cost P (f x) (f x • x) := nsmul_mem_nsmul (Color.mem_signed xp)
    have b := ih bp fun y hy => cap y (mem_insert_of_mem hy)
    rw [card_insert_of_notMem hx, valOn, sum_insert hx]
    exact (a.plus b).up Subset.rfl (by have := cap _ (mem_insert_self _ _); omega)

/-- Every letter in this support has different digits on the two sides. -/
def Active (S P : Finset G) (r : ℕ) : Prop :=
  ∃ f g : G → ℕ, (∀ x ∈ S, f x < 3) ∧ (∀ x ∈ S, g x < 3) ∧
    (∀ x ∈ S, f x ≠ g x) ∧ Cost P r (valOn S f - valOn S g)

private lemma active_drop (h : Active S P r) (few : S.card ≤ 8) (M : Finset G) :
    Active (S \ M) (P ∪ M) (r + 32) := by
  obtain ⟨f, g, hf, hg, diff, e⟩ := h
  refine ⟨f, g, fun x hx => hf x (sdiff_subset hx), fun x hx => hg x (sdiff_subset hx),
    fun x hx => diff x (sdiff_subset hx), ?_⟩
  let B := S \ (S \ M)
  have bs : B ⊆ S := sdiff_subset
  have bp : B ⊆ P ∪ M := by
    intro x hx
    obtain ⟨xs, n⟩ := mem_sdiff.mp hx
    exact mem_union_right _ (Classical.byContradiction fun no => n (mem_sdiff.mpr ⟨xs, no⟩))
  have ef := digit_cost B bp (fun x hx => hf x (bs hx))
  have eg := digit_cost B bp (fun x hx => hg x (bs hx))
  have err := (e.up (subset_union_left : P ⊆ P ∪ M) le_rfl).minus (ef.minus eg)
  have d (w : G → ℕ) : valOn B w + valOn (S \ M) w = valOn S w :=
    sum_sdiff (sdiff_subset : S \ M ⊆ S)
  rw [← d f, ← d g] at err
  rw [show valOn B f + valOn (S \ M) f - (valOn B g + valOn (S \ M) g) -
      (valOn B f - valOn B g) = valOn (S \ M) f - valOn (S \ M) g by abel] at err
  exact err.up Subset.rfl (by have := (card_le_card bs).trans few; omega)

/-- At round i, the current alphabet has size at most q i. The next
allowance covers the vertices paid for by the entropy deficit and the
binomial count of errors. After k rounds every active support of size at
most k is covered, including supports that overlap the first matching. -/
theorem relation_cover (C P : Finset G) (k r : ℕ) (q : ℕ → ℕ) (depth : k ≤ 8)
    (base : P.card ≤ q 0)
    (gap : ∀ i < k, 60000 * (C.card * log 3 - log (cube C 3).card +
      log (Mixed.ways (q i) (C.card*(r+32*i)))) + q i ≤ (q (i+1) : ℝ)) :
    ∃ X ⊆ C, X.card + q 0 ≤ q k ∧ ∀ S ⊆ C, S.card ≤ k → Active S P r → S ⊆ X := by
  induction k generalizing P r q with
  | zero =>
    refine ⟨∅, empty_subset _, by simp, fun S _ small _ => ?_⟩
    exact subset_of_eq (card_eq_zero.mp (by omega))
  | succ k ih =>
    obtain ⟨M, mc, clear, Q, cov, saved⟩ := match_clashes C P r
    have sz : M.card + q 0 ≤ q 1 := by
      have lower := (Green27.log_mono cov).trans (Green27.log_add _ _)
      have pos : 0 < ((C.card*r) • signed P).card := card_pos.mpr ⟨_, Cost.zero _ _⟩
      have le := Mixed.ways_bound P base (C.card*r)
      have upper := log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr le)
      have start := gap 0 (Nat.succ_pos _)
      rw [mul_zero, add_zero] at start
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [Nat.cast_add]
      linarith only [start, lower, saved, upper]
    have lim : (P ∪ M).card ≤ q 1 := (card_union_le _ _).trans (by omega)
    have next : ∀ i < k, 60000 * (C.card * log 3 - log (cube C 3).card +
        log (Mixed.ways (q (i+1)) (C.card*(r+32+32*i)))) + q (i+1) ≤ (q (i+1+1) : ℝ) := by
      intro i hi
      rw [show r+32+32*i = r+32*(i+1) by omega]
      exact gap _ (Nat.succ_lt_succ hi)
    obtain ⟨Y, yc, cy, all⟩ := ih (P ∪ M) (r+32) (fun i => q (i+1)) (by omega) lim next
    refine ⟨M ∪ Y, union_subset mc yc, ?_, ?_⟩
    · have := card_union_le M Y
      change Y.card + q 1 ≤ q (k+1) at cy
      omega
    intro S sc few h
    have small : (S \ M).card ≤ k := by
      by_contra! n
      have eq := eq_of_subset_of_card_le (sdiff_subset : S \ M ⊆ S) (by omega)
      have sub : S ⊆ C \ M := by
        intro x hx
        have hx' : x ∈ S \ M := by rwa [eq]
        exact mem_sdiff.mpr ⟨sc hx, (mem_sdiff.mp hx').2⟩
      obtain ⟨f, g, hf, hg, diff, err⟩ := h
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by rw [eq] at n; omega)
      exact clear S sub (by omega) ⟨f, g, hf, hg, ⟨_, hx, diff x hx⟩, err⟩
    have part := all _ (sdiff_subset.trans sc) small (active_drop h (by omega) M)
    intro x hx
    by_cases hm : x ∈ M
    · exact mem_union_left _ hm
    exact mem_union_right _ (part (mem_sdiff.mpr ⟨hx, hm⟩))

end
end Green27.Beat
