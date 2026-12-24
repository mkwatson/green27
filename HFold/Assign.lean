/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Tariff

@[expose] public section

/-! Construct mixed-radix rules, keeping the free and the signed alphabet
distinct. All remaining costs are numerical. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N T W S U : Finset G} {m e r t k d : ℕ} {a b x y z l : G}

structure Assignment (A V Y B W R : Finset G) (rad : G → ℕ) (L : ℕ) : Prop where
  sub : W ⊆ V
  good : W \ R ⊆ Y
  zero : 0 ∈ W
  root : 0 ∈ R
  cover : Covers A (W+V) B L
  lo : ∀ x, 0 < rad x
  hi : ∀ x, rad x ≤ 6
  rules : ∀ x ∈ W \ R, Rule W B (rad x) L x

lemma Rule.widen (h : Rule S B k r x) (sub : S ⊆ W) : Rule W B k r x := by
  obtain ⟨i, hi, ne, v, hv, f⟩ := h
  exact ⟨i, sub hi, ne, v, nsmul_subset_nsmul_left sub hv, f⟩

lemma Tests.dense_assign (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (C : Cut A V Y P Q I N e r m) (cv : Covers A (V+V) P e) :
    Assignment A V Y B V (V \ Y) (fun _ => 3) (outer r) := by
  have z : 0 ∈ V \ Y := mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ h rfl⟩
  have sub : V \ (V \ Y) ⊆ Y := by
    intro a ha
    exact Classical.byContradiction fun n => (mem_sdiff.mp ha).2
        (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, n⟩)
  refine ⟨Subset.rfl, sub, H.zero, z, ?_, fun _ => by decide, fun _ => by decide, ?_⟩
  · intro a ha
    obtain ⟨v, hv, f⟩ := cv _ ha
    exact ⟨v, hv, f.up H.pb (by have := H.le; unfold outer; omega)⟩
  intro a ha
  exact (H.triple ex (sub ha) (C.large.trans_le (C.lo _ (sub ha)))).raise H.qb
    (by unfold near outer; omega)

def modes (E : Finset G) (c : ℕ) (u : G) := if u ∈ E then 2*c else 2
def loss (m : ℕ) := budget m (threshold m)
lemma Tests.assign (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (row : Rows A (V+V) P e r) (C : Cut A V Y P Q I N e r m)
    (many : abundant I N m) (hi : loss m+k < I.card)
    (far : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ¬Cost B (outer r) (2 • (u-v))) :
    let E := Referee.heavy A V P B I N e r k
    let O := core A P I N e k
    ∃ W ⊆ V, ∃ c : ℕ,
      E ⊆ O ∧ O ⊆ W ∧
      Assignment A V Y B W (W \ O) (modes E c) (outer r) ∧
      W.card ≤ N.card+width m+(V \ Y).card+(loss m+k) ∧
      (N \ O).card*(k+1) ≤ I.card*threshold m ∧
      E.card ≤ N.card ∧
      ((c=2 ∧ N.card*(N.card+E.card) ≤ (graph A P Y e).card) ∨
       (c=3 ∧ N.card^2+2*N.card*E.card ≤ (graph A P Y e).card +
        (N.card*(misses m+threshold m)+N.card*(misses m+threshold m)) +
        2*(I.card*threshold m))) := by
  intro E O
  obtain ⟨ei, en, small, h⟩ := H.heavy ex C hi far
  have eo : E ⊆ O := filter_subset _ _
  have on : O ⊆ N := filter_subset _ _
  have oy := on.trans C.side
  have ov : O ⊆ V \ I := fun _ ha => mem_sdiff.mpr
    ⟨H.good (oy ha), disjoint_right.mp C.dis (on ha)⟩
  let W := if E.Nonempty then extended V Q I r else V \ I
  have sw : V \ I ⊆ W := by
    unfold W; split
    · exact subset_union_left
    exact Subset.rfl
  have ext : extended V Q I r ⊆ V := union_subset sdiff_subset
    ((filter_subset _ _).trans (C.inside.trans H.good))
  have wv : W ⊆ V := by unfold W; split; exact ext; exact sdiff_subset
  have size : W.card ≤ N.card+width m+(V \ Y).card+(loss m+k) := by
    unfold W; split
    · rename_i ne
      exact (card_union_le _ _).trans (Nat.add_le_add C.size (small ne))
    exact C.size.trans (Nat.le_add_right _ _)
  have ow := ov.trans sw
  have z := sw (show 0 ∈ V \ I from mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ (C.inside h) rfl⟩)
  have assign (c : ℕ) (c1 : 1 ≤ c) (c3 : c ≤ 3)
      (costly : ∀ x ∈ E, Rule (extended V Q I r) B (2*c) (outer r) x) :
      Assignment A V Y B W (W \ O) (modes E c) (outer r) := by
    have active : W \ (W \ O) ⊆ O := by
      intro a ha
      exact Classical.byContradiction fun n => (mem_sdiff.mp ha).2
          (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, n⟩)
    refine ⟨wv, active.trans oy, z, mem_sdiff.mpr ⟨z, fun h => H.nz _ (oy h) rfl⟩,
      ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
    · intro x hx
      obtain ⟨v, hv, f⟩ := H.one_side row C many _ hx
      exact ⟨v, add_subset_add sw Subset.rfl hv, f⟩
    · unfold modes; split <;> omega
    · unfold modes; split <;> omega
    unfold modes
    split
    · rename_i he
      have eq : W = extended V Q I r := ite_eq_left (show E.Nonempty from ⟨x, he⟩)
      rw [eq]; exact costly x he
    rename_i hn
    have binary : Rule (V \ I) B 2 (outer r) x := Classical.byContradiction
      fun no => hn (mem_filter.mpr ⟨active hx, no⟩)
    exact binary.widen sw
  have cc := core_size C.few k
  rcases h with h|⟨b, h⟩
  · exact ⟨W, wv, 2, eo, ow, assign 2 (by decide) (by decide) h,
      size, cc, en, .inl ⟨rfl, C.charge4 ei⟩⟩
  exact ⟨W, wv, 3, eo, ow, assign 3 (by decide) (by decide) h, size, cc, en, .inr ⟨rfl, b⟩⟩

end
end Green27.Referee
