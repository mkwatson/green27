/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Actual
public import HFold.Expansion

@[expose] public section

/-! A cut at a minimum-degree vertex. All cross edges below are counted
at the original cover radius. The density and trimming estimates use
only oriented incidences. -/
namespace Green27.Referee
open Finset Half Cover Slots
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N T W S U : Finset G} {m e r t k : ℕ} {a b x y z l : G}

def cross (A P I N : Finset G) (e : ℕ) :=
  (I ×ˢ N).filter fun u => occupied A P e (u.1+u.2)

def gap (A P I N : Finset G) (e : ℕ) :=
  (I ×ˢ N).filter fun u => ¬ occupied A P e (u.1+u.2)

lemma gap_count (A P I N : Finset G) (e : ℕ) :
    (cross A P I N e).card + (gap A P I N e).card = I.card*N.card := by
  unfold cross gap
  rw [card_filter_add_card_filter_not, card_product]

lemma gap_size (A P I N : Finset G) (e : ℕ) :
    (gap A P I N e).card = ∑ i ∈ I, (N \ neighbors A P N e i).card := by
  have eq (i : G) : N \ neighbors A P N e i = N.filter fun n => ¬occupied A P e (i+n) := by
    ext u
    simp only [mem_sdiff, neighbors, mem_filter]
    exact ⟨fun h => ⟨h.1, fun c => h.2 ⟨h.1, c⟩⟩, fun h => ⟨h.1, fun c => h.2 c.2⟩⟩
  simp only [gap, eq, card_filter, sum_product]

lemma gap_symm (A P I N : Finset G) (e : ℕ) :
    (gap A P I N e).card = (gap A P N I e).card := by
  simp only [gap, card_filter, sum_product]
  rw [sum_comm]; simp only [add_comm]

lemma gap_bound (few : ∀ i ∈ I, (N \ neighbors A P N e i).card ≤ t) :
    (gap A P I N e).card ≤ I.card*t := by
  rw [gap_size, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum few

def core (A P I N : Finset G) (e k : ℕ) :=
  N.filter fun a => (I \ neighbors A P I e a).card ≤ k

lemma core_size (few : ∀ i ∈ I, (N \ neighbors A P N e i).card ≤ t) (k : ℕ) :
    (N \ core A P I N e k).card*(k+1) ≤ I.card*t := by
  apply le_trans _ (gap_bound few)
  rw [gap_symm, gap_size, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (show N \ core A P I N e k ⊆ N from sdiff_subset))
  apply sum_le_sum
  intro a ha
  obtain ⟨hn, hb⟩ := mem_sdiff.mp ha
  exact Nat.lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨hn, h⟩))

structure Cut (A V Y P Q I N : Finset G) (e r m : ℕ) : Prop where
  inside : I ⊆ Y
  side : N ⊆ Y
  dis : Disjoint I N
  lost : (Y \ (N ∪ I)).card ≤ width m
  lo : ∀ a ∈ Y, N.card ≤ (neighbors A P Y e a).card
  active : ∃ a ∈ Y, N = neighbors A P Y e a
  large : 2*misses m < N.card
  thin : ∀ i ∈ I, (neighbors A P I e i).card ≤ threshold m
  few : ∀ i ∈ I, (N \ neighbors A P N e i).card ≤ threshold m

lemma Tests.cut (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ne : Y.Nonempty) (large : ∀ a ∈ Y, 2*misses m < (neighbors A P Y e a).card) :
    ∃ I N : Finset G, Cut A V Y P Q I N e r m := by
  obtain ⟨v, hv, lo⟩ := Y.exists_min_image (fun a => (neighbors A P Y e a).card) ne
  let N := neighbors A P Y e v
  let I := (Y \ N).filter (Unique V Q r v)
  have ni : N ⊆ Y := filter_subset _ _
  have iy : I ⊆ Y := (filter_subset _ _).trans sdiff_subset
  have out (i) (hi : i ∈ I) : i ∉ N := (mem_sdiff.mp (mem_filter.mp hi).1).2
  have no (i) (hi : i ∈ I) : ¬occupied A P e (v+i) :=
    fun g => out _ hi (mem_filter.mpr ⟨iy hi, g⟩)
  have deg (a) (ha : a ∈ Y) : threshold m < (neighbors A P Y e a).card := by
    have h := large a ha
    unfold threshold; unfold misses width at h; omega
  refine ⟨I, N, iy, ni, disjoint_left.mpr (fun _ ha => out _ ha),
      ?_, lo, ⟨v, hv, rfl⟩, large _ hv, ?_, ?_⟩
  · apply le_trans _ (H.few hv)
    apply card_le_card
    intro a ha
    obtain ⟨hy, h⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨hy, fun f => h (mem_union_right _
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy, fun h' => h (mem_union_left _ h')⟩, f⟩))⟩
  · intro i hi
    have rev : Unique V Q r i v := by
      intro a ha b hb f
      rw [add_comm i v] at f
      rcases (mem_filter.mp hi).2 a ha b hb f with ⟨e1, e2⟩|⟨e1, e2⟩
      · exact .inr ⟨e2, e1⟩
      exact .inl ⟨e2, e1⟩
    apply le_trans _ (H.diff ex (iy hi) hv (by rw [add_comm]; exact no i hi) rev (deg v hv))
    apply card_le_card
    intro a ha
    obtain ⟨ai, oc⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨iy ai, oc⟩, out _ ai⟩
  intro i hi
  apply le_trans _ (H.diff ex hv (iy hi) (no i hi) (mem_filter.mp hi).2 (deg i (iy hi)))
  apply card_le_card
  intro a ha
  obtain ⟨an, h⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨an, fun f => h (mem_filter.mpr ⟨an, (mem_filter.mp f).2⟩)⟩

def abundant (I N : Finset G) (m : ℕ) :=
  I.card*(misses m+(2*m+1)*threshold m)+N.card*(misses m+(2*m+1)*threshold m) +
    I.card*threshold m < I.card*N.card

/-- One side of every covering pair can be restricted. The second side
stays free, including when x is near a single letter. -/
lemma Tests.one_side (H : Tests A V Y P D Q B e r m) (row : Rows A (V+V) P e r)
    (cut : Cut A V Y P Q I N e r m) (many : abundant I N m) :
    Covers A ((V \ I)+V) B (outer r) := by
  have gap' := gap_bound cut.few
  have cnt := gap_count A P I N e
  unfold abundant at many
  intro x hx
  by_cases h : Avoid B (outer r) V x
  · obtain ⟨i, hi, j, hj, eq⟩ := H.trim row hx h cut.inside (empty_subset _)
      cut.inside cut.side cut.thin (by simp)
      (L := cross A P I N e) (filter_subset _ _) (fun _ _ h => (mem_filter.mp h).2) (by omega)
    exact ⟨_, add_mem_add hi (sdiff_subset hj), eq⟩
  unfold Avoid at h
  push Not at h
  obtain ⟨i, hi, f⟩ := h
  have z : 0 ∈ V \ I := mem_sdiff.mpr ⟨H.zero, fun h => H.nz _ (cut.inside h) rfl⟩
  exact ⟨_, add_mem_add z hi, by rwa [zero_add]⟩

lemma Tests.low_degree (H : Tests A V Y P D Q B e r m) (row : Rows A (V+V) P e r)
    (iy : I ⊆ Y) (lo : ∀ i ∈ I, (neighbors A P Y e i).card ≤ t)
    (big : 2*Y.card*(misses m+(2*m+1)*t) < (graph A P Y e).card) :
    Covers A (((V \ I)+(V \ I)) ∪ V) B (outer r) := by
  intro x hx
  by_cases h : Avoid B (outer r) V x
  · obtain ⟨i, hi, j, hj, eq⟩ := H.trim row hx h iy iy Subset.rfl Subset.rfl lo lo
      (L := graph A P Y e) (filter_subset _ _) (fun _ _ h => (mem_filter.mp h).2)
      (by rwa [two_mul, add_mul] at big)
    exact ⟨_, mem_union_left _ (add_mem_add hi hj), eq⟩
  unfold Avoid at h
  push Not at h
  obtain ⟨i, hi, f⟩ := h
  exact ⟨_, mem_union_right _ hi, f⟩

end
end Green27.Referee
