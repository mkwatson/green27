/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Endpoint
public import HFold.TwoSets

@[expose] public section

/-! A direct minimum-degree argument. Fix a vertex above the rectangle
threshold. Apart from its neighbours and its ambiguity list, every other
vertex has degree bounded by its degree plus the rectangle threshold. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I N Z S T U : Finset G} {m e r t k d b : ℕ} {a v : G}

lemma Tests.restrict (H : Tests A V Y P D Q B e r m) (ty : T ⊆ Y) :
    Tests A V T P D Q B e r m :=
  ⟨H.zero, ty.trans H.good, fun _ h => H.nz _ (ty h), H.pd, H.dq, H.qb, H.le,
    fun _ h => H.iso _ (ty h), H.four, H.two, H.pairs, H.one⟩

lemma Tests.degree (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (hv : v ∈ Y) (deg : threshold m < (neighbors A P Y e v).card) :
    (graph A P Y e).card ≤ Y.card*(2*(neighbors A P Y e v).card+width m+threshold m) := by
  let N := neighbors A P Y e v
  let I := N ∪ (Y.filter fun i => ¬Unique V Q r v i)
  have iy : I ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have count : I.card ≤ N.card+width m :=
    (card_union_le _ _).trans (Nat.add_le_add_left (H.few hv) _)
  have regular (i) (hi : i ∈ Y \ I) : (neighbors A P Y e i).card ≤ N.card + threshold m := by
    obtain ⟨iy, out⟩ := mem_sdiff.mp hi
    have no : ¬occupied A P e (i+v) := fun p =>
      out (mem_union_left _ (mem_filter.mpr ⟨iy, by rwa [add_comm]⟩))
    have good : Unique V Q r v i := Classical.byContradiction fun n =>
      out (mem_union_right _ (mem_filter.mpr ⟨iy, n⟩))
    have rev : Unique V Q r i v := by
      intro a ha b hb f
      rw [add_comm i v] at f
      rcases good a ha b hb f with ⟨l, j⟩|⟨l, j⟩
      · exact .inr ⟨j, l⟩
      exact .inl ⟨j, l⟩
    have sub : neighbors A P Y e i ⊆ N ∪ (neighbors A P Y e i \ N) := by
      intro x hx
      by_cases h : x ∈ N
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (H.diff ex iy hv no rev deg) _))
  rw [graph_size, ← sum_sdiff iy]
  have few : (Y \ I).card ≤ Y.card := card_le_card sdiff_subset
  calc
    _ ≤ (∑ _i ∈ Y \ I, (N.card + threshold m)) + ∑ _i ∈ I, Y.card :=
      Nat.add_le_add (sum_le_sum regular) (sum_le_sum fun _ _ => card_filter_le _ _)
    _ = (Y \ I).card * (N.card + threshold m) + I.card*Y.card := by simp
    _ ≤ Y.card*(N.card+threshold m)+(N.card+width m)*Y.card :=
      Nat.add_le_add (Nat.mul_le_mul_right _ few) (Nat.mul_le_mul_right _ count)
    _ = _ := by unfold N; ring

def weak (A P Y : Finset G) (e m : ℕ) :=
  Y.filter fun i => (neighbors A P Y e i).card ≤ threshold m

def densityFloor (m b : ℕ) :=
  2*(loss m+b)+width m+threshold m+2*(misses m+(2*m+1)*threshold m)

lemma Tests.prune (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (row : Rows A (V+V) P e r)
    (dense : Y.card*densityFloor m b < (graph A P Y e).card) :
    ∃ I ⊆ Y, Covers A (((V \ I)+(V \ I)) ∪ V) B (outer r) ∧
      (I.card ≤ b → (Y \ I).Nonempty ∧
        ∀ a ∈ Y \ I, loss m < (neighbors A P (Y \ I) e a).card) := by
  let I := weak A P Y e m
  have iy : I ⊆ Y := filter_subset _ _
  have high (a) (ha : a ∈ Y \ I) : loss m+b < (neighbors A P Y e a).card := by
    obtain ⟨ay, no⟩ := mem_sdiff.mp ha
    have d : threshold m < (neighbors A P Y e a).card :=
      lt_of_not_ge (fun p => no (mem_filter.mpr ⟨ay, p⟩))
    have h := Nat.lt_of_mul_lt_mul_left (dense.trans_le (H.degree ex ay d))
    unfold densityFloor at h
    omega
  have card : 2*Y.card*(misses m+(2*m+1)*threshold m) < (graph A P Y e).card := by
    rw [mul_comm 2 Y.card, mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by unfold densityFloor; omega)) dense
  refine ⟨I, iy, H.low_degree row iy (fun _ hi => (mem_filter.mp hi).2) card, fun small => ⟨?_, ?_⟩⟩
  · by_contra empty
    have lo (a) (ha : a ∈ Y) : (neighbors A P Y e a).card ≤ densityFloor m b := by
      have ai : a ∈ I := Classical.byContradiction fun h => empty ⟨a, mem_sdiff.mpr ⟨ha, h⟩⟩
      exact le_trans (mem_filter.mp ai).2 (by unfold densityFloor; omega)
    rw [graph_size] at dense
    exact dense.not_ge ((sum_le_sum lo).trans_eq (by simp))
  intro a ha
  have sub : neighbors A P Y e a ⊆ I ∪ neighbors A P (Y \ I) e a := by
    intro x hx
    by_cases h : x ∈ I
    · exact mem_union_left _ h
    obtain ⟨xy, g⟩ := mem_filter.mp hx
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xy, h⟩, g⟩)
  have t := (high a ha).trans_le ((card_le_card sub).trans (card_union_le _ _))
  omega

lemma thin_cover (cv : Covers A (V+V) P e) (vy : (V \ Y).card ≤ b) :
    ∃ X : Finset G, X.card ≤ (graph A P Y e).card + b*V.card ∧ Covers A X P e := by
  let J := V \ Y
  let f : G × G → G := fun a => a.1+a.2
  let T := graph A P Y e ∪ (J ×ˢ V)
  refine ⟨T.image f, card_image_le.trans ((card_union_le _ _).trans ?_), ?_⟩
  · rw [card_product]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ vy) _
  intro x hx
  obtain ⟨u, hu, g⟩ := cv _ hx
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_add.mp hu
  refine ⟨a+c, ?_, g⟩
  by_cases h : a ∈ Y
  · by_cases h' : c ∈ Y
    · exact mem_image.mpr ⟨(a, c), mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨h, h'⟩, x, mem_filter.mpr ⟨hx, g⟩⟩), rfl⟩
    exact mem_image.mpr ⟨(c, a), mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hc, h'⟩, ha⟩),
      add_comm _ _⟩
  exact mem_image.mpr ⟨(a, c), mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨ha, h⟩, hc⟩), rfl⟩

end
end Green27.Referee
