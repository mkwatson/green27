/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Referee

@[expose] public section

/-! The lower and upper bounds count ordered incidences. The upper bound
charges an actual element at most twice even in the presence of loops. -/
namespace Green27.Referee
open Finset Cover Half Slots
open scoped Classical Pointwise
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A V Y P D Q B I W S : Finset G} {m e r d : ℕ} {a b x y z : G}

def graph (A P Y : Finset G) (e : ℕ) :=
  (Y ×ˢ Y).filter fun u => occupied A P e (u.1+u.2)

lemma graph_size (A P Y : Finset G) (e : ℕ) :
    (graph A P Y e).card = ∑ a ∈ Y, (neighbors A P Y e a).card := by
  simp only [graph, neighbors, card_filter, sum_product]

lemma graph_lower (lo : ∀ a ∈ Y, d ≤ (neighbors A P Y e a).card) :
    Y.card*d ≤ (graph A P Y e).card := by
  rw [graph_size, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum lo

lemma Tests.upper (H : Tests A V Y P D Q B e r m) :
    (graph A P Y e).card ≤ 2*A.card + Y.card*width m := by
  let U := (Y ×ˢ Y).filter fun u => ¬Unique V Q r u.1 u.2
  let T := graph A P Y e \ U
  have cu : U.card ≤ Y.card*width m := by
    have eq : U.card = ∑ a ∈ Y, (Y.filter fun b => ¬Unique V Q r a b).card := by
      simp only [U, card_filter, sum_product]
    rw [eq, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun _ ha => H.few ha)
  let F (z : G × G) := fibre A P e (z.1+z.2)
  have lower (z) (hz : z ∈ T) : 1 ≤ (F z).card :=
    card_pos.mpr (mem_filter.mp (mem_sdiff.mp hz).1).2
  have upper (w : G) : (T.filter fun z => w ∈ F z).card ≤ 2 := by
    by_cases h : (T.filter fun z => w ∈ F z).Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨⟨x, y⟩, hz⟩ := h
    obtain ⟨hxy, hf⟩ := mem_filter.mp hz
    have hg : Unique V Q r x y := Classical.byContradiction fun hn =>
      (mem_sdiff.mp hxy).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hxy).1).1, hn⟩)
    apply le_trans _ (card_le_two (a := (x, y)) (b := (y, x)))
    apply card_le_card
    rintro ⟨u, v⟩ hu
    obtain ⟨hh', hf'⟩ := mem_filter.mp hu
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp hh').1).1
    have h1 : Cost P e (w-(x+y)) := (mem_filter.mp hf).2
    have h2 : Cost P e (w-(u+v)) := (mem_filter.mp hf').2
    have eq : Cost Q (nextRad r) (x+y-(u+v)) := by
      have le := H.le
      convert (h2.minus h1).up H.pq (show e+e ≤ nextRad r by unfold nextRad; omega) using 1
      abel
    rcases hg u (H.good hu) v (H.good hv) eq with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp
  have ct : T.card ≤ 2*A.card := calc
    _ = ∑ _z ∈ T, 1 := by simp
    _ ≤ ∑ z ∈ T, (F z).card := sum_le_sum lower
    _ = ∑ z ∈ T, ∑ w ∈ A, if w ∈ F z then 1 else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr
          (show F z ⊆ A from filter_subset _ _)]
    _ = ∑ w ∈ A, (T.filter fun z => w ∈ F z).card := by rw [sum_comm]; simp only [card_filter]
    _ ≤ ∑ _w ∈ A, 2 := sum_le_sum fun _ _ => upper _
    _ = _ := by simp [mul_comm]
  exact (card_le_card (show graph A P Y e ⊆ T ∪ U from by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi, h⟩))).trans
      ((card_union_le _ _).trans (Nat.add_le_add ct cu))

lemma Tests.diff (H : Tests A V Y P D Q B e r m) (ex : Exchanges A V P e)
    (ha : a ∈ Y) (hb : b ∈ Y) (no : ¬ occupied A P e (a+b))
    (uq : Unique V Q r a b)
    (deg : threshold m < (neighbors A P Y e b).card) :
    (neighbors A P Y e a \ neighbors A P Y e b).card ≤ threshold m := by
  by_contra! hu
  have sub : neighbors A P Y e a \ neighbors A P Y e b ⊆ Y :=
    sdiff_subset.trans (filter_subset _ _)
  have sb : neighbors A P Y e b ⊆ Y := filter_subset _ _
  have iso (a) (ha : a ∈ Y) := (H.iso a ha).down H.qb
    (show Slots.scale r ≤ outer r by unfold Slots.scale outer; omega)
  obtain ⟨y, hy, z, hz, ne, typ⟩ := test_rectangle H.zero H.dq
    (H.four _ (target_pair (H.good ha) (H.good hb)))
    (H.two _ (target_pair (H.good ha) (H.good hb))) (H.unique_far ha hb uq)
    (sub.trans H.good) (sb.trans H.good)
    (fun _ h => iso _ (sub h)) (fun _ h => iso _ (sb h)) hu deg
  have t : Slots.Typical V P (4*e) (a+b) y z :=
      fun s sz sv eq => typ s sz sv (eq.up Subset.rfl H.le)
  have u : ∀ i ∈ V, ∀ j ∈ V, Cost P (4*e) (a+b-(i+j)) →
      (a=i ∧ b=j) ∨ (a=j ∧ b=i) :=
    fun i hi j hj f => uq _ hi _ hj (f.up H.pq (H.le.trans (by unfold nextRad; omega)))
  have h := nonedge ex (mem_filter.mp (mem_sdiff.mp hy).1).2 (mem_filter.mp hz).2 ne t no u
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sub hy, h.2⟩)

end
end Green27.Referee
