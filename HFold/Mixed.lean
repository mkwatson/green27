/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.CoverCycles

/-! Mixed substitution lengths. A single exceptional root suffices inside a
minimal closed class. All separation tests use the same denominator bound. -/
@[expose] public section

namespace Green27.Mixed
open Finset Half Extremal Tableaux Cover
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {U V P R : Finset G} {x a : G} {d L : ℕ} {k : G → ℕ}

lemma denominator (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6)
    (hd : 0 < d) (small : U.card < d) (nz : 0 ∉ U)
    (ha : a ∈ U) (hx : x ∈ U)
    (esc : ∀ W ⊆ U, W.Nonempty → a ∉ W → 0 ∉ W →
      ∃ z ∈ W, ∃ b ∈ U, b ∉ W ∧ Arrow U P (k z) L z b) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 6^d ∧ Cost P (2*(6^d*7^d*L)) (j • (x-a)) := by
  obtain ⟨R, ar, zr, size, w, hw, rules⟩ := cut_levels_base _ hd (by decide : 6 < 7) esc
  have sr : R.card ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left d (show 3 ≤ R.card by omega)
    omega
  have inside (z) (hz : z ∈ U) (ne : z ≠ a) : z ∉ R := by
    intro hr
    have az : a ≠ 0 := by rintro rfl; contradiction
    have zz : z ≠ 0 := by rintro rfl; contradiction
    have sub : ({z, a, 0} : Finset G) ⊆ R := insert_subset hr
        (insert_subset ar (singleton_subset_iff.mpr zr))
    have h := (card_le_card sub).trans sr
    simp [ne, zz, az] at h
  let N := 6^d
  let T := N*7^d*L
  have make (i : Fin (N+1)) :
      ∃ s : Multiset G, s.card=N ∧ (∀ z ∈ s, z ∈ U) ∧
      (∀ z ∈ U, z ≠ a → s.count z < k z) ∧
      Cost P T (i.val • (x-a)-(s.sum-N • a)) := by
    let m := Multiset.replicate i.val x + Multiset.replicate (N-i.val) a
    have le : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have sz : m.card=N := by simp [m, Nat.add_sub_of_le le]
    have sub : ∀ z ∈ m, z ∈ U := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h|h
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ hx
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ ha
    obtain ⟨s, hc, hs, cap, e⟩ := normal_mixed lo w hw (fun z hz nz => by
      obtain ⟨y, hy, e, up⟩ := rules z hz nz
      exact ⟨y, hy, e, lt_of_le_of_lt (Nat.mul_le_mul_right _
          (hi z)) up⟩) (N*7^d) m sub sz (by omega)
    refine ⟨s, hc, hs, fun z hz ne => cap z (inside z hz ne), ?_⟩
    rw [show i.val • (x-a)-(s.sum-N • a)=m.sum-s.sum by
      simp only [m, Multiset.sum_add, Multiset.sum_replicate, smul_sub]
      nth_rw 1 [show N • a = i.val • a + (N-i.val) • a by rw [← add_smul, Nat.add_sub_of_le le]]
      abel]
    exact e
  choose s hc hs cap e using make
  let f (i : Fin (N+1)) (z : U) : Fin 6 :=
    ⟨(s i).count z.val % 6, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) small.le))
  have same : (s i).sum-N • a = (s j).sum-N • a := by
    have u (b) := centered _ (hs b) a
    simp only [hc] at u
    rw [u, u]
    apply sum_congr rfl
    intro z hz
    by_cases h : z=a
    · simp [h]
    have eq' := congrArg Fin.val (congrFun eq ⟨z, hz⟩)
    simp only [f, Nat.mod_eq_of_lt ((cap i z hz h).trans_le (hi z)),
        Nat.mod_eq_of_lt ((cap j z hz h).trans_le (hi z))] at eq'
    rw [eq']
  have diff := (e i).minus (e j)
  rw [same, sub_sub_sub_cancel_right] at diff
  have decr (l k : ℕ) (le : k ≤ l) : (l-k) • (x-a) = l • (x-a) - k • (x-a) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_smul, Nat.sub_add_cancel le]
  rw [two_mul]
  rcases lt_or_gt_of_ne ne with h|h
  · have lt : i.val < j.val := h
    refine ⟨j.val-i.val, by omega, show j.val-i.val ≤ N by omega, ?_⟩
    rw [decr _ _ lt.le]
    exact diff.rev
  have lt : j.val < i.val := h
  refine ⟨i.val-j.val, by omega, show i.val-j.val ≤ N by omega, ?_⟩
  rw [decr _ _ lt.le]
  exact diff

/-- A trap is closed under every output of every available rule. -/
def Links (k : G → ℕ) (V P : Finset G) (L : ℕ) (x y : G) := y ∈ V ∧ Arrow V P (k x) L x y

lemma powers (hi : ∀ x, k x ≤ 6) (hd : 0 < d) (zero : (0:G) ∈ V)
    (big : ∀ U ⊆ V \ R, U.Nonempty → Trap (Links k V P L) U → d ≤ U.card) :
    ∃ B : Finset G, d*B.card ≤ 2*V.card + d*(R.card+2) ∧
    ∃ w : G → ℕ, (∀ x, w x ≤ 7^d) ∧
      ∀ x ∈ V, x ∉ B → ∃ y ∈ V, Arrow V P (k x) L x y ∧ k x*w x < w y := by
  obtain ⟨B, hb, hit⟩ := trap_roots _ _ big
  let E := fun x y => (x ∈ B ∪ R ∧ y=0) ∨ Arrow V P (k x) L x y
  have leave : ∀ U ⊆ V, U.Nonempty → (0:G) ∉ U → 0 ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b := by
    intro U sub un nz _
    by_contra! no
    have out (x) (hx : x ∈ U) : x ∉ B ∪ R := fun h => no _ hx _ zero nz (.inl ⟨h, rfl⟩)
    have ct : Trap (Links k V P L) U := fun x hx y h => Classical.byContradiction fun ny =>
      no _ hx _ h.1 ny (.inr h.2)
    obtain ⟨a, ha, h⟩ := hit U (fun x hx => mem_sdiff.mpr
      ⟨sub hx, fun h => out _ hx (mem_union_right _ h)⟩) un ct
    exact out _ ha (mem_union_left _ h)
  obtain ⟨F, _, _, sz, w, hw, steps⟩ := cut_levels_base E hd (by decide : 6 < 7) leave
  refine ⟨F ∪ (B ∪ R), ?_, w, hw, fun x hx no => ?_⟩
  · have h := Nat.mul_le_mul_left d ((card_union_le F (B ∪ R)).trans
      (Nat.add_le_add_left (card_union_le B R) _))
    simp only [mul_add] at h ⊢
    have := hb.trans (card_le_card (show V \ R ⊆ V from sdiff_subset))
    omega
  obtain ⟨y, hy, e, up⟩ := steps x hx (fun h => no (mem_union_left _ h))
  exact ⟨y, hy, e.resolve_left (fun h => no (mem_union_right _ h.1)),
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hi x)) up⟩

lemma restrict_rule (ct : Trap (Links k V P L) U) (xU : x ∈ U)
    (link : Links k V P L x a) : Arrow U P (k x) L x a := by
  obtain ⟨ha, w, hw, err⟩ := link
  refine ⟨w, ?_, err⟩
  by_contra hn
  obtain ⟨z, hz, nz, b, hb, rfl⟩ := outsider hw hn
  have pos : 0 < k x - 1 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_smul, mem_zero] at hw
    exact hn (by rw [Nat.eq_zero_of_le_zero h, zero_smul, mem_zero]; exact hw)
  apply nz
  apply ct _ xU z
  refine ⟨hz, b+a, ?_, ?_⟩
  · have hm := add_mem_add hb ha
    rwa [← succ_nsmul, Nat.sub_add_cancel pos] at hm
  rwa [show z+(b+a)=a+(z+b) by abel]

lemma trap_size (lo : ∀ x, 0 < k x) (hi : ∀ x, k x ≤ 6) (hd : 0 < d) (zr : (0:G) ∈ R)
    (move : ∀ x ∈ V \ R, ∃ y, y ≠ x ∧ Links k V P L x y)
    (far : ∀ x ∈ V \ R, ∀ a ∈ V, x ≠ a → ∀ j : ℕ, 0 < j → j ≤ 6^d →
      ¬ Cost P (2*(6^d*7^d*L)) (j • (x-a)))
    (U) (hu : U ⊆ V \ R) (un : U.Nonempty) (ct : Trap (Links k V P L) U) : d ≤ U.card := by
  let E := Links k V P L
  let F := U.powerset.filter fun W => W.Nonempty ∧ Trap E W
  obtain ⟨W, hw, hm⟩ := F.exists_min_image card
    ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, un, ct⟩⟩
  obtain ⟨sw, ⟨x, hx⟩, wc⟩ := mem_filter.mp hw
  have wu := mem_powerset.mp sw
  have xv := hu (wu hx)
  obtain ⟨a, ne, h⟩ := move x xv
  have ha := wc x hx a h
  apply le_trans _ (card_le_card wu)
  by_contra! sm
  have nz : 0 ∉ W := fun h => (mem_sdiff.mp (hu (wu h))).2 zr
  apply False.elim
  have esc : ∀ J ⊆ W, J.Nonempty → a ∉ J → (0:G) ∉ J →
      ∃ z ∈ J, ∃ b ∈ W, b ∉ J ∧ Arrow W P (k z) L z b := by
    intro J sub jn aj _
    by_contra! no
    have jc : Trap E J := fun z hz b l => Classical.byContradiction fun n =>
      no z hz b (wc _ (sub hz) _ l) n (restrict_rule wc (sub hz) l)
    have le := hm J (mem_filter.mpr ⟨mem_powerset.mpr (sub.trans wu), jn, jc⟩)
    exact aj (eq_of_subset_of_card_le sub le ▸ ha)
  obtain ⟨j, hj, b, e⟩ := denominator lo hi hd sm nz ha hx esc
  exact far _ xv _ h.1 ne.symm _ hj b e

end
end Green27.Mixed
