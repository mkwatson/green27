/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import SpotProgram.HalfPack
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

/-! Marking an entire short support in each of many rows. This is a
deterministic version of the sampling step, using repeated transversal
selection on disjoint supports. -/
@[expose] public section

namespace Green27.Slots
open Finset
open scoped Classical
noncomputable section
variable {G ι : Type*} [DecidableEq G] {V : Finset G} {d k c q : ℕ}

private lemma mark [Fintype ι] [Nonempty V] (hc : V.card ≤ c*d) (pc : 0 < c)
    (pd : 0 < d) (hq : Fintype.card ι * d^k < 4^q)
    (s : ι → Fin (d^k) → Finset G)
    (sub : ∀ i j, s i j ⊆ V) (sz : ∀ i j, (s i j).card ≤ k)
    (dis : ∀ i a b x, x ∈ s i a → x ∈ s i b → a=b) :
    ∃ P : Finset G, P.card ≤ k*(q*(4*c)) ∧ ∀ i, ∃ j, s i j ⊆ P := by
  induction k with
  | zero =>
    refine ⟨∅, by simp, fun i => ?_⟩
    let j : Fin (d^0) := ⟨0, by simp⟩
    exact ⟨j, by rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (sz i j))]⟩
  | succ k ih =>
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (d^k) × Fin d) ≤ Fintype.card (Fin (d^(k+1))) by
        simp [pow_succ])
    let T (z : ι × Fin (d^k)) (a : Fin d) := s z.1 (f (z.2, a))
    let F (z : ι × Fin (d^k)) := univ.filter fun x : V =>
      ∃ a, T z a = ∅ ∨ x.val ∈ T z a
    have size (z) (_ : z ∈ (univ : Finset (ι × Fin (d^k)))) :
        Fintype.card V ≤ c*(F z).card := by
      by_cases h : ∃ a, T z a = ∅
      · obtain ⟨a, ha⟩ := h
        have eq : F z = univ := eq_univ_of_forall fun _ =>
          mem_filter.mpr ⟨mem_univ _, a, .inl ha⟩
        rw [eq, card_univ]
        exact Nat.le_mul_of_pos_left _ pc
      push Not at h
      choose g hg using fun a => (h a)
      let w (a : Fin d) : V := ⟨g a, sub _ _ (hg a)⟩
      have inj : Function.Injective w := by
        intro a b e
        have e' : g a = g b := congrArg Subtype.val e
        have hm : g a ∈ T z b := e' ▸ hg b
        exact (Prod.mk.inj (f.injective (dis _ _ _ _ (hg a) hm))).2
      have le : d ≤ (F z).card := by
        have sub' : univ.image w ⊆ F z := image_subset_iff.mpr fun a _ =>
          mem_filter.mpr ⟨mem_univ _, a, .inr (hg a)⟩
        simpa [card_image_of_injective _ inj] using card_le_card sub'
      rw [Fintype.card_coe]
      exact hc.trans (Nat.mul_le_mul_left c le)
    have budget : Fintype.card ι*d^k < 4^q :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pd (Nat.le_succ _))) hq
    obtain ⟨D, hD, hit⟩ := Spot.Blueprint.hit_every (I := univ) F size (by simpa using budget)
    have pick (z : ι × Fin (d^k)) :
        ∃ x : V, ∃ a, x ∈ D ∧ (T z a = ∅ ∨ x.val ∈ T z a) := by
      obtain ⟨x, hx, h⟩ := hit z (mem_univ _)
      obtain ⟨a, ha⟩ := (mem_filter.mp h).2
      exact ⟨x, a, hx, ha⟩
    choose x a hx ha using pick
    let b (i : ι) (j : Fin (d^k)) := f (j, a (i, j))
    let u (i : ι) (j : Fin (d^k)) := (s i (b i j)).erase (x (i, j)).val
    have sm (i j) : (u i j).card ≤ k := by
      have h : s i (b i j) = ∅ ∨ (x (i, j)).val ∈ s i (b i j) := ha (i, j)
      unfold u
      rcases h with h|h
      · simp [h]
      have := sz i (b i j)
      rw [card_erase_of_mem h]
      omega
    obtain ⟨P, hP, take⟩ := ih budget u (fun i j => erase_subset _ _ |>.trans (sub i _)) sm
      (fun i j l v h g => (Prod.mk.inj (f.injective
        (dis i (b i j) (b i l) v (mem_erase.mp h).2 (mem_erase.mp g).2))).1)
    refine ⟨P ∪ D.image Subtype.val, (card_union_le _ _).trans ?_, fun i => ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hP (card_image_le.trans hD)
    obtain ⟨j, hj⟩ := take i
    refine ⟨b i j, fun z hz => ?_⟩
    by_cases eq : z = (x (i, j)).val
    · exact mem_union_right _ (mem_image.mpr ⟨_, hx _, eq.symm⟩)
    exact mem_union_left _ (hj (mem_erase.mpr ⟨eq, hz⟩))

def Rich (V : Finset G) (d k : ℕ) (R : Finset G → Prop) :=
  ∀ T : Finset G, T.card ≤ k*d^k →
    ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ k ∧ R S ∧ Disjoint S T

private lemma family {R : Finset G → Prop} (h : Rich V d k R) :
    ∃ s : Fin (d^k) → Finset G, (∀ j, s j ⊆ V) ∧ (∀ j, (s j).card ≤ k) ∧
      (∀ j, R (s j)) ∧ ∀ a b x, x ∈ s a → x ∈ s b → a=b := by
  let F := V.powerset.powerset.filter fun U =>
    (∀ S ∈ U, S.Nonempty ∧ S.card ≤ k ∧ R S) ∧
    (∀ S ∈ U, ∀ T ∈ U, ∀ x ∈ S, x ∈ T → S=T)
  have fe : ∅ ∈ F := by simp [F]
  obtain ⟨U, hu, best⟩ := F.exists_max_image card ⟨_, fe⟩
  obtain ⟨sub, hU, dis⟩ := mem_filter.mp hu
  have uv := mem_powerset.mp sub
  have big : d^k ≤ U.card := by
    by_contra! lt
    have le : (U.biUnion id).card ≤ k*d^k := by
      rw [mul_comm]
      exact (card_biUnion_le_card_mul _ _ k (fun S hS => (hU S hS).2.1)).trans
        (Nat.mul_le_mul_right _ lt.le)
    obtain ⟨S, sv, sn, sk, sr, st⟩ := h _ le
    have sep (T) (ht : T ∈ U) (x) (xs : x ∈ S) (xt : x ∈ T) : False :=
      disjoint_left.mp st xs (mem_biUnion.mpr ⟨T, ht, xt⟩)
    have fresh : S ∉ U := by
      obtain ⟨x, hx⟩ := sn
      exact fun t => sep _ t x hx hx
    have ok : insert S U ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr sv) uv), ?_, ?_⟩
      · intro T ht
        rcases mem_insert.mp ht with rfl|ht
        · exact ⟨sn, sk, sr⟩
        exact hU _ ht
      intro B hb C hc x xb xc
      rcases mem_insert.mp hb with hb1|hb1 <;> rcases mem_insert.mp hc with hc1|hc1
      · exact hb1.trans hc1.symm
      · exact (sep _ hc1 x (hb1 ▸ xb) xc).elim
      · exact (sep _ hb1 x (hc1 ▸ xc) xb).elim
      exact dis _ hb1 _ hc1 _ xb xc
    have := best _ ok
    rw [card_insert_of_notMem fresh] at this
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (d^k)) ≤ Fintype.card U by simpa using big)
  exact ⟨fun j => (g j).val, fun j => mem_powerset.mp (uv (g j).property),
    fun j => (hU _ (g j).property).2.1, fun j => (hU _ (g j).property).2.2,
    fun a b x h1 h2 => g.injective (Subtype.ext (dis _ (g a).property _ (g b).property x h1 h2))⟩

theorem supports (V : Finset G) (I : Finset ι) (R : ι → Finset G → Prop)
    (hc : V.card ≤ c*d) (pc : 0 < c) (pd : 0 < d) (hq : I.card*d^k < 4^q) :
    ∃ P : Finset G, P.card ≤ k*(q*(4*c)) ∧ ∀ i ∈ I,
      (∃ S ⊆ P, R i S) ∨ ∃ T : Finset G, T.card ≤ k*d^k ∧
        ∀ S ⊆ V, S.Nonempty → S.card ≤ k → R i S → ¬Disjoint S T := by
  by_cases hn : V.Nonempty
  case neg =>
    refine ⟨∅, by simp, fun i _ => .inr ⟨∅, by simp, ?_⟩⟩
    exact fun _ sub ne => (hn (ne.mono sub)).elim
  have : Nonempty V := hn.to_subtype
  let J := I.filter fun i => Rich V d k (R i)
  choose s sub sz good dis using fun i : J => family (mem_filter.mp i.property).2
  obtain ⟨P, hp, hit⟩ := mark hc pc pd
    (show Fintype.card J*d^k < 4^q by
      rw [Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le _ _)) hq)
    (fun i => s i) sub sz dis
  refine ⟨P, hp, fun i hi => ?_⟩
  by_cases h : Rich V d k (R i)
  · let a : J := ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨j, hj⟩ := hit a
    exact .inl ⟨_, hj, good a j⟩
  right
  unfold Rich at h
  push Not at h
  exact h

end
end Green27.Slots
