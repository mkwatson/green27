/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import HFold.Actual

@[expose] public section

/-! Removing single names. When two double names are used, the short
alternative from matching must use actual positions. Repeating a large
letter twice without checking its multiplicity would be invalid. -/
namespace Green27.Referee
open Finset Half Slots Tableaux Cover
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A Z W S T P Q : Finset G} {m r e q : ℕ} {a b c x y z u v : G}

lemma split_two {w : Multiset G} (small : w.card ≤ 2)
    (sub : w ≤ ({a, b, u, v} : Multiset G))
    (ha : a ∈ W) (hb : b ∈ Z) (hu : u ∈ W) (hv : v ∈ Z)
    (zero : 0 ∈ W) (wz : W ⊆ Z) :
    w.sum ∈ W+Z ∨ w.sum=b+v := by
  have covered (i) (hi : i ∈ w) : i ∈ Z := by
    have h := Multiset.mem_of_le sub hi
    simp at h
    rcases h with rfl | rfl | rfl | rfl
    · exact wz ha
    · exact hb
    · exact wz hu
    exact hv
  interval_cases h : w.card
  · rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero]
    exact .inl (by simpa using add_mem_add zero (wz zero))
  · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp h
    exact .inl (by simpa using add_mem_add zero (covered i (by simp)))
  by_cases g : ∃ i ∈ w, i ∈ W
  · obtain ⟨i, hi, iw⟩ := g
    obtain ⟨l, rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.card_cons] at h
    obtain ⟨j, rfl⟩ := Multiset.card_eq_one.mp (show l.card=1 by omega)
    exact .inl (by simpa using add_mem_add iw (covered j (by simp)))
  have le : w ≤ ({b, v} : Multiset G) := by
    apply Multiset.le_iff_count.mpr
    intro i
    by_cases hi : i ∈ w
    · have ia : a ≠ i := fun e => g ⟨i, hi, e ▸ ha⟩
      have iu : u ≠ i := fun e => g ⟨i, hi, e ▸ hu⟩
      simpa [Multiset.count_cons, ia, iu, Ne.symm ia, Ne.symm iu]
        using Multiset.le_iff_count.mp sub i
    simp [hi]
  rw [Multiset.eq_of_le_of_card_le le (by simpa using h.ge)]
  exact .inr (by simp)

structure Outside (W Z S P Q : Finset G) (r : ℕ) (x y : G) : Prop where
  zero : 0 ∈ W
  wz : W ⊆ Z
  pq : P ⊆ Q
  sx : Avoid Q (outer r) (W+Z) x
  sy : Avoid Q (outer r) (W+Z) y
  iso : Isolated S Q (outer r) y

lemma Outside.far (H : Outside W Z S P Q r x y)
    (hz : z ∈ Z) : ¬ Cost Q (2*r+5) (y-z) :=
  fun h => H.sy z (by simpa using add_mem_add H.zero hz) (h.up Subset.rfl (by unfold outer; omega))

lemma Outside.start (H : Outside W Z S P Q r x y)
    (hz : z ∈ Z) : ¬ Cost Q (2*r+5) (x-z) :=
  fun h => H.sx z (by simpa using add_mem_add H.zero hz) (h.up Subset.rfl (by unfold outer; omega))

lemma Outside.single (H : Outside W Z S P Q r x y)
    (hz : z ∈ S) (ne : z ≠ y) : ¬ Cost Q (2*r+5) (y-z) :=
  fun h => ne (H.iso z hz (h.up Subset.rfl (by unfold outer; omega))).symm

def StepTest (Z S P Q : Finset G) (r q : ℕ) (x y : G) :=
  ∀ s : Multiset G, s.card=q → (∀ i ∈ s, i ∈ Z ∪ S) → Cost P r (x+y-s.sum) →
    Occurs Q (2*r+5) s y ∨ ∃ w ≤ s, w.card+2 ≤ q ∧ Cost Q (2*r+5) (x-w.sum)

lemma Outside.two (H : Outside W Z S P Q r x y) (h : StepTest Z S P Q r 2 x y)
    (hu : u ∈ S) (hv : v ∈ S) (nu : u ≠ y) (nv : v ≠ y)
    (eq : Cost P r (x+y-(u+v))) : False := by
  rcases h {u, v} (by simp) (by simp [hu, hv]) (by simpa using eq) with
    ⟨i, hi, c⟩|⟨w, _, sz, c⟩
  · simp at hi
    rcases hi with rfl|rfl
    · exact H.single hu nu c
    exact H.single hv nv c
  rw [Multiset.card_eq_zero.mp (by omega : w.card=0), Multiset.sum_zero] at c
  exact H.start (H.wz H.zero) c

lemma Outside.three (H : Outside W Z S P Q r x y) (h : StepTest Z S P Q r 3 x y)
    (hu : u ∈ W+Z) (hv : v ∈ S) (nv : v ≠ y)
    (eq : Cost P r (x+y-(u+v))) : False := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_add.mp hu
  rcases h {i, j, v} (by simp) (by simp [H.wz hi, hj, hv]) (by simpa [add_assoc] using eq) with
    ⟨a, ha, c⟩|⟨w, le, sz, c⟩
  · simp at ha
    rcases ha with rfl|rfl|rfl
    · exact H.far (H.wz hi) c
    · exact H.far hj c
    exact H.single hv nv c
  by_cases z : w.card=0
  · rw [Multiset.card_eq_zero.mp z, Multiset.sum_zero] at c
    exact H.start (H.wz H.zero) c
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp (show w.card=1 by omega)
  have ha := Multiset.mem_of_le le (show a ∈ ({a} : Multiset G) by simp)
  rw [Multiset.sum_singleton] at c
  simp at ha
  rcases ha with rfl|rfl|rfl
  · exact H.start (H.wz hi) c
  · exact H.start hj c
  have g := (eq.up H.pq le_rfl).minus c
  rw [show x+y-(i+j+a)-(x-a)=y-(i+j) by abel] at g
  exact H.sy _ (add_mem_add hi hj) (g.up Subset.rfl (by unfold outer; omega))

lemma Outside.four (H : Outside W Z S P Q r x y) (h : StepTest Z S P Q r 4 x y)
    (hu : u ∈ W+Z) (hv : v ∈ W+Z)
    (eq : Cost P r (x+y-(u+v))) : False := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_add.mp hu
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_add.mp hv
  rcases h {i, j, k, l} (by simp) (by simp [H.wz hi, hj, H.wz hk,
      hl]) (by simpa [add_assoc] using eq) with
    ⟨a, ha, c⟩|⟨w, le, sz, c⟩
  · simp at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact H.far (H.wz hi) c
    · exact H.far hj c
    · exact H.far (H.wz hk) c
    exact H.far hl c
  rcases split_two (by omega) le hi hj hk hl H.zero H.wz with g|g
  · exact H.sx _ g (c.up Subset.rfl (by unfold outer; omega))
  rw [g] at c
  have d := (eq.up H.pq le_rfl).minus c
  rw [show x+y-(i+j+(k+l))-(x-(j+l))=y-(i+k) by abel] at d
  exact H.sy _ (add_mem_add hi (H.wz hk)) (d.up Subset.rfl (by unfold outer; omega))

end
end Green27.Referee
