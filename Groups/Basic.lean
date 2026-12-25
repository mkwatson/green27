/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Statements
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
namespace Green27.Groups
open Finset Real
noncomputable section

lemma leastPrime (G : Type*) [Finite G] [Nonempty G] (h : 1 < Nat.card G) :
    (q G).Prime := Nat.minFac_prime h.ne'

lemma prime_embedding (G : Type*) [AddGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (dvd : p ∣ Nat.card G) :
    ∃ f : ZMod p →+ G, Function.Injective f := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p dvd
  let H := AddSubgroup.zmultiples g
  have hc : Nat.card H = p := (Nat.card_zmultiples g).trans hg
  rw [← hc]
  let e := zmodAddCyclicAddEquiv (G := H) inferInstance
  exact ⟨H.subtype.comp e.toAddMonoidHom, H.subtype_injective.comp e.injective⟩

lemma transfer {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Injective f) {A : Finset G} (ha : NoUniqueSums A) :
    ∃ B : Finset H, B.card = A.card ∧ NoUniqueSums B := by
  classical
  refine ⟨A.image f, card_image_of_injective _ hf, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha₁, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  obtain ⟨c, hc, d, hd, eq, ne⟩ := ha a ha₁ b hb
  refine ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hd, by
    rw [← map_add, ← map_add, eq], ?_⟩
  simpa only [hf.eq_iff] using ne

theorem attained (G : Type*) [AddCommGroup G] [Finite G] (h : 3 ≤ Nat.card G) :
    ∃ A : Finset G, A.card = Green27.minimum G ∧ 2 ≤ A.card ∧ NoUniqueSums A := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← card_univ] at h
  have witness : NoUniqueSums (univ : Finset G) := by
    intro a _ b _
    have ex : (univ \ {a,b} : Finset G).Nonempty := by
      have := card_le_two (a := a) (b := b)
      rw [← card_pos, card_sdiff_of_subset (subset_univ _)]
      omega
    obtain ⟨c, hc⟩ := ex
    have ne : c ≠ a ∧ c ≠ b := by simpa using (mem_sdiff.mp hc).2
    exact ⟨c, mem_univ _, a+b-c, mem_univ _, by abel,
      fun t => t.elim (fun e => ne.1 e.1.symm) (fun e => ne.2 e.2.symm)⟩
  obtain ⟨A, eq, sz, nus⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ A : Finset G,
    A.card = n ∧ 2 ≤ n ∧ NoUniqueSums A}) ⟨_, univ, rfl, by omega, witness⟩
  exact ⟨A, eq, eq.symm ▸ sz, nus⟩

lemma min_le {G : Type*} [AddCommGroup G] {A : Finset G} (sz : 2 ≤ A.card)
    (nus : NoUniqueSums A) : Green27.minimum G ≤ A.card := Nat.sInf_le ⟨A, rfl, sz, nus⟩

end
end Green27.Groups
