/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Binary
public import HFold.Signed
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section
namespace Green27.Groups
open Finset Real Half Tableaux
open scoped Pointwise Classical
noncomputable section
section Abelian
variable {G : Type*} [AddCommGroup G] {S : Finset G}

lemma Balanced.shift (h : Balanced S) (ne : S.Nonempty) :
    ∃ V : Finset G, 0 ∈ V ∧ Balanced V ∧ V.card = S.card := by
  obtain ⟨a, ha⟩ := ne
  let f (x : G) := x-a
  refine ⟨S.image f, mem_image.mpr ⟨a,ha,sub_self a⟩, ?_,
    card_image_of_injective _ (fun x y e => sub_left_inj.mp e)⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨y, hy, z, hz, e, n⟩ := h u hu
  exact ⟨_, mem_image_of_mem f hy, _, mem_image_of_mem f hz,
    by unfold f; rw [← add_sub_add_comm, e, add_sub_add_comm],
    fun k => n (sub_left_inj.mp k)⟩

lemma Balanced.closed (h : Balanced S) : Hankel.Closed S S := by
  intro a ha b hb
  by_cases e : a = b
  · subst b; exact h _ ha
  exact ⟨b,hb,a,ha,add_comm _ _,e⟩

lemma Balanced.orbit [Finite G] (h : Balanced S) (ne : S.Nonempty) {n : ℕ} (l : S.card ≤ n) :
    q G ≤ ((1+n) • S).card := by
  rw [add_nsmul]
  exact Hankel.orbit_order ne ne h.closed (by decide)
    (by rw [one_nsmul, Nat.choose_one_right]; omega)

/-- Binary normalization for a smallest translated balanced set. -/
theorem binary_lower [Finite G] (ne : S.Nonempty) (h : Balanced S) :
    q G ≤ 2^(S.card-1) := by
  let E (n : ℕ) := ∃ V : Finset G, 0 ∈ V ∧ Balanced V ∧ V.card = n
  have ex : ∃ n, E n := ⟨_, h.shift ne⟩
  obtain ⟨V, zero, hv, sz⟩ := Nat.find_spec ex
  have vs := sz.le.trans (Nat.find_min' ex (h.shift ne))
  let edge (x y : G) := ∃ z ∈ V, x+x=y+z ∧ x ≠ y
  have leave : ∀ U ⊆ V, U.Nonempty → (0:G) ∉ U → 0 ∉ U →
      ∃ x ∈ U, ∃ y ∈ V, y ∉ U ∧ edge x y := by
    intro U sub un zn _
    by_contra! bad
    have bal : Balanced U := by
      intro x hx
      obtain ⟨y,hy,z,hz,eq,xy⟩ := hv x (sub hx)
      have xz : x ≠ z := fun e => xy (add_right_cancel (eq.trans (by rw [e])))
      exact ⟨y, Classical.byContradiction fun no => bad _ hx _ hy no ⟨z,hz,eq,xy⟩,
        z, Classical.byContradiction fun no => bad _ hx _ hz no ⟨y,hy,eq.trans (add_comm _ _),xz⟩,
        eq,xy⟩
    have lt := card_lt_card (show U ⊂ V from ⟨sub,fun back => zn (back zero)⟩)
    have small := Nat.find_min' ex (bal.shift un)
    omega
  obtain ⟨f, steps⟩ := Half.distances edge leave
  let d := V.sup f + 1
  let w (x : G) := 7^(d-f x)
  let k (x : G) : ℕ := if x=0 then 1 else 2
  have hw (x : G) : w x ≤ 7^d := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have rules : ∀ x ∈ V, x ∉ ({0} : Finset G) →
      ∃ y ∈ V, Arrow V ∅ (k x) 0 x y ∧ k x*w x < w y := by
    intro x hx nx
    have xn : x ≠ 0 := by simpa using nx
    obtain ⟨y,hy,⟨z,hz,e,_⟩,eq⟩ := steps x hx xn xn
    rw [show k x = 2 from ite_eq_right xn]
    refine ⟨y,hy,⟨z,by simpa,?_⟩,?_⟩
    · rw [two_nsmul, e, sub_self]; exact Cost.zero _ _
    have fd : f x ≤ d := (Finset.le_sup hx : f x ≤ V.sup f).trans (Nat.le_succ _)
    change 2*7^(d-f x) < 7^(d-f y)
    rw [show d-f y=d-f x+1 by omega, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have kz (x) : 0 < k x := by unfold k; split <;> decide
  have sub : (1+V.card) • V ⊆ Mixed.box V k := by
    intro a ha
    obtain ⟨b, cap, r, hr, cost⟩ := Mixed.positive_digits kz w hw rules ha
    have zr : signed ({0} : Finset G) = 0 := by ext; simp [signed]
    rw [zr, smul_zero, mem_zero] at hr
    simp only [Cost, mul_zero, zero_smul, mem_zero, sub_eq_zero, hr, add_zero] at cost
    rw [cost]
    exact Mixed.box_mem cap
  apply (hv.orbit ⟨_,zero⟩ le_rfl).trans ((card_le_card sub).trans ((Mixed.box_card V k).trans ?_))
  rw [← mul_prod_erase _ _ zero, show k 0 = 1 by simp [k], one_mul]
  have eq : ∏ x ∈ V.erase 0, k x = ∏ _x ∈ V.erase 0, (2:ℕ) :=
    prod_congr rfl (fun _ hx => ite_eq_right (mem_erase.mp hx).1)
  rw [eq, prod_const, card_erase_of_mem zero]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right vs 1)

end Abelian

def Squares {G : Type*} [Group G] (A : Finset G) :=
  ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x*x = y*z ∧ x ≠ y

lemma squares_comm {G : Type*} [CommGroup G] [Finite G] {A : Finset G}
    (ne : A.Nonempty) (sq : Squares A) : q G ≤ 2^(A.card-1) := by
  let f : G → Additive G := Additive.ofMul
  have h : Balanced (A.image f) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,z,hz,e,n⟩ := sq x hx
    exact ⟨_,mem_image_of_mem f hy,_,mem_image_of_mem f hz,congrArg f e,
      fun t => n (congrArg Additive.toMul t)⟩
  have r := binary_lower (ne.image f) h
  unfold q at *
  rw [Nat.card_congr Additive.toMul, card_image_of_injective _ Additive.ofMul.injective] at r
  exact r

/-- A unique projected square traps all its replacements in one central coset. -/
theorem nilpotent_squares (G : Type*) [Group G] [Group.IsNilpotent G] :
    ∀ [Finite G], ∀ A : Finset G, A.Nonempty → Squares A → q G ≤ 2^(A.card-1) := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => ∀ [Finite G], ∀ A : Finset G, A.Nonempty → Squares A →
      q G ≤ 2^(A.card-1)) G ?_ ?_
  · intro G _ _ _ A ne sq
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,_,_,_,_,n⟩ := sq x hx
    exact (n (Subsingleton.elim _ _)).elim
  · intro G _ _ ih _ A ne sq
    let H := Subgroup.center G
    let f := QuotientGroup.mk' H
    by_cases ok : Squares (A.image f)
    · obtain ⟨u,hu⟩ := ne.image f
      obtain ⟨v,_,_,_,_,uv⟩ := ok u hu
      have two : 1 < Nat.card (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mpr ⟨u,v,uv⟩
      exact (Nat.minFac_le_of_dvd (Nat.minFac_prime two.ne').two_le
        ((Nat.minFac_dvd _).trans H.card_quotient_dvd_card)).trans
          ((ih _ (ne.image f) ok).trans (Nat.pow_le_pow_right (by decide)
            (Nat.sub_le_sub_right card_image_le _)))
    unfold Squares at ok
    push Not at ok
    obtain ⟨u, hu, only⟩ := ok
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    let _ : CommGroup H := { H.toGroup with
      mul_comm := fun x y => Subtype.ext ((Subgroup.mem_center_iff.mp y.property) x.val) }
    let _ := Fintype.ofFinite H
    let U := univ.filter fun x : H => a*x.val ∈ A
    have un : U.Nonempty := ⟨1, by simp [U,ha]⟩
    have size : U.card ≤ A.card := card_le_card_of_injOn (fun x : H => a*x.val)
      (fun _ hx => (mem_filter.mp hx).2) (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e))
    have bal : Squares U := by
      intro x hx
      obtain ⟨b,hb,c,hc,e,n⟩ := sq _ (mem_filter.mp hx).2
      have fx : f x.val = 1 := (QuotientGroup.eq_one_iff _).mpr x.property
      have eq : f a * f a = f b * f c := by simpa [map_mul,fx] using congrArg f e
      have ab := only _ (mem_image_of_mem f hb) _ (mem_image_of_mem f hc) eq
      have ac : f a = f c := mul_left_cancel (eq.trans (by rw [ab]))
      have lift (b : G) (e : f a = f b) : a⁻¹*b ∈ H := by
        apply (QuotientGroup.eq_one_iff _).mp
        change f (a⁻¹*b) = 1
        simp [e]
      let y : H := ⟨a⁻¹*b,lift b ab⟩
      let z : H := ⟨a⁻¹*c,lift c ac⟩
      have ay : a*y.val = b := by simp [y]
      have az : a*z.val = c := by simp [z]
      have prod (i j : H) : a*i.val*(a*j.val) = a*a*(i.val*j.val) := by
        have com := (Subgroup.mem_center_iff.mp i.property) a
        rw [← mul_assoc, mul_assoc a i.val, ← com, ← mul_assoc, mul_assoc]
      refine ⟨y,mem_filter.mpr ⟨mem_univ _,by rwa [ay]⟩,z,
        mem_filter.mpr ⟨mem_univ _,by rwa [az]⟩,?_,fun h => n (by rw [h,ay])⟩
      rw [← ay, ← az, prod, prod] at e
      exact Subtype.ext (mul_left_cancel e)
    obtain ⟨x,hx⟩ := un
    obtain ⟨y,_,_,_,_,xy⟩ := bal x hx
    have two : 1 < Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr ⟨x,y,xy⟩
    exact (Nat.minFac_le_of_dvd (Nat.minFac_prime two.ne').two_le
      ((Nat.minFac_dvd _).trans H.card_subgroup_dvd_card)).trans
        ((squares_comm ⟨x,hx⟩ bal).trans
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right size _)))

theorem nilpotent_min (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G]
    (h : 1 < Nat.card G) : q G ≤ 2^(orderedMin G-1) := by
  obtain ⟨A,eq,sz,rep⟩ := product_attained h
  rw [←eq]
  exact nilpotent_squares G A (card_pos.mp (by omega)) (fun x hx => rep x hx x hx)

end
end Green27.Groups
