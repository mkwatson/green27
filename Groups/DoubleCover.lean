/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.Nilpotent
public import Groups.Abelian

@[expose] public section
namespace Green27.Groups
open Finset Real
open scoped Classical
noncomputable section
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {f : G →+ H}

structure TwoSheet (f : G →+ H) : Prop where
  onto : Function.Surjective f
  pair : ∃ t : G, t ≠ 0 ∧ ∀ u : G, f u = 0 ↔ u = 0 ∨ u = t

theorem double_cover (G : Type*) [AddCommGroup G] [Finite G] (even : 2 ∣ Nat.card G) :
    ∃ K : AddSubgroup G, Nat.card (G ⧸ K) = Nat.card G / 2 ∧
      TwoSheet (QuotientAddGroup.mk' K) := by
  obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card' 2 even
  let K := AddSubgroup.zmultiples t
  have c : Nat.card K = 2 := (Nat.card_zmultiples t).trans ht
  have nz : t ≠ 0 := fun e => by simp [e] at ht
  have mem : t ∈ K := AddSubgroup.mem_zmultiples _
  have size := K.card_eq_card_quotient_mul_card_addSubgroup
  rw [c] at size
  refine ⟨K, by omega, QuotientAddGroup.mk'_surjective _, t, nz, ?_⟩
  intro x
  change (x : G ⧸ K) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨fun hx => ?_, by rintro (rfl|rfl); exact K.zero_mem; exact mem⟩
  let a : K := ⟨t,mem⟩
  have an : a ≠ 0 := fun e => nz (congrArg Subtype.val e)
  let _ := Fintype.ofFinite K
  have full : ({0,a} : Finset K) = univ := eq_univ_of_card _ (by
    rw [← Nat.card_eq_fintype_card, c]; simp [an.symm])
  have b : (⟨x,hx⟩ : K) ∈ ({0,a} : Finset K) := by rw [full]; exact mem_univ _
  exact (mem_insert.mp b).imp (fun e => congrArg Subtype.val e)
    (fun e => congrArg Subtype.val (mem_singleton.mp e))

lemma TwoSheet.fibre (cover : TwoSheet f) {x y z : G} (ne : x ≠ y) (eq : f x = f y)
    (hz : f z = f y) : z = x ∨ z = y := by
  obtain ⟨t, _, h⟩ := cover.pair
  have a := ((h (x-y)).mp (by rw [map_sub, eq, sub_self])).resolve_left (sub_ne_zero.mpr ne)
  rcases (h (z-y)).mp (by rw [map_sub, hz, sub_self]) with b|b
  · exact .inr (sub_eq_zero.mp b)
  exact .inl (sub_left_inj.mp (b.trans a.symm))

/-- A fibre of size one has a unique double, and a fibre of size two has a
unique mixed sum. Either sum forces the image point to have a midpoint rule. -/
theorem TwoSheet.project (cover : TwoSheet f) {A : Finset G} (nus : NoUniqueSums A) :
    Balanced (A.image f) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,ab,uniq⟩ : ∃ b ∈ A, f b = f a ∧
      ∀ u ∈ A, ∀ v ∈ A, a+b=u+v → f u=f a → (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
    by_cases h : ∃ b ∈ A, f b = f a ∧ b ≠ a
    · obtain ⟨b,hb,e,n⟩ := h
      refine ⟨b,hb,e,?_⟩
      intro u _ v _ eq ue
      rcases cover.fibre n e ue with rfl|rfl
      · exact .inr ⟨add_right_cancel (eq.trans (add_comm _ _)),rfl⟩
      exact .inl ⟨rfl,add_left_cancel eq⟩
    refine ⟨a,ha,rfl,?_⟩
    intro u hu v _ eq ue
    have e : u = a := Classical.byContradiction fun n => h ⟨u,hu,ue,n⟩
    subst u
    exact .inl ⟨rfl,add_left_cancel eq⟩
  obtain ⟨u,hu,v,hv,eq,n⟩ := nus a ha b hb
  refine ⟨_,mem_image_of_mem f hu,_,mem_image_of_mem f hv,?_,
    fun e => n (uniq _ hu _ hv eq e.symm)⟩
  simpa only [map_add,ab] using congrArg f eq

theorem TwoSheet.lift (cover : TwoSheet f) {S : Finset H} (ne : S.Nonempty)
    (bal : Balanced S) : Green27.minimum G ≤ 2*S.card := by
  obtain ⟨t, nz, kt⟩ := cover.pair
  have ft := (kt t).mpr (.inr rfl)
  choose a ha using cover.onto
  let A := S.image a ∪ S.image fun s => a s+t
  have mem (x) : x ∈ A ↔ f x ∈ S := by
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        rwa [ha]
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      rwa [map_add,ft,add_zero,ha]
    intro hx
    rcases (kt (x-a (f x))).mp (by rw [map_sub,ha,sub_self]) with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨_,hx,(sub_eq_zero.mp e).symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,hx,by
      rw [← e,add_sub_cancel]⟩)
  obtain ⟨s,hs⟩ := ne
  have size : 1 < A.card := one_lt_card.mpr ⟨a s, (mem _).mpr (by rwa [ha]), a s+t,
    (mem _).mpr (by rwa [map_add,ha,ft,add_zero]), by simp [nz]⟩
  refine (min_le size ?_).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm))
  intro x hx y hy
  by_cases e : f x = f y
  · obtain ⟨u,hu,v,hv,eq,n⟩ := bal _ ((mem _).mp hx)
    have h : f (x+y-a u) = v := by rw [map_sub,map_add,ha,← e,eq,add_sub_cancel_left]
    refine ⟨a u,(mem _).mpr (by rwa [ha]),x+y-a u,(mem _).mpr (by rwa [h]),
      by abel,?_⟩
    rintro (⟨p,_⟩|⟨_,p⟩)
    · exact n ((congrArg f p).trans (ha u))
    exact n (e.trans ((congrArg f p).trans (ha u)))
  refine ⟨x+t,(mem _).mpr (by rw [map_add,ft,add_zero]; exact (mem _).mp hx),
    y-t,(mem _).mpr (by rw [map_sub,ft,sub_zero]; exact (mem _).mp hy), by abel, ?_⟩
  rintro (⟨p,_⟩|⟨_,p⟩)
  · exact nz (add_left_cancel (by simpa using p.symm : x+t=x+0))
  exact e (by simpa [ft] using (congrArg f p).symm)

theorem three_lower [Finite G] {A : Finset G} (sz : 2 ≤ A.card) (ok : NoUniqueSums A) :
    3 ≤ A.card ∧ (A.card = 3 → 3 ∣ Nat.card G) := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp sz
  have different {u v a b : G} (e : u+v=a+b)
      (n : ¬ ((u=a ∧ v=b) ∨ (u=b ∧ v=a))) : a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v := by
    constructor
    · rintro rfl; exact n (.inl ⟨rfl,add_left_cancel e⟩)
    constructor
    · rintro rfl; exact n (.inr ⟨add_right_cancel (e.trans (add_comm _ _)),rfl⟩)
    constructor
    · rintro rfl; exact n (.inr ⟨rfl,add_left_cancel (e.trans (add_comm _ _))⟩)
    rintro rfl; exact n (.inl ⟨add_right_cancel e,rfl⟩)
  obtain ⟨z,hz,w,hw,e,n⟩ := ok x hx y hy
  obtain ⟨zx,zy,wx,wy⟩ := different e n
  have sub : ({x,y,z} : Finset G) ⊆ A := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have c : ({x,y,z} : Finset G).card = 3 := by simp [ne,zx.symm,zy.symm]
  refine ⟨c.ge.trans (card_le_card sub),fun s => ?_⟩
  have full := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨u,hu,v,hv,t,m⟩ := ok x hx z hz
  obtain ⟨ux,uz,vx,vz⟩ := different t m
  rw [← full] at hw hu hv
  simp only [mem_insert,mem_singleton,wx,wy,ux,uz,vx,vz,false_or,or_false] at hw hu hv
  subst w; subst u; subst v
  have h : (3:ℕ) • (y-z) = 0 := by
    rw [show (3:ℕ) = 2+1 by decide, add_smul, two_nsmul, one_smul]
    calc
      _ = (y+y-(x+z)) + (x+y-(z+z)) := by abel
      _ = 0 := by rw [← t,e,sub_self,sub_self,add_zero]
  have ord : addOrderOf (y-z) = 3 := addOrderOf_eq_prime h (sub_ne_zero.mpr zy.symm)
  exact ord ▸ addOrderOf_dvd_natCard (y-z)

theorem small_orders (G : Type*) [AddCommGroup G] [Finite G] (h : 3 ≤ Nat.card G) :
    (Green27.minimum G = 3 ↔ 3 ∣ Nat.card G) ∧
    (4 ∣ Nat.card G → ¬3 ∣ Nat.card G → Green27.minimum G = 4) := by
  obtain ⟨A,eq,sz,nus⟩ := attained G h
  obtain ⟨lo,imp⟩ := three_lower sz nus
  constructor
  · refine ⟨fun e => imp (eq.trans e),fun dv => ?_⟩
    obtain ⟨f,hf⟩ := prime_embedding G Nat.prime_three dv
    have w : NoUniqueSums (univ : Finset (ZMod 3)) := by
      intro a _ b _
      have ex : (univ \ {a,b} : Finset (ZMod 3)).Nonempty := by
        have := card_le_two (a := a) (b := b)
        rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card]
        omega
      obtain ⟨c,hc⟩ := ex
      have d : c ≠ a ∧ c ≠ b := by simpa using (mem_sdiff.mp hc).2
      exact ⟨c,mem_univ _,a+b-c,mem_univ _,by abel,
        fun e => e.elim (fun p => d.1 p.1.symm) (fun p => d.2 p.2.symm)⟩
    obtain ⟨B,cb,b⟩ := transfer f hf w
    rw [card_univ, ZMod.card] at cb
    have u := min_le (by omega) b
    omega
  intro dv nd
  obtain ⟨K,c,cov⟩ := double_cover G (by omega)
  have d : 2 ∣ Nat.card (G ⧸ K) := by omega
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2 d
  have xx : x+x = 0 := by simpa [two_nsmul] using (show (2:ℕ) • x = 0 by
    rw [← hx]; exact addOrderOf_nsmul_eq_zero _)
  have n : x ≠ 0 := fun e => by simp [e] at hx
  have b : Balanced ({0,x} : Finset (G ⧸ K)) := by
    intro a ha
    rcases mem_insert.mp ha with rfl|m
    · exact ⟨x,by simp,x,by simp,by simp [xx],n.symm⟩
    rw [mem_singleton.mp m]
    exact ⟨0,by simp,0,by simp,by simp [xx],n⟩
  have u := cov.lift ⟨_,mem_insert_self _ _⟩ b
  have cc := card_le_two (a := (0:G ⧸ K)) (b := x)
  omega

end
end Green27.Groups
