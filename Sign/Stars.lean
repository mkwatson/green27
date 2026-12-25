module
public import Sign.Residual
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {G : Type*} [CommRing G] [DecidableEq G]
  {A W P C E : Finset G} {a : ℕ} {e c d u v x y z t : G}

def solo (W : Finset G) (u v : G) :=
  ∀ x ∈ W, ∀ y ∈ W, u+v=x+y → u=x ∧ v=y ∨ u=y ∧ v=x

namespace Frame
variable (H : Frame A W C E a)
include H

lemma twoRepair (inj : Function.Injective (triple : G → G)) (n : x ≠ y) :
    (reach W C x ∩ reach W C y).card ≤ 2*a+1 := by
  let J (s : G) := (W \ C).image fun z => triple z-s
  let V := reach W C x ∩ reach W C y
  have ex (s c) (h : c ∈ reach W C s) (k : c ∉ J s) : ∃ u ∈ C, s+c=triple u := by
    obtain ⟨_,i,hi,e⟩ := mem_filter.mp h
    by_cases t : i ∈ C
    · exact ⟨_,t,e⟩
    exact (k (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hi,t⟩,by linear_combination -e⟩)).elim
  have h : (V \ (J x ∪ J y)).card ≤ 1 := by
    apply atMost
    intro c hc d hd
    obtain ⟨l,m⟩ := mem_sdiff.mp hc
    obtain ⟨l',m'⟩ := mem_sdiff.mp hd
    obtain ⟨u,hu,e⟩ := ex _ _ (mem_inter.mp l).1 (fun z => m (mem_union_left _ z))
    obtain ⟨v,hv,f⟩ := ex _ _ (mem_inter.mp l).2 (fun z => m (mem_union_right _ z))
    obtain ⟨r,hr,g⟩ := ex _ _ (mem_inter.mp l').1 (fun z => m' (mem_union_left _ z))
    obtain ⟨s,hs,k⟩ := ex _ _ (mem_inter.mp l').2 (fun z => m' (mem_union_right _ z))
    have ne : u ≠ v := by intro a; rw [a] at e; exact n (add_right_cancel (e.trans f.symm))
    have eq : u-v=r-s := inj (by unfold triple at *; linear_combination -e+f+g-k)
    have := (H.dif hu hv hr hs ne eq).1
    rw [this] at e
    exact add_left_cancel (e.trans g.symm)
  have j (s) : (J s).card ≤ a := card_image_le.trans H.rare
  have := remove V (J x ∪ J y)
  have := (card_union_le (J x) (J y)).trans (Nat.add_le_add (j x) (j y))
  change V.card ≤ _
  omega

lemma smallGap (one : E.card ≤ 1) (U : Finset G) (sub : U ⊆ C)
    (alt : ∀ c ∈ U, ∀ d ∈ U, c ≠ d → c+d ∈ A → obstruct W A e c d) :
    (U \ reach W C e).card ≤ 20*a := by
  have := H.ne
  by_contra! gt
  have k := H.budget _ _ sub ((H.adj_one (e := e) one).trans (by omega)) gt.le alt
  have b := k.trans ((card_le_card (filter_subset _ _)).trans
    (card_add_le.trans (Nat.mul_le_mul one H.debris_le)))
  nlinarith

lemma star (inj : Function.Injective (triple : G → G)) (hw : x ∈ W) :
    (holes C A x).card ≤ 43*a := by
  let V := holes C A x
  have gap (i) (hi : i ∈ row C A x) : (V \ reach W C (x+i)).card ≤ 20*a := by
    obtain ⟨ic,xi⟩ := mem_filter.mp hi
    apply H.smallGap (H.residual inj).1 V sdiff_subset
    intro c hc d hd _ yes
    obtain ⟨j,hj,k,hk,eq,ne⟩ := H.ok _ xi _ yes
    have miss (c) (h : c ∈ V) : x+c ∉ A := fun g =>
      (mem_sdiff.mp h).2 (mem_filter.mpr ⟨sdiff_subset h,g⟩)
    refine ⟨_,hj,_,hk,eq,?_,?_,?_⟩
    · intro t; exact ne (.inr ⟨by linear_combination eq+t,t.symm⟩)
    · intro t; exact ne (.inl ⟨by linear_combination eq+t,t.symm⟩)
    rintro ⟨u,hu,v,hv,h⟩
    have rep : i+x=u+v := by
      rcases h with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> rw [r,s] at eq <;> linear_combination eq
    rcases h with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · exact ne (.inr ⟨by linear_combination eq+r,r.symm⟩)
    · exact ne (.inl ⟨by linear_combination eq+r,r.symm⟩)
    · rw [r] at hj; rw [s] at hk
      rcases H.sid ic hw hu hv rep with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact miss _ hd (by rwa [add_comm])
      exact miss _ hc (by rwa [add_comm])
    · rw [r] at hk; rw [s] at hj
      rcases H.sid ic hw hu hv rep with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact miss _ hd (by rwa [add_comm])
      exact miss _ hc (by rwa [add_comm])
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp
    (show 1 < (row C A x).card by have := H.ne; have := H.low _ hw; omega)
  have k := H.twoRepair inj (show x+i ≠ x+j from fun e => n (add_left_cancel e))
  let S := reach W C (x+i)
  let R := reach W C (x+j)
  have s : V ⊆ ((V \ S) ∪ (V \ R)) ∪ (S ∩ R) := by
    intro y hy
    by_cases m : y ∈ S
    · by_cases n : y ∈ R
      · exact mem_union_right _ (mem_inter.mpr ⟨m,n⟩)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hy,n⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy,m⟩))
  have b := (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (gap i hi) (gap j hj))) k))
  exact b.trans (by have := H.ne; omega)

lemma double (inj : Function.Injective (triple : G → G)) (hw : x ∈ W)
    (un : solo W x x) (no : x+x ∉ A) :
    (C \ reach W C (x+x)).card ≤ 63*a := by
  have g : (row C A x \ reach W C (x+x)).card ≤ 20*a := by
    apply H.smallGap (H.residual inj).1 _ (filter_subset _ _)
    intro c hc d hd _ _
    obtain ⟨j,hj,k,hk,f,ne⟩ := H.ok _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2
    have eq : x+x+(c+d)=j+k := by linear_combination f
    have m : j ≠ c+d := by
      intro r; exact no ((show k=x+x by linear_combination -eq-r) ▸ hk)
    have l : k ≠ c+d := by
      intro r; exact no ((show j=x+x by linear_combination -eq-r) ▸ hj)
    refine ⟨_,hj,_,hk,eq,m,l,?_⟩
    rintro ⟨u,hu,v,hv,h⟩
    have q : x+x=u+v := by
      rcases h with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> rw [r,s] at eq <;> linear_combination eq
    have i := un u hu v hv q
    rcases h with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · exact m r
    · exact l r
    · apply ne; left; rw [r,s]; grind [add_comm]
    · apply ne; right; rw [r,s]; grind [add_comm]
  have s : C \ reach W C (x+x) ⊆ holes C A x ∪ (row C A x \ reach W C (x+x)) := by
    intro y hy
    by_cases m : y ∈ row C A x
    · exact mem_union_right _ (mem_sdiff.mpr ⟨m,(mem_sdiff.mp hy).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨sdiff_subset hy,m⟩)
  exact (card_le_card s).trans (((card_union_le _ _).trans
    (Nat.add_le_add (H.star inj hw) g)).trans (by omega))

end Frame
end
end Green27.Sign
