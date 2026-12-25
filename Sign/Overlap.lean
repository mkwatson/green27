module
public import Sign.Records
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

def shift (d : G → G) (i : G) := triple i - d i
def supplies (s t : G) (W : Finset G) := ∃ v ∈ W, s=t+v
def spread (W C : Finset G) (a : ℕ) (s : G) := (C \ reach W C s).card ≤ 63*a

variable {J K : Finset G} {f g : G → G}

lemma chart_cut (h : Chart W C a x J f) (small : 1000*a < W.card) (s : K ⊆ W)
    (b : W.card ≤ K.card + 70*a) (X : Finset G) (sz : X.card ≤ a) :
    ∃ i ∈ J, i ∈ K ∧ f i ∉ X := by
  let D := J ∩ K
  have l : (J ∪ K).card ≤ W.card := card_le_card (union_subset h.1 s)
  have q : a < D.card := by
    have := h.2.1
    have := card_union_add_card_inter J K
    unfold D; omega
  by_contra! bad
  have sub : D.image f ⊆ X := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact bad _ (mem_inter.mp hi).1 (mem_inter.mp hi).2
  have p := card_le_card sub
  rw [card_image_of_injOn (h.2.2.1.mono (show (D : Set G) ⊆ J from
    fun _ m => (mem_inter.mp m).1))] at p
  omega

lemma cover_step (r : Record W x c u) (q : Record W y d u)
    (rc : Regular W {x,y} c) (hc : c ∈ W) (hd : d ∈ W) :
    supplies y (triple u-c) W := by
  obtain ⟨v,hv,vc,eq⟩ := r
  obtain ⟨t,ht,_,e⟩ := q
  have k := rc [c,t] [d,v] (.inl (by simp)) (by simp [hc,ht]) (by simp [hd,hv])
    (cap2 _ _) (cap2 _ _) (by
      convert stampDiff (show y ∈ ({x,y} : Finset G) by simp) (show x ∈ ({x,y} : Finset G) by simp)
        using 1
      simp; linear_combination eq-e)
  have l : c=d := by by_contra n; simp [occ,n,vc.symm] at k
  exact ⟨_,ht,by linear_combination e+l⟩

namespace Frame
variable (H : Frame A W C E a)
include H

lemma wideCard : 1000*a < W.card := by
  have := H.big; have := H.ne; have := card_le_card H.sub; omega

lemma agree (h : Chart W C a x J f) (k : Chart W C a y K g) :
    (J.filter fun i => ¬ supplies y (shift f i) W).card ≤ 46*a := by
  obtain ⟨X,sz,rg⟩ := H.sp {x,y} (card_le_two.trans (by decide))
  let S := J.filter fun i => ¬ supplies y (shift f i) W
  have l : (S \ K).card ≤ 45*a := by
    have sub : S \ K ⊆ W \ K := by
      intro i hi
      obtain ⟨m,n⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨h.1 (mem_filter.mp m).1,n⟩
    have := card_sdiff_add_card_eq_card k.1
    have := k.2.1
    exact (card_le_card sub).trans (by omega)
  have r : (S ∩ K).card ≤ X.card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨m,n⟩ := mem_inter.mp hi
      obtain ⟨ij,fail⟩ := mem_filter.mp m
      obtain ⟨c,p⟩ := h.2.2.2 _ ij
      obtain ⟨d,q⟩ := k.2.2.2 _ n
      by_contra bad
      exact fail (cover_step p q (rg _ (H.sub c) bad) (H.sub c) (H.sub d))
    exact h.2.2.1.mono (fun _ hi => (mem_filter.mp (mem_inter.mp hi).1).1)
  have := card_sdiff_add_card_inter S K
  change S.card ≤ _
  omega

lemma fixed (h : Chart W C a x J f) (k : spread W C a y) : supplies x y W := by
  let K := W.filter fun i => triple i-y ∈ C
  have l : (reach W C y).card ≤ K.card := by
    apply le_trans _ (card_image_le (s := K) (f := fun i => triple i-y))
    apply card_le_card
    intro c hc
    obtain ⟨cc,u,hu,e⟩ := mem_filter.mp hc
    have eq : triple u-y=c := by linear_combination -e
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,by rw [eq];exact cc⟩,eq⟩
  have b : W.card ≤ K.card + 70*a := by
    have := H.rare
    have := remove W C
    have := remove C (reach W C y)
    unfold spread at k
    omega
  obtain ⟨X,sz,rg⟩ := H.sp {x,y} (card_le_two.trans (by decide))
  obtain ⟨i,ij,ik,n⟩ := chart_cut h H.wideCard (filter_subset _ _) b X sz
  have d := H.sub (mem_filter.mp ik).2
  obtain ⟨c,v,hv,vc,eq⟩ := h.2.2.2 _ ij
  have r := rg _ (H.sub c) n [f i] [triple i-y,v] (.inl (by simp))
    (by simp [H.sub c]) (by simp [d,hv]) (by intro j; simp [occ]; split <;> decide)
    (cap2 _ _) (by
      convert stampDiff (show y ∈ ({x,y} : Finset G) by simp) (show x ∈ ({x,y} : Finset G) by simp)
        using 1
      simp; linear_combination eq)
  have z : f i=triple i-y := by by_contra bad; simp [occ,bad,vc.symm] at r
  exact ⟨_,hv,by linear_combination eq-z⟩

end Frame
end
end Green27.Sign
