module
public import Sign.Edges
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

def normal (W : Finset G) (c d x y : G) : Prop :=
  (∃ u ∈ W, ∃ v ∈ W, x=c+d ∧ y=u+v ∨ y=c+d ∧ x=u+v ∨
    x=c+u ∧ y=d+v ∨ y=c+u ∧ x=d+v)

omit [DecidableEq G] in
/-- If two distinct inputs appear among the four outputs, classify the pairing. -/
lemma classify (hx : x ∈ W) (hy : y ∈ W) (hu : u ∈ W) (hv : v ∈ W)
    (cd : c ≠ d) (cx : c=x ∨ c=y ∨ c=u ∨ c=v) (dx : d=x ∨ d=y ∨ d=u ∨ d=v) :
    normal W c d (x+y) (u+v) := by
  unfold normal
  rcases cx with h|h|h|h <;> rcases dx with k|k|k|k <;> rw [h,k] at cd ⊢
  · contradiction
  · exact ⟨u,hu,v,hv,.inl ⟨by ac_rfl,rfl⟩⟩
  · exact ⟨y,hy,v,hv,.inr (.inr (.inl ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨y,hy,u,hu,.inr (.inr (.inl ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨u,hu,v,hv,.inl ⟨by ac_rfl,rfl⟩⟩
  · contradiction
  · exact ⟨x,hx,v,hv,.inr (.inr (.inl ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨x,hx,u,hu,.inr (.inr (.inl ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨v,hv,y,hy,.inr (.inr (.inr ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨v,hv,x,hx,.inr (.inr (.inr ⟨by ac_rfl,by ac_rfl⟩))⟩
  · contradiction
  · exact ⟨x,hx,y,hy,.inr (.inl ⟨by ac_rfl,rfl⟩)⟩
  · exact ⟨u,hu,y,hy,.inr (.inr (.inr ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨u,hu,x,hx,.inr (.inr (.inr ⟨by ac_rfl,by ac_rfl⟩))⟩
  · exact ⟨x,hx,y,hy,.inr (.inl ⟨by ac_rfl,rfl⟩)⟩
  · contradiction

def high4 (x y u v : G) : Prop :=
  (x=y ∧ x=u) ∨ (x=y ∧ x=v) ∨ (x=u ∧ x=v) ∨ (y=u ∧ y=v)

omit [CommRing G] in
lemma capFour (h : ¬high4 x y u v) (i : G) : occ i [x,y,u,v] ≤ 2 := by
  unfold high4 at h
  simp only [occ]; split_ifs <;> first | decide | grind

omit [DecidableEq G] in
lemma high_out (hx : x ∈ W) (hy : y ∈ W) (hu : u ∈ W) (hv : v ∈ W)
    (h : high4 x y u v) :
    ∃ i ∈ W, ∃ j ∈ W, x+y+(u+v) = triple i+j ∧
      (x+y= i+i ∧ u+v=i+j ∨ u+v=i+i ∧ x+y=i+j) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> rw [← l, ← r]
  · exact ⟨x,hx,v,hv,by unfold triple; abel,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨x,hx,u,hu,by unfold triple; abel,.inl ⟨rfl,add_comm _ _⟩⟩
  · exact ⟨x,hx,y,hy,by unfold triple; abel,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨y,hy,x,hx,by unfold triple; abel,.inr ⟨rfl,add_comm _ _⟩⟩

def stray (C W : Finset G) (e : G) :=
  (C ×ˢ C).filter fun i => i.1 ≠ i.2 ∧
    ∃ u ∈ W, ∃ v ∈ W, e+(i.1+i.2)=triple u+v ∧ i.1 ≠ v ∧ i.2 ≠ v

namespace Frame
variable (H : Frame A W C E a)
include H

lemma stray_le (e : G) : (stray C W e).card ≤ W.card*2 := by
  let L (u : G) := (C ×ˢ C).filter fun i => i.1 ≠ i.2 ∧
    ∃ v ∈ W, e+(i.1+i.2)=triple u+v ∧ i.1 ≠ v ∧ i.2 ≠ v
  have inc : stray C W e ⊆ W.biUnion L := by
    intro i hi
    obtain ⟨m,n,u,hu,h⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨m,n,h⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le_card_mul
  intro i _
  rcases (L i).eq_empty_or_nonempty with h|⟨⟨c,d⟩,h⟩
  · simp [h]
  obtain ⟨m,n,v,hv,eq,cv,dv⟩ := mem_filter.mp h
  obtain ⟨hc,hd⟩ := mem_product.mp m
  change c ≠ d at n
  change c ≠ v at cv
  change d ≠ v at dv
  apply le_trans _ (card_le_two (a := (c,d)) (b := (d,c)))
  apply card_le_card
  rintro ⟨x,y⟩ j
  obtain ⟨m',n',t,ht,eq',_,_⟩ := mem_filter.mp j
  obtain ⟨hx,hy⟩ := mem_product.mp m'
  change x ≠ y at n'
  have rel : c+d+t=x+y+v := by dsimp at eq eq'; linear_combination eq-eq'
  have f (k : G) (hk : k ∈ C) (ne : k ≠ v) (inl : k=c ∨ k=d) : k=x ∨ k=y := by
    have h := H.reg _ hk [c,d,t] [x,y,v] (.inl (by simp)) (by simp [H.sub hc,H.sub hd,ht])
      (by simp [H.sub hx,H.sub hy,hv]) (cap3 (by tauto)) (cap3 (by tauto))
      (plain (by simp; linear_combination rel))
    by_contra! bad
    rcases inl with rfl|rfl <;> simp [occ,bad.1,bad.2,ne] at h
  have := f c hc cv (.inl rfl)
  have := f d hd dv (.inr rfl)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]; grind

end Frame
end
end Green27.Sign
