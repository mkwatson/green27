module
public import Sign.Pairs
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

def debris (W C E : Finset G) := E ∪ ((W \ C)+W) ∪ C.image (fun c => c+c)

def clash (C E : Finset G) (e : G) :=
  (C ×ˢ C).filter fun i => i.1 ≠ i.2 ∧ ∃ f ∈ E, ∃ x ∈ C, ∃ y ∈ C,
    x ≠ y ∧ i.1 ≠ x ∧ i.1 ≠ y ∧ i.2 ≠ x ∧ i.2 ≠ y ∧ e+(i.1+i.2)=f+(x+y)

def obstruct (W A : Finset G) (e c d : G) :=
  ∃ i ∈ A, ∃ j ∈ A, e+(c+d) = i+j ∧ i ≠ c+d ∧ j ≠ c+d ∧ ¬normal W c d i j

def escapes (W C E : Finset G) (e : G) :=
  (E+debris W C E).filter fun z =>
    ∃ c ∈ C, ∃ d ∈ C, c ≠ d ∧ c ∉ adj C E e ∧ d ∉ adj C E e ∧
      (c,d) ∉ clash C E e ∧ e+(c+d)=z

namespace Frame
variable (H : Frame A W C E a)
include H

lemma clash_le (e : G) : (clash C E e).card ≤ E.card*2 := by
  let L (f : G) := (C ×ˢ C).filter fun i => i.1 ≠ i.2 ∧ ∃ x ∈ C, ∃ y ∈ C,
    x ≠ y ∧ i.1 ≠ x ∧ i.1 ≠ y ∧ i.2 ≠ x ∧ i.2 ≠ y ∧ e+(i.1+i.2)=f+(x+y)
  have inc : clash C E e ⊆ E.biUnion L := by
    intro i hi
    obtain ⟨m,n,f,hf,h⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨m,n,h⟩⟩
  apply (card_le_card inc).trans
  apply card_biUnion_le_card_mul
  intro f _
  rcases (L f).eq_empty_or_nonempty with h|⟨⟨c,d⟩,h⟩
  · simp [h]
  obtain ⟨m,n,x,hx,y,hy,xy,cx,cy,dx,dy,eq⟩ := mem_filter.mp h
  obtain ⟨hc,hd⟩ := mem_product.mp m
  apply le_trans _ (card_le_two (a := (c,d)) (b := (d,c)))
  apply card_le_card
  rintro ⟨u,v⟩ j
  obtain ⟨m',n',z,hz,t,ht,zt,_,_,_,_,eq'⟩ := mem_filter.mp j
  obtain ⟨hu,hv⟩ := mem_product.mp m'
  dsimp at eq eq'
  have k := twoSums (H.reg _ hc) (H.reg _ hd) (H.sub hc) (H.sub hd) (H.sub hx)
    (H.sub hy) (H.sub hu) (H.sub hv) (H.sub hz) (H.sub ht) n xy n' zt cx cy dx dy
    (by linear_combination eq-eq')
  rcases k.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

omit H in
lemma matchE (hc : c ∈ C) (hd : d ∈ C) (cd : c ≠ d)
    (ca : c ∉ adj C E e) (da : d ∉ adj C E e) (nc : (c,d) ∉ clash C E e)
    {f : G} (hf : f ∈ E) (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y)
    (eq : e+(c+d)=f+(x+y)) : e=f := by
  by_contra n
  have ban {r s : G} (hr : r ∈ C) (hs : s ∈ C) (nr : r ∉ adj C E e)
      (h : e+r=f+s) : False := by
    have ne : r ≠ s := by intro a; exact n (by rw [a] at h; exact add_right_cancel h)
    exact nr (mem_filter.mpr ⟨hr,s,hs,ne,by rw [h,add_sub_cancel_right]; exact hf⟩)
  apply nc
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd⟩,cd,f,hf,x,hx,y,hy,xy,?_,?_,?_,?_,eq⟩
  · exact fun h => ban hd hy da (by dsimp at h; linear_combination eq-h)
  · exact fun h => ban hd hx da (by dsimp at h; linear_combination eq-h)
  · exact fun h => ban hc hy ca (by dsimp at h; linear_combination eq-h)
  · exact fun h => ban hc hx ca (by dsimp at h; linear_combination eq-h)

lemma splitA (hx : x ∈ A) : x ∈ debris W C E ∨ ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ x=u+v := by
  rcases H.dec hx with ⟨u,hu,v,hv,rfl⟩|h
  · by_cases a : u ∈ C
    · by_cases b : v ∈ C
      · by_cases n : u = v
        · subst v
          exact .inl (mem_union_right _ (mem_image_of_mem _ a))
        exact .inr ⟨_,a,_,b,n,rfl⟩
      rw [add_comm]
      exact .inl (mem_union_left _ (mem_union_right _ (add_mem_add (mem_sdiff.mpr ⟨hv,b⟩) hu)))
    exact .inl (mem_union_left _ (mem_union_right _ (add_mem_add (mem_sdiff.mpr ⟨hu,a⟩) hv)))
  exact .inl (mem_union_left _ (mem_union_left _ h))

lemma escape (hc : c ∈ C) (hd : d ∈ C) (cd : c ≠ d) (rc : Regular W {-e} c)
    (rd : Regular W {-e} d) (cr : c ∉ reach W C e) (dr : d ∉ reach W C e)
    (ca : c ∉ adj C E e) (da : d ∉ adj C E e) (nc : (c,d) ∉ clash C E e)
    (ns : (c,d) ∉ stray C W e) (h : obstruct W A e c d) :
    e+(c+d) ∈ E+debris W C E := by
  obtain ⟨i,hi,j,hj,eq,ni,nj,no⟩ := h
  have out (r s : G) (hr : r ∈ E) (hs : s ∈ A) (sn : s ≠ c+d) (es : e+(c+d)=r+s) :
      e+(c+d) ∈ E+debris W C E := by
    rcases H.splitA hs with b|⟨u,hu,v,hv,ne,rfl⟩
    · rw [es]; exact add_mem_add hr b
    have er := Frame.matchE hc hd cd ca da nc hr hu hv ne es
    exact (sn (by linear_combination er-es)).elim
  rcases H.dec hi with ⟨x,hx,y,hy,rfl⟩|r
  case inr => exact out _ _ r hj nj eq
  rcases H.dec hj with ⟨u,hu,v,hv,rfl⟩|r
  case inr => exact out _ _ r hi ni (eq.trans (add_comm _ _))
  exfalso
  by_cases k : high4 x y u v
  · obtain ⟨l,hl,m,hm,em,_⟩ := high_out hx hy hu hv k
    have rel := eq.trans em
    apply ns
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd⟩,cd,l,hl,m,hm,rel,?_,?_⟩
    · exact fun f => dr (mem_filter.mpr ⟨hd,l,hl,by dsimp at f; linear_combination rel-f⟩)
    · exact fun f => cr (mem_filter.mpr ⟨hc,l,hl,by dsimp at f; linear_combination rel-f⟩)
  have force (b) (rb : Regular W {-e} b) (bb : b=c ∨ b=d) : b=x ∨ b=y ∨ b=u ∨ b=v := by
    have r := rb [c,d] [x,y,u,v] (.inl (by simp)) (by simp [H.sub hc,H.sub hd])
      (by simp [hx,hy,hu,hv]) (cap2 _ _) (capFour k) (stamp (by
        rw [mem_singleton]; simp; linear_combination eq))
    by_contra! bad
    rcases bb with rfl|rfl <;> simp [occ,bad.1,bad.2.1,bad.2.2.1,bad.2.2.2] at r
  exact no (classify hx hy hu hv cd (force _ rc (.inl rfl)) (force _ rd (.inr rfl)))

end Frame
end
end Green27.Sign
