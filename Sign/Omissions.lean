module
public import Sign.Missing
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

lemma newDouble (cx : c ≠ x) (cy : c ≠ y) (h : Regular W P c) (hc : c ∈ W) (hx : x ∈ W) (hy : y ∈ W)
    (hu : u ∈ W) (hv : v ∈ W)
    (k : Cost P 256 ([c,c,x,y].sum - [u,v].sum)) : u=c ∧ v=c := by
  have l := h [c,c,x,y] [u,v] (.inl (by simp)) (by simp [hc,hx,hy])
    (by simp [hu,hv]) (by intro i; simp only [occ]; split_ifs <;> first | decide | grind)
    (cap2 _ _) k
  simp only [occ] at l
  split_ifs at l <;> first | omega | grind

lemma containsTwo (h : Regular W ∅ c) (hc : c ∈ W) (hx : x ∈ W) (hy : y ∈ W)
    (hu : u ∈ W) (hv : v ∈ W) (hz : z ∈ W) (ht : t ∈ W)
    (cx : c ≠ x) (cy : c ≠ y)
    (k : ¬high4 u v z t) (eq : x+y+(c+c)=u+v+(z+t)) :
    (u=c ∧ v=c) ∨ (z=c ∧ t=c) ∨
      ((u=c ∨ v=c) ∧ (z=c ∨ t=c)) := by
  have l := h [c,c,x,y] [u,v,z,t] (.inl (by simp)) (by simp [hc,hx,hy])
    (by simp [hu,hv,hz,ht]) (by intro i; simp only [occ]; split_ifs <;> first | decide | grind)
    (capFour k) (plain (by simp; linear_combination eq))
  simp only [occ,ite_eq_right cx,ite_eq_right cy] at l
  split_ifs at l <;> first | omega | grind

namespace Frame
variable (H : Frame A W C E a)
include H

lemma makeTicket (hx : x ∈ W) (hy : y ∈ W) (xy : x ≠ y)
    (un : solo W x y) (na : x+y ∉ A)
    (hc : c ∈ C) (cx : c ≠ x) (cy : c ≠ y) (rc : Regular W E c)
    (ac : x+c ∈ A) (bc : y+c ∈ A) (nr : c ∉ reach W C (x+y)) :
    ∃ u ∈ W, ticket W C A (x+y) c u := by
  obtain ⟨i,hi,j,hj,eq,ne⟩ := H.ok _ ac _ bc
  have f : x+y+(c+c)=i+j := by linear_combination eq
  have out (s t) (hs : s ∈ E) (ht : t ∈ A) (g : x+y+(c+c)=s+t) : False := by
    rcases H.dec ht with ⟨u,hu,v,hv,rfl⟩|r
    · have b := newDouble cx cy rc (H.sub hc) hx hy hu hv (by
        convert stamp hs using 1; simp; linear_combination g)
      obtain ⟨rfl,rfl⟩ := b
      have m : s=x+y := by linear_combination -g
      exact na (m ▸ sdiff_subset (H.err ▸ hs : s ∈ A \ (W+W)))
    have l := rc [c,c,x,y] [] (.inl (by simp)) (by simp [H.sub hc,hx,hy]) (by simp)
      (by intro k; simp only [occ]; split_ifs <;> first | decide | grind)
      (by simp [occ]) (by
        convert ((Half.unit hs).plus (Half.unit r)).up Subset.rfl (show 1+1 ≤ 256 by decide) using 1
        simp; linear_combination g)
    simp [occ] at l
  rcases H.dec hi with ⟨u,hu,v,hv,rfl⟩|r
  case inr => exact (out _ _ r hj f).elim
  rcases H.dec hj with ⟨z,hz,t,ht,rfl⟩|r
  case inr => exact (out _ _ r hi (f.trans (add_comm _ _))).elim
  by_cases k : high4 u v z t
  · obtain ⟨i,wi,j,wj,e,_⟩ := high_out hu hv hz ht k
    have g := f.trans e
    exact ⟨_,wi,⟨na,x,hx,y,hy,xy,rfl,un⟩,hc,wi,⟨x,hx,y,hy,xy,rfl,cx,cy⟩,j,wj,g,
      fun h => nr (mem_filter.mpr ⟨hc,i,wi,by linear_combination g-h⟩)⟩
  exfalso
  rcases containsTwo (H.reg _ hc) (H.sub hc) hx hy hu hv hz ht cx cy k f with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨p,q⟩
  · exact na ((show z+t=x+y by linear_combination -f) ▸ hj)
  · exact na ((show u+v=x+y by linear_combination -f) ▸ hi)
  have aux (r s) (hr : r ∈ W) (hs : s ∈ W) (e : x+y=r+s) :
      (x+c=r+c ∧ y+c=s+c) ∨ (x+c=s+c ∧ y+c=r+c) := by
    rcases un _ hr _ hs e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  apply ne
  rcases p with p|p <;> rcases q with q|q
  · rw [p,q,add_comm c v,add_comm c t]; exact aux _ _ hv ht (by linear_combination f+p+q)
  · rw [p,q,add_comm c v]; exact aux _ _ hv hz (by linear_combination f+p+q)
  · rw [p,q,add_comm c t]; exact aux _ _ hu ht (by linear_combination f+p+q)
  · rw [p,q]; exact aux _ _ hu hz (by linear_combination f+p+q)

end Frame
end
end Green27.Sign
