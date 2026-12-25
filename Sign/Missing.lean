module
public import Sign.Stars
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

/-- An omitted off-diagonal sum with a unique decomposition. -/
def lost (W A : Finset G) (s : G) := s ∉ A ∧
  ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x+y=s ∧ solo W x y

def ticket (W C A : Finset G) (s c u : G) := lost W A s ∧ c ∈ C ∧ u ∈ W ∧
  (∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ x+y=s ∧ c ≠ x ∧ c ≠ y) ∧
  ∃ v ∈ W, s+(c+c)=triple u+v ∧ c ≠ v

namespace Frame
variable (H : Frame A W C E a)
include H

lemma single_ticket (h : ticket W C A z c u) (k : ticket W C A t d u)
    (n : c ≠ d) {r s : G} (hv : r ∈ W) (hw : s ∈ W)
    (e : z+(c+c)=triple u+r) (f : t+(d+d)=triple u+s)
    (cr : c ≠ r) (cs : c ≠ s) (dr : d ≠ r) : False := by
  obtain ⟨_,hc,_,⟨x,hx,y,hy,xy,rfl,cx,cy⟩,_⟩ := h
  obtain ⟨_,hd,_,⟨i,hi,j,hj,ij,rfl,di,dj⟩,_⟩ := k
  -- There are ten occurrences but at most eight distinct letters.
  have l := H.reg _ hc [c,c,x,y,s] [d,d,i,j,r] (.inr (by
    apply (card_union_le _ _).trans
    have k (a b c d : G) : [a,a,b,c,d].toFinset.card ≤ 4 := by
      rw [List.toFinset_cons,insert_eq_of_mem (by simp)]
      exact [a,b,c,d].toFinset_card_le
    exact Nat.add_le_add (k _ _ _ _) (k _ _ _ _)))
    (by simp [H.sub hc,hx,hy,hw]) (by simp [H.sub hd,hi,hj,hv])
    (by intro b; simp only [occ]; split_ifs <;> first | decide | grind)
    (by intro b; simp only [occ]; split_ifs <;> first | decide | grind)
    (plain (by simp; linear_combination e-f))
  simp only [occ] at l
  split_ifs at l <;> first | omega | grind

lemma ticket_inputs (u : G) :
    (C.filter fun c => ∃ z, ticket W C A z c u).card ≤ 3 := by
  let S := C.filter fun c => ∃ z, ticket W C A z c u
  have ex (c) : ∃ z r, c ∈ S → ticket W C A z c u ∧ r ∈ W ∧
      z+(c+c)=triple u+r ∧ c ≠ r := by
    by_cases h : c ∈ S
    · obtain ⟨z,g⟩ := (mem_filter.mp h).2
      obtain ⟨r,hr,e,n⟩ := g.2.2.2.2
      exact ⟨z,r,fun _ => ⟨g,hr,e,n⟩⟩
    exact ⟨0,0,fun q => (h q).elim⟩
  choose Z R ok using ex
  have edge (c) (hc : c ∈ S) (d) (hd : d ∈ S) (n : c ≠ d) : c=R d ∨ d=R c := by
    obtain ⟨h,r,e,l⟩ := ok c hc
    obtain ⟨k,s,f,_⟩ := ok d hd
    by_contra! bad
    exact H.single_ticket h k n r s e f l bad.1 bad.2
  change S.card ≤ 3
  rcases S.eq_empty_or_nonempty with e|⟨c,hc⟩
  · simp [e]
  have one : (S \ {c,R c}).card ≤ 1 := by
    have p (d) (hd : d ∈ S \ {c,R c}) : d ∈ S ∧ d ≠ c ∧ R d=c := by
      obtain ⟨hs,nn⟩ := mem_sdiff.mp hd
      have hn : d ≠ c ∧ d ≠ R c := ⟨fun h => nn (mem_insert.mpr (.inl h)),fun h => nn (mem_insert.mpr (.inr (mem_singleton.mpr h)))⟩
      exact ⟨hs,hn.1,((edge c hc d hs hn.1.symm).resolve_right hn.2).symm⟩
    apply atMost
    intro d hd x hx
    obtain ⟨dd,dn,dr⟩ := p _ hd
    obtain ⟨xx,xn,xr⟩ := p _ hx
    by_contra n
    have := edge _ dd _ xx n
    grind
  have := remove S {c,R c}
  have := card_le_two (a := c) (b := R c)
  omega

lemma ticket_values (c u : G) (inj : Function.Injective (triple : G → G))
    (Y : Finset G) : (Y.filter fun z => ticket W C A z c u).card ≤ 44*a := by
  let s := triple u-(c+c)
  by_cases hs : s ∈ W
  · let M := holes C A s ∪ (W \ C)
    have sub : Y.filter (fun z => ticket W C A z c u) ⊆ M.image (fun v => s+v) := by
      intro z hz
      have t := (mem_filter.mp hz).2
      obtain ⟨v,hv,e,_⟩ := t.2.2.2.2
      have k : s+v=z := by unfold s; linear_combination -e
      refine mem_image.mpr ⟨v,?_,k⟩
      by_cases b : v ∈ C
      · exact mem_union_left _ (mem_sdiff.mpr ⟨b,fun f => t.1.1 (k ▸ (mem_filter.mp f).2)⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hv,b⟩)
    exact (card_le_card sub).trans (card_image_le.trans (((card_union_le _ _).trans
      (Nat.add_le_add (H.star inj hs) H.rare)).trans (by omega)))
  obtain ⟨X,sz,reg⟩ := H.sp {-s} (by simp)
  apply le_trans _ ((card_image_le (s := X) (f := fun v => s+v)).trans (sz.trans (by omega)))
  apply card_le_card
  intro z hz
  obtain ⟨_,_,_,⟨x,hx,y,hy,_,rfl,_,_⟩,v,hv,e,_⟩ := (mem_filter.mp hz).2
  have k : s+v=x+y := by unfold s; linear_combination -e
  refine mem_image.mpr ⟨v,?_,k⟩
  by_contra n
  have r := reg _ hv n [v] [x,y] (.inl (by simp)) (by simp [hv]) (by simp [hx,hy])
    (by intro i; simp [occ]; split <;> decide) (cap2 _ _)
    (stamp (by rw [mem_singleton]; simp; linear_combination k))
  have vx : v ≠ x := by intro h; rw [h,add_comm x] at k; exact hs ((add_right_cancel k).symm ▸ hy)
  have vy : v ≠ y := by intro h; rw [h] at k; exact hs ((add_right_cancel k).symm ▸ hx)
  simp [occ,vx,vy] at r

end Frame
end
end Green27.Sign
