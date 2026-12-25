module
public import Sign.Overlap
public import Sign.Charge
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

namespace Frame
variable (H : Frame A W C E a)
include H
lemma shifts_small {J : Finset G} {f : G → G} (n : x ≠ y)
    (cov : ∀ i ∈ J, supplies x (f i) W ∧ supplies y (f i) W) :
    (J.image f).card ≤ a := by
  obtain ⟨X,sz,rg⟩ := H.sp {x,y} (card_le_two.trans (by decide))
  apply le_trans _ ((card_image_le (s := X) (f := fun v => x-v)).trans sz)
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨v,hv,eq⟩,u,hu,ev⟩ := cov _ hi
  refine mem_image.mpr ⟨v,?_,by rw [eq,add_sub_cancel_right]⟩
  by_contra bad
  have ne : v ≠ u := by intro h; rw [h] at eq; exact n (eq.trans ev.symm)
  have p (z : G) : ∀ i, occ i [z] ≤ 2 := by intro i; simp [occ]; split <;> decide
  have k := rg v hv bad [v] [u] (.inl (by simp)) (by simp [hv]) (by simp [hu])
    (p _) (p _) (by
      convert stampDiff (show x ∈ ({x,y} : Finset G) by simp) (show y ∈ ({x,y} : Finset G) by simp)
        using 1
      simp; linear_combination ev-eq)
  simp [occ,ne] at k
end Frame

variable {p : ℕ} [Fact p.Prime] {S V B R J : Finset (ZMod p)} {b w : ZMod p}

lemma clearInput {Z : Finset (ZMod p)} (hb : b ∈ S) (h : Regular S Z b) :
    ClearInput S Z b := by
  have cp : ∀ i, occ i [b] ≤ 2 := by intro i; simp [occ]; split <;> decide
  constructor
  · intro s hs x hx y hy z hz e
    by_contra! bad
    have ne : ¬(x=y ∧ y=z) := by tauto
    have k := h [b] [x,y,z] (.inl (by simp)) (by simp [hb]) (by simp [hx,hy,hz]) cp
      (cap3 ne) (by
        convert ((Half.Cost.zero Z 0).minus (Half.unit hs)).up Subset.rfl
          (show 0+1 ≤ 256 by decide) using 1
        simp; linear_combination e)
    simp [occ,bad.1.symm,bad.2.1.symm,bad.2.2.1.symm] at k
  intro s hs t ht v hv eq
  have k := h [b] [v] (.inl (by simp)) (by simp [hb]) (by simp [hv]) cp
    (by intro i; simp [occ]; split <;> decide) (by
      convert stampDiff ht hs using 1
      simp; linear_combination eq)
  by_contra n
  simp [occ,Ne.symm n] at k

lemma Frame.all_records (H : Frame B S V R a) (hp : 3 < p)
    (all : ∀ x ∈ S, ¬Good S x → ∃ K d, Chart S V a (triple x) K d)
    (hw : w ∈ S) (nw : ¬Good S w) (hb : b ∈ S) (nb : ¬Good S b) (n : w ≠ b) :
    Root S ∧ ∃ t ∉ S+S, ∃ L ⊆ S,
      S.card ≤ L.card + S.card/10 + 91*a ∧ ∀ i ∈ L, triple i-t ∈ V := by
  obtain ⟨K,d,h⟩ := all w hw nw
  let f := shift d
  let D (x : ZMod p) := K.filter fun i => ¬Supplies S (f i) x
  have few (x) (hx : x ∈ S) (q : ¬Good S x) : (D x).card ≤ 46*a := by
    obtain ⟨L,g,k⟩ := all _ hx q
    exact H.agree h k
  let J := K \ D b
  have jk : J ⊆ K := sdiff_subset
  have sub : J ⊆ S := jk.trans h.1
  have l : S.card ≤ J.card+91*a := by
    have := h.2.1
    have := few b hb nb
    have j : K.card ≤ J.card+(D b).card := remove _ _
    omega
  have common (i) (hi : i ∈ J) : Supplies S (f i) w ∧ Supplies S (f i) b := by
    obtain ⟨v,hv,_,eq⟩ := (h.2.2.2 _ (jk hi)).2
    refine ⟨⟨v,hv,?_⟩,?_⟩
    · change triple w=triple i-d i+v
      linear_combination eq
    exact Classical.byContradiction fun q => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨jk hi,q⟩)
  have zs : (J.image f).card ≤ a :=
    H.shifts_small (f := f) (J := J) (fun h => n (triple_inj hp h)) common
  have maj (x) (hx : x ∈ S) (q : ¬Good S x) :
      J.card < 2 * (J.filter fun i => Supplies S (f i) x).card := by
    have sub : J.filter (fun i => ¬Supplies S (f i) x) ⊆ D x := filter_subset_filter _ jk
    have := (card_le_card sub).trans (few _ hx q)
    have := card_filter_add_card_filter_not (s := J) (fun i => Supplies S (f i) x)
    have := H.wideCard
    omega
  have reg : ∃ i ∈ J, ClearInput S (J.image f) (d i) := by
    obtain ⟨X,small,r⟩ := H.wide (J.image f) (by omega)
    by_contra! bad
    have low : J.card ≤ X.card := by
      apply card_le_card_of_injOn d
      · intro i hi
        have dc := H.sub (h.2.2.2 i (jk hi)).1
        exact Classical.byContradiction fun no => bad i hi (clearInput dc (r _ dc no))
      exact h.2.2.1.mono (fun _ hi => jk hi)
    have := H.wideCard
    omega
  obtain ⟨i,ij,out,cover⟩ := common_shift hp nw nb n common
    (fun i hi => ⟨sub hi,show triple i=d i+(triple i-d i) by abel⟩) maj reg
  obtain ⟨r,_,moves⟩ := add_half (by omega) out cover
  obtain ⟨X,small,rg⟩ := H.wide (J.image f) (by omega)
  let L := J.filter fun j => d j ∉ X
  have lj : L ⊆ J := filter_subset _ _
  have rem : (J \ L).card ≤ X.card := by
    apply card_le_card_of_injOn d
    · intro j hj
      obtain ⟨m,n⟩ := mem_sdiff.mp hj
      exact Classical.byContradiction fun q => n (mem_filter.mpr ⟨m,q⟩)
    exact h.2.2.1.mono (fun _ hj => jk (sdiff_subset hj))
  refine ⟨⟨r,fun x hx _ => moves _ hx⟩,f i,out,L,lj.trans sub,?_,?_⟩
  · have := remove J L
    omega
  intro j hj
  have dc := (h.2.2.2 j (jk (lj hj))).1
  obtain ⟨reg',sep⟩ := clearInput (H.sub dc) (rg _ (H.sub dc) (mem_filter.mp hj).2)
  have fj := mem_image_of_mem f (lj hj)
  have ej : triple j=d j+f j := by unfold f shift; abel
  have o : f j ∉ S+S := by
    intro m
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp m
    obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := common j (lj hj)
    apply n
    have u1 : u=w := by
      by_contra q
      exact nw ⟨u,hu,v,hv,x,hx,by rw [eq,ex],fun l => q l.1⟩
    have u2 : u=b := by
      by_contra q
      exact nb ⟨u,hu,v,hv,y,hy,by rw [eq,ey],fun l => q l.1⟩
    exact u1.symm.trans u2
  have no : ¬Good S j := by
    rintro ⟨x,hx,y,hy,z,hz,e,ne⟩
    have m := ej.symm.trans e
    rcases reg' _ fj _ hx _ hy _ hz m with a|a|a|⟨a,g⟩
    · exact o (mem_add.mpr ⟨y,hy,z,hz,by linear_combination -m-a⟩)
    · exact o (mem_add.mpr ⟨x,hx,z,hz,by linear_combination -m-a⟩)
    · exact o (mem_add.mpr ⟨x,hx,y,hy,by linear_combination -m-a⟩)
    have zj : z=j := triple_inj hp (by rw [a,g] at e; exact e.symm)
    exact ne ⟨a.trans (g.trans zj),g.trans zj,zj⟩
  obtain ⟨v,hv,eq⟩ := cover j (sub (lj hj)) no
  have ve := sep _ fj _ (mem_image_of_mem f ij) _ hv (ej.symm.trans (eq.trans (add_comm _ _)))
  rwa [show triple j-f i=d j by rw [← ve]; change j+j+j-f i=v; rw [eq,add_sub_cancel_left]]

lemma Frame.root (H : Frame B S V R a) (hp : 3 < p) : Root S := by
  let U := S.filter (fun x => ¬Good S x)
  have mono (r x) (g : Good S x) : Good (insert r S) x := by
    obtain ⟨u,hu,v,hv,t,ht,h⟩ := g
    exact ⟨_,mem_insert_of_mem hu,_,mem_insert_of_mem hv,_,mem_insert_of_mem ht,h⟩
  by_cases many : 1 < U.card
  case neg =>
    rcases U.eq_empty_or_nonempty with e|⟨r,m⟩
    · refine ⟨0,fun x hx _ => mono _ _ (Classical.byContradiction fun q => ?_)⟩
      have t : x ∈ U := mem_filter.mpr ⟨hx,q⟩
      rw [e] at t; contradiction
    exact ⟨r,fun x hx n => mono _ _ (Classical.byContradiction fun q =>
      n (card_le_one.mp (le_of_not_gt many) _ (mem_filter.mpr ⟨hx,q⟩) _ m))⟩
  obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp many
  obtain ⟨iw,ni⟩ := mem_filter.mp hi
  obtain ⟨jw,nj⟩ := mem_filter.mp hj
  have inj := triple_inj hp
  have unique (x y) (a' : spread S V a x) (b' : spread S V a y) : x=y := by
    by_contra n
    have := H.reach_pair inj n
    have := remove V (reach S V x)
    have := remove V (reach S V y)
    have := H.rare
    have := H.big
    have := H.ne
    have := remove S V
    unfold spread at a' b'
    omega
  have res (r) (hr : r ∈ R) : spread S V a r :=
    ((H.residual inj).2 r hr).trans (by omega)
  have dbl (w) (hw : w ∈ S) (nw : ¬Good S w) (q : w+w ∉ B) : spread S V a (w+w) :=
    H.double inj hw (uniqDouble nw hw) q
  rcases R.eq_empty_or_nonempty with r0|⟨r,hr⟩
  case inr =>
    have out : r ∉ S+S := (mem_sdiff.mp (H.err ▸ hr : r ∈ B \ (S+S))).2
    have cover (w) (hw : w ∈ S) (nw : ¬Good S w) : Supplies S r w := by
      by_contra no
      have m : w+w ∈ B := Classical.byContradiction fun q =>
        out (by rw [unique r _ (res r hr) (dbl w hw nw q)]; exact add_mem_add hw hw)
      have one := (H.residual inj).1
      obtain ⟨K,d,k⟩ := H.records hp hw nw m (by
        intro e he; rw [card_le_one.mp one _ he _ hr]; exact no)
      exact no (H.fixed k (res _ hr))
    obtain ⟨s,_,moves⟩ := add_half (by omega) out cover
    exact ⟨s,fun x hx _ => moves _ hx⟩
  have recs (w) (hw : w ∈ S) (nw : ¬Good S w) (m : w+w ∈ B) : ∃ K d, Chart S V a (triple w) K d :=
    H.records hp hw nw m (by simp [r0])
  by_cases gap : ∃ w ∈ S, ¬Good S w ∧ w+w ∉ B
  · obtain ⟨w,hw,nw,no⟩ := gap
    refine ⟨w,fun x hx ne => mono w x ?_⟩
    by_contra nx
    have q : x+x ∈ B := by
      by_contra b
      have e := unique (x+x) (w+w) (dbl _ hx nx b) (dbl _ hw nw no)
      exact ne ((uniqDouble nx hx w hw w hw e).elim And.left And.left)
    obtain ⟨K,d,h⟩ := recs _ hx nx q
    obtain ⟨v,hv,eq⟩ := H.fixed h (dbl _ hw nw no)
    exact nx ⟨w,hw,w,hw,v,hv,eq,fun f => ne f.1.symm⟩
  exact (H.all_records hp (fun w hw nw => recs w hw nw (Classical.byContradiction fun m =>
    gap ⟨w,hw,nw,m⟩)) iw ni jw nj n).1

end
end Green27.Sign
