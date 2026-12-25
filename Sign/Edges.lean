module
public import Sign.Frame
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {G : Type*} [CommRing G] [DecidableEq G]
  {A W C E : Finset G} {a : ℕ} {e c d x y f g : G}

def adj (C E : Finset G) (e : G) :=
  C.filter fun c => ∃ x ∈ C, c ≠ x ∧ e+c-x ∈ E

/-- Two outputs with all four labels distinct. -/
def fork (C E : Finset G) (e : G) :=
  (E ×ˢ E).filter fun z => ∃ c ∈ C, ∃ d ∈ C, ∃ x ∈ C, ∃ y ∈ C,
    c ≠ x ∧ d ≠ y ∧ c ≠ d ∧ x ≠ y ∧ c ≠ y ∧ d ≠ x ∧
    e+c-x=z.1 ∧ e+d-y=z.2

namespace Frame
variable (H : Frame A W C E a)
include H

lemma adj_one (one : E.card ≤ 1) : (adj C E e).card ≤ 1 := by
  apply atMost
  intro c hc d hd
  obtain ⟨cc,x,hx,cx,ex⟩ := mem_filter.mp hc
  obtain ⟨dc,y,hy,_,ey⟩ := mem_filter.mp hd
  exact (H.dif cc hx dc hy cx (by linear_combination card_le_one.mp one _ ex _ ey)).1

lemma manyFork (he : e ∈ E) (deg : 10*a < (adj C E e).card) :
    40*(a*a) ≤ (fork C E e).card := by
  let B := adj C E e
  have pick (c : G) : ∃ x, c ∈ B → x ∈ C ∧ c ≠ x ∧ e+c-x ∈ E := by
    by_cases h : c ∈ B
    · obtain ⟨x,hx,nx,fx⟩ := (mem_filter.mp h).2
      exact ⟨x,fun _ => ⟨hx,nx,fx⟩⟩
    exact ⟨c,fun t => (h t).elim⟩
  choose X hX using pick
  have sub : B ⊆ C := filter_subset _ _
  let F (c : G) := e+c-X c
  have fi : Set.InjOn F B := by
    intro c hc d hd eq
    unfold F at eq
    exact (H.dif (sub hc) (hX _ hc).1 (sub hd) (hX _ hd).1
      (hX _ hc).2.1 (by linear_combination eq)).1
  let R (c : G) := (B \ ({c,X c} ∪ (row C A (e-X c))))
  let D := B.biUnion fun i => ({i} : Finset G) ×ˢ R i
  have low : B.card*(5*a) ≤ D.card := by
    apply many
    intro c hc
    have n : e-X c ∉ W := by
      intro h
      apply (mem_sdiff.mp (H.err ▸ he : e ∈ A \ (W+W))).2
      exact mem_add.mpr ⟨_,h,_,H.sub (hX _ hc).1,sub_add_cancel _ _⟩
    have := H.high _ n
    have := card_union_le ({c,X c} : Finset G) (row C A (e-X c))
    have := card_le_two (a := c) (b := X c)
    have := remove B ({c,X c} ∪ (row C A (e-X c)))
    change 10*a < B.card at deg
    have := H.ne
    unfold R
    omega
  let T := D \ (B.image fun d => (X d,d))
  have good : T.card ≤ (fork C E e).card := by
    apply card_le_card_of_injOn (fun i => (F i.1,F i.2))
    · rintro ⟨c,d⟩ h
      obtain ⟨mem,ne⟩ := mem_sdiff.mp h
      obtain ⟨i,hi,hd⟩ := mem_biUnion.mp mem
      obtain ⟨eq,dr⟩ := mem_product.mp hd
      change c ∈ ({i} : Finset G) at eq
      obtain rfl := mem_singleton.mp eq
      change d ∈ R c at dr
      obtain ⟨db,dn⟩ := mem_sdiff.mp dr
      simp only [mem_union,mem_insert,mem_singleton,not_or] at dn
      obtain ⟨xc,cx,fc⟩ := hX _ hi
      obtain ⟨xd,dx,fd⟩ := hX _ db
      have nz : X c ≠ X d := by
        intro eq
        apply dn.2
        refine mem_filter.mpr ⟨sub db,?_⟩
        rw [eq,show e-X d+d=e+d-X d by abel]
        exact (mem_sdiff.mp (H.err ▸ fd : e+d-X d ∈ A \ (W+W))).1
      have ny : c ≠ X d := fun eq => ne (mem_image.mpr ⟨d,db,by simp [eq]⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨fc,fd⟩,c,sub hi,d,sub db,X c,xc,X d,xd,
        cx,dx,(Ne.symm dn.1.1),nz,ny,dn.1.2,rfl,rfl⟩
    intro i hi j hj eq
    have mem (z) (hz : z ∈ T) : z.1 ∈ B ∧ z.2 ∈ B := by
      obtain ⟨k,hk,m⟩ := mem_biUnion.mp (sdiff_subset hz : z ∈ D)
      obtain ⟨l,r⟩ := mem_product.mp m
      exact ⟨(mem_singleton.mp l).symm ▸ hk,sdiff_subset r⟩
    exact Prod.ext (fi (mem _ hi).1 (mem _ hj).1 (congrArg Prod.fst eq))
      (fi (mem _ hi).2 (mem _ hj).2 (congrArg Prod.snd eq))
  have up : D.card ≤ T.card+B.card :=
    (remove D _).trans (Nat.add_le_add_left card_image_le _)
  change 10*a < B.card at deg
  have n := H.ne
  nlinarith only [good,up,low,show (10*a)*(5*a-1) ≤ B.card*(5*a-1) from
    Nat.mul_le_mul_right _ deg.le, Nat.sub_add_cancel (by omega : 1 ≤ 5*a),
    congrArg (fun j => B.card*j) (Nat.sub_add_cancel (by omega : 1 ≤ 5*a)),
    congrArg (fun j => 10*a*j) (Nat.sub_add_cancel (by omega : 1 ≤ 5*a)), n,
    Nat.mul_le_mul_left a n]

lemma fork_fiber (z : G × G) : (E.filter fun e => z ∈ fork C E e).card ≤ 4 := by
  rcases (E.filter fun e => z ∈ fork C E e).eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  obtain ⟨c,hc,d,hd,x,hx,y,hy,cx,dy,cd,xy,cy,dx,ef,eg⟩ :=
    (mem_filter.mp (mem_filter.mp he).2).2
  let S := ({c,y} : Finset G) ×ˢ ({d,x} : Finset G)
  have bound : S.card ≤ 4 := by
    rw [card_product]
    exact Nat.mul_le_mul card_le_two card_le_two
  apply le_trans _ ((card_image_le (s := S) (f := fun i => z.1-i.1+i.2)).trans bound)
  apply card_le_card
  intro b hb
  obtain ⟨u,hu,v,hv,r,hr,s,hs,ur,vs,uv,rs,us,vr,bf,bg⟩ :=
    (mem_filter.mp (mem_filter.mp hb).2).2
  have eq : u+s-(v+r)=c+y-(d+x) := by linear_combination bf-bg-ef+eg
  have l := recover4 (H.reg _ hu) (H.sub hu) (H.sub hs) (H.sub hv) (H.sub hr)
    (H.sub hc) (H.sub hy) (H.sub hd) (H.sub hx) us vr cy dx uv ur eq
  have m := recover4 (H.reg _ hr) (H.sub hr) (H.sub hv) (H.sub hu) (H.sub hs)
    (H.sub hd) (H.sub hx) (H.sub hc) (H.sub hy) vr.symm us dx cy ur.symm rs
    (by linear_combination -eq)
  exact mem_image.mpr ⟨(u,r),mem_product.mpr ⟨by simpa using l,by simpa using m⟩,
    by dsimp; linear_combination -bf⟩

lemma fewAdj : 10 * (E.filter fun e => 10*a < (adj C E e).card).card ≤ E.card := by
  let B := E.filter fun e => 10*a < (adj C E e).card
  have sub : B ⊆ E := filter_subset _ _
  have h := pack (f := fork C E) (I := B) (Y := E ×ˢ E)
    (fun _ hx => H.manyFork (sub hx) (mem_filter.mp hx).2)
    (fun _ _ => filter_subset _ _) (fun z _ =>
      (card_le_card (filter_subset_filter _ sub)).trans (H.fork_fiber z))
  rw [card_product] at h
  have b := Nat.mul_le_mul_left E.card H.few
  have n := H.ne
  apply le_of_mul_le_mul_right _ (show 0 < 4*(a*a) by have : 0<a := (by omega); positivity)
  change 10*B.card*(4*(a*a)) ≤ _
  nlinarith only [h,b]

end Frame
end
end Green27.Sign
