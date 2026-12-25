module
public import Sign.Forced
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {p a : ℕ} [Fact p.Prime] {A W C E L : Finset (ZMod p)}
  {t i c r : ZMod p} {f : ZMod p → ZMod p}

namespace Frame
variable (H : Frame A W C E a)
include H

lemma absent (hi : i ∈ C) (hc : c ∈ W) (h : i+c ∉ A) : i+c ∈ omitted W A :=
  mem_filter.mpr ⟨add_mem_add (H.sub hi) hc,h,i,H.sub hi,c,hc,rfl,fun _ hx _ hy =>
    H.sid hi hc hx hy⟩

lemma impossible (hp : 3 < p) (empty : E=∅) (mode : Mode A W t f)
    (sub : L ⊆ W) (big : W.card ≤ L.card + W.card/10 + 91*a)
    (li : ∀ j ∈ L, triple j-t ∈ C) : False := by
  let g (j : ZMod p) := triple j-t
  have gi : Function.Injective g := fun _ _ e => triple_inj hp (sub_left_inj.mp e)
  let O := omitted W A
  let D := L ∩ C
  let F := (W \ L).biUnion (responses C W t f)
  let B := D.filter fun j => j+j ∉ A
  let Y := D.filter fun j => j+f (g j) ∉ A
  have oc : O.card ≤ 1320*a+2 := H.omitted_le (triple_inj hp)
  have b : B.card ≤ O.card := by
    apply card_le_card_of_injOn (fun j => j+j)
    · intro j hj
      obtain ⟨m,n⟩ := mem_filter.mp hj
      exact H.absent (mem_inter.mp m).2 (sub (mem_inter.mp m).1) n
    intro j hj k hk e
    have r := (mem_inter.mp (mem_filter.mp hj).1).2
    have s := sub (mem_inter.mp (mem_filter.mp hk).1).1
    exact (H.sid r (H.sub r) s s e).elim And.left And.left
  have y : Y.card ≤ O.card*2 := by
    let h (j : ZMod p) := j+f (g j)
    apply fibers h
    · intro j hj
      obtain ⟨m,n⟩ := mem_filter.mp hj
      exact H.absent (mem_inter.mp m).2 (mode.mem (H.sub (li j (mem_inter.mp m).1))) n
    intro z _
    rcases (Y.filter (fun j => h j=z)).eq_empty_or_nonempty with e|⟨j,hj⟩
    · simp [e]
    obtain ⟨m,n⟩ := mem_filter.mp hj
    have jl := (mem_inter.mp (mem_filter.mp m).1).1
    apply le_trans _ (card_le_two (a := j) (b := f (g j)))
    apply card_le_card
    intro k hk
    obtain ⟨s,r⟩ := mem_filter.mp hk
    obtain ⟨kl,kc⟩ := mem_inter.mp (mem_filter.mp s).1
    have p := H.sid kc (mode.mem (H.sub (li _ kl))) (sub jl) (mode.mem (H.sub (li _ jl)))
      (r.trans n.symm)
    exact p.elim (fun e => mem_insert.mpr (.inl e.1))
      (fun e => mem_insert.mpr (.inr (mem_singleton.mpr e.1)))
  have cost : F.card ≤ (W \ L).card*3 :=
    card_biUnion_le_card_mul _ _ _ (fun x _ => H.responses_le mode x)
  obtain ⟨X,sz,rg⟩ := H.sp {t,f 0} (card_le_two.trans (by decide))
  have cov : (D \ (B ∪ Y)).card ≤ (X ∪ F).card := by
    apply card_le_card_of_injOn g
    · intro j hj
      obtain ⟨m,n⟩ := mem_sdiff.mp hj
      have jl := (mem_inter.mp m).1
      have v : g j ∈ C := li j jl
      by_cases z : g j ∈ X
      · exact mem_union_left _ z
      have l : j+j ∈ A := Classical.byContradiction fun q =>
        n (mem_union_left _ (mem_filter.mpr ⟨m,q⟩))
      have r : j+f (g j) ∈ A := Classical.byContradiction fun q =>
        n (mem_union_right _ (mem_filter.mpr ⟨m,q⟩))
      exact mem_union_right _ (H.force hp empty mode li v (by unfold g; abel)
        (rg _ (H.sub v) z) l r)
    exact gi.injOn
  have lm : (L \ C).card ≤ a := (card_le_card (show L \ C ⊆ W \ C from
    fun _ h => mem_sdiff.mpr ⟨sub (sdiff_subset h),(mem_sdiff.mp h).2⟩)).trans H.rare
  have dm : (L \ C).card+D.card=L.card := card_sdiff_add_card_inter L C
  have := card_sdiff_add_card_eq_card sub
  have := card_union_le B Y
  have := card_union_le X F
  have := remove D (B ∪ Y)
  have := H.big
  have := H.ne
  have := card_le_card H.sub
  omega

lemma inside (hp : 3 < p) (empty : E=∅) :
    ∃ r ∈ W, r+r ∈ A ∧ ∀ x ∈ W, x ≠ r → Good W x := by
  let U := W.filter fun x => ¬Good W x
  have inj := triple_inj hp
  have dbl (w) (hw : w ∈ W) (nw : ¬Good W w) : w+w ∈ A := by
    by_contra n
    let S := W.filter fun x => triple x-(w+w) ∈ C
    have low : (reach W C (w+w)).card ≤ S.card := by
      apply le_trans _ (card_image_le (s := S) (f := fun i => triple i-(w+w)))
      apply card_le_card
      intro c hc
      obtain ⟨cc,j,hj,e⟩ := mem_filter.mp hc
      have eq : triple j-(w+w)=c := by linear_combination -e
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rw [eq];exact cc⟩,eq⟩
    have mode : Mode A W (w+w) (fun _ => w) := .inr ⟨w,hw,nw,n,rfl,fun _ => rfl⟩
    apply H.impossible hp empty mode (show S ⊆ W from filter_subset _ _) _
      (fun i hi => (mem_filter.mp hi).2)
    have := H.double inj hw (uniqDouble nw hw) n
    have := remove C (reach W C (w+w))
    have := H.rare
    have := remove W C
    omega
  have one : U.card ≤ 1 := by
    by_contra! bad
    obtain ⟨i,hi,j,hj,n⟩ := one_lt_card.mp bad
    have all (x) (hx : x ∈ W) (nx : ¬Good W x) : ∃ K d, Chart W C a (triple x) K d :=
      H.records hp hx nx (dbl _ hx nx) (by simp [empty])
    obtain ⟨w,ni⟩ := mem_filter.mp hi
    obtain ⟨v,nj⟩ := mem_filter.mp hj
    obtain ⟨_,t,out,L,sub,big,li⟩ := H.all_records hp all w ni v nj n
    exact H.impossible hp empty (show Mode A W t id from .inl ⟨out,fun _ => rfl⟩) sub big li
  rcases U.eq_empty_or_nonempty with e|⟨r,hr⟩
  · have ex : ∃ i ∈ C, i+i ∈ A := by
      by_contra! bad
      have h : C.card ≤ (omitted W A).card := by
        apply card_le_card_of_injOn (fun i => i+i) (fun _ m => H.absent m (H.sub m) (bad _ m))
        intro i hi j hj eq
        exact (H.sid hi (H.sub hi) (H.sub hj) (H.sub hj) eq).elim And.left And.left
      have := H.omitted_le inj
      have := H.ne
      have := H.big
      omega
    obtain ⟨i,hi,m⟩ := ex
    refine ⟨_,H.sub hi,m,fun x hx _ => ?_⟩
    by_contra n
    have z : x ∈ U := mem_filter.mpr ⟨hx,n⟩
    rw [e] at z
    contradiction
  obtain ⟨m,n⟩ := mem_filter.mp hr
  exact ⟨_,m,dbl _ m n,fun x hx ne => Classical.byContradiction fun k =>
    ne (card_le_one.mp one _ (mem_filter.mpr ⟨hx,k⟩) r hr)⟩

end Frame

end
end Green27.Sign
