module
public import Sign.Tests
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

lemma debris_le : (debris W C E).card ≤ 3*(a*a) := by
  have le := card_le_card H.sub
  apply (card_union_le _ _).trans
  apply le_trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add H.few (card_add_le.trans H.thin))) (card_image_le.trans (le.trans H.cap)))
  omega

lemma budget (e : G) (U : Finset G) (sub : U ⊆ C)
    (deg : (adj C E e).card ≤ 10*a) (size : 20*a ≤ (U \ reach W C e).card)
    (alt : ∀ c ∈ U, ∀ d ∈ U, c ≠ d → c+d ∈ A → obstruct W A e c d) :
    30*(a*a) ≤ (escapes W C E e).card := by
  obtain ⟨X,hx,reg⟩ := H.sp {-e} (by simp)
  let V := (U \ reach W C e) \ (X ∪ adj C E e)
  have vc : V ⊆ C := sdiff_subset.trans (sdiff_subset.trans sub)
  have big : 9*a ≤ V.card := by
    have := remove (U \ reach W C e) (X ∪ adj C E e)
    have := card_union_le X (adj C E e)
    unfold V
    omega
  let D := C.image fun c => (c,c)
  let L := ((C ×ˢ C).filter fun i => i.1+i.2 ∈ (C+C) \ A)
  let B := D ∪ L ∪ clash C E e ∪ stray C W e
  have bl : B.card ≤ 7*(a*a) := by
    have k : D.card ≤ a*a := card_image_le.trans ((card_le_card H.sub).trans H.cap)
    have l : L.card ≤ a*a*2 := (H.pair_cost _).trans (Nat.mul_le_mul_right _ H.lack)
    have m := (H.clash_le e).trans (Nat.mul_le_mul_right 2 H.few)
    have n := (H.stray_le e).trans (Nat.mul_le_mul_right 2 H.cap)
    have := card_union_le D L
    have := card_union_le (D ∪ L) (clash C E e)
    have := card_union_le (D ∪ L ∪ clash C E e) (stray C W e)
    unfold B
    omega
  let S := ((V ×ˢ V) \ B)
  have t : S.card ≤ (escapes W C E e).card * 2 := by
    let F (q : G × G) := e+(q.1+q.2)
    apply fibers F
    · rintro ⟨c,d⟩ h
      obtain ⟨m,n⟩ := mem_sdiff.mp h
      obtain ⟨cv,dv⟩ := mem_product.mp m
      have hc := vc cv
      have hd := vc dv
      obtain ⟨cm,cn⟩ := mem_sdiff.mp cv
      obtain ⟨dm,dn⟩ := mem_sdiff.mp dv
      obtain ⟨cu,cr⟩ := mem_sdiff.mp cm
      obtain ⟨du,dr⟩ := mem_sdiff.mp dm
      simp only [B,mem_union,not_or] at n cn dn
      have cd : c ≠ d := by rintro rfl; exact n.1.1.1 (mem_image_of_mem _ hc)
      have ac : c+d ∈ A := Classical.byContradiction fun na =>
        n.1.1.2 (mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd⟩,mem_sdiff.mpr ⟨add_mem_add hc hd,na⟩⟩)
      have yes := H.escape hc hd cd (reg _ (H.sub hc) cn.1) (reg _ (H.sub hd) dn.1)
        cr dr cn.2 dn.2 n.1.2 n.2 (alt _ cu _ du cd ac)
      exact mem_filter.mpr ⟨yes,c,hc,d,hd,cd,cn.2,dn.2,n.1.2,rfl⟩
    intro z _
    have q := H.pair_cost {z-e}
    rw [card_singleton,one_mul] at q
    apply le_trans _ q
    apply card_le_card
    intro i hi
    obtain ⟨m,n⟩ := mem_filter.mp hi
    obtain ⟨f,g⟩ := mem_product.mp (sdiff_subset m : i ∈ V ×ˢ V)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨vc f,vc g⟩,mem_singleton.mpr
      (by unfold F at n; linear_combination n)⟩
  have l : V.card*V.card ≤ S.card+B.card := by simpa [S] using remove (V ×ˢ V) B
  nlinarith only [l,bl,t,Nat.mul_le_mul big big]

lemma boundEscape {I : Finset G} (sub : I ⊆ E)
    (lo : ∀ e ∈ I, 30*(a*a) ≤ (escapes W C E e).card) :
    10*I.card ≤ E.card := by
  have hit : ∀ z ∈ E+debris W C E, (I.filter fun i => z ∈ escapes W C E i).card ≤ 1 := by
    intro z _
    apply atMost
    intro i hi j hj
    obtain ⟨_,c,hc,d,hd,n,ca,da,nc,eq⟩ := mem_filter.mp (mem_filter.mp hi).2
    obtain ⟨_,x,hx,y,hy,m,_,_,_,eq'⟩ := mem_filter.mp (mem_filter.mp hj).2
    exact Frame.matchE hc hd n ca da nc (sub (mem_filter.mp hj).1) hx hy m (eq.trans eq'.symm)
  have k := pack lo (fun _ _ => filter_subset _ _) hit
  rw [mul_one] at k
  have h := k.trans (card_add_le.trans (Nat.mul_le_mul_left _ H.debris_le))
  have := H.ne
  apply le_of_mul_le_mul_right _ (show 0 < 3*(a*a) by have : 0<a := (by omega); positivity)
  nlinarith only [h]

lemma residual (inj : Function.Injective (triple : G → G)) :
    E.card ≤ 1 ∧ ∀ e ∈ E, (C \ reach W C e).card ≤ 20*a := by
  let B := E.filter fun e => 10*a < (adj C E e).card
  let J := (E \ B).filter fun e => 20*a ≤ (C \ reach W C e).card
  have sub : J ⊆ E := (filter_subset _ _).trans sdiff_subset
  have j : 10*J.card ≤ E.card := by
    apply H.boundEscape sub
    intro e he
    obtain ⟨m,big⟩ := mem_filter.mp he
    obtain ⟨ee,n⟩ := mem_sdiff.mp m
    have deg : (adj C E e).card ≤ 10*a := le_of_not_gt fun gt => n (mem_filter.mpr ⟨ee,gt⟩)
    apply H.budget e C Subset.rfl deg big
    intro c _ d _ _ ok
    obtain ⟨ea,no⟩ := mem_sdiff.mp (H.err ▸ ee : e ∈ A \ (W+W))
    obtain ⟨i,hi,k,hk,eq,ne⟩ := H.ok _ ea _ ok
    refine ⟨_,hi,_,hk,eq,?_,?_,?_⟩
    · intro t; exact ne (.inr ⟨by linear_combination eq+t,t.symm⟩)
    · intro t; exact ne (.inl ⟨by linear_combination eq+t,t.symm⟩)
    rintro ⟨u,hu,v,hv,h⟩
    apply no
    exact mem_add.mpr ⟨_,hu,_,hv,by
      rcases h with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|⟨r,s⟩ <;> rw [r,s] at eq <;> linear_combination -eq⟩
  have rest : ((E \ B) \ J).card ≤ 1 := by
    have sm (e) (he : e ∈ (E \ B) \ J) : C.card ≤ (reach W C e).card + 20*a := by
      obtain ⟨m,n⟩ := mem_sdiff.mp he
      have k : ¬20*a ≤ (C \ reach W C e).card := fun l => n (mem_filter.mpr ⟨m,l⟩)
      have := remove C (reach W C e)
      omega
    apply atMost
    intro e he f hf
    by_contra n
    have := H.reach_pair inj n
    have := sm _ he
    have := sm _ hf
    have := H.big
    have := H.ne
    have := H.rare
    have := remove W C
    omega
  have b : 10*B.card ≤ E.card := H.fewAdj
  have := remove E B
  have := remove (E \ B) J
  refine ⟨by omega, fun e he => ?_⟩
  have nb : e ∉ B := fun m => by have := card_pos.mpr (show B.Nonempty from ⟨_,m⟩); omega
  by_contra! gt
  have := card_pos.mpr (show J.Nonempty from ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,nb⟩,gt.le⟩⟩)
  omega

end Frame
end
end Green27.Sign
