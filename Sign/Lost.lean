module
public import Sign.Omissions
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

lemma rich (inj : Function.Injective (triple : G → G))
    (h : lost W A z) (small : 4*(reach W C z).card ≤ 3*C.card) :
    C.card ≤ 5*(C.filter fun c => ∃ u ∈ W, ticket W C A z c u).card := by
  obtain ⟨na,x,hx,y,hy,xy,rfl,un⟩ := h
  obtain ⟨X,sz,reg⟩ := H.sp E ((H.residual inj).1.trans (by decide))
  let S := (C.filter fun c => ∃ u ∈ W, ticket W C A (x+y) c u)
  let R := reach W C (x+y)
  have sub : C ⊆ S ∪ R ∪ (holes C A x ∪ holes C A y) ∪ X ∪ {x,y} := by
    intro c hc
    by_contra n
    simp only [mem_union,mem_insert,mem_singleton,not_or] at n
    obtain ⟨⟨⟨⟨ns,nr⟩,nx,ny⟩,nz⟩,cx,cy⟩ := n
    have ac := (mem_filter.mp (show c ∈ row C A x from
      Classical.byContradiction fun no => nx (mem_sdiff.mpr ⟨hc,no⟩))).2
    have bc := (mem_filter.mp (show c ∈ row C A y from
      Classical.byContradiction fun no => ny (mem_sdiff.mpr ⟨hc,no⟩))).2
    exact ns (mem_filter.mpr ⟨hc,H.makeTicket hx hy xy un na hc cx cy (reg _ (H.sub hc) nz) ac bc nr⟩)
  have k := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (card_union_le S R) ((card_union_le _ _).trans
        (Nat.add_le_add (H.star inj hx) (H.star inj hy))))) sz)) card_le_two))
  change 4*R.card ≤ _ at small
  change C.card ≤ 5*S.card
  have := H.big
  have := H.ne
  omega

lemma off_count (inj : Function.Injective (triple : G → G)) (Y : Finset G)
    (ok : ∀ z ∈ Y, lost W A z) : Y.card ≤ 1320*a+1 := by
  let I := Y.filter fun z => 4*(reach W C z).card ≤ 3*C.card
  have m : (Y \ I).card ≤ 1 := by
    have k (z) (hz : z ∈ Y \ I) : 3*C.card < 4*(reach W C z).card :=
      lt_of_not_ge fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨sdiff_subset hz,h⟩)
    apply atMost
    intro x hx y hy
    by_contra n
    have := k _ hx
    have := k _ hy
    have := H.reach_pair inj n
    have := H.big
    have := H.ne
    have := H.rare
    have := remove W C
    omega
  let R (z : G) := C.filter fun c => ∃ u ∈ W, ticket W C A z c u
  let B (u : G) := C.filter fun c => ∃ z, ticket W C A z c u
  let D (u : G) := (B u).biUnion fun c =>
    (I.filter fun z => ticket W C A z c u) ×ˢ ({c} : Finset G)
  have d (u) (_ : u ∈ W) : (D u).card ≤ 3*(44*a) := by
    refine (card_biUnion_le_card_mul _ _ (44*a) ?_).trans
      (Nat.mul_le_mul_right _ (H.ticket_inputs u))
    intro c _
    simpa using H.ticket_values c u inj I
  let F := I.biUnion fun z => ({z} : Finset G) ×ˢ R z
  have low : I.card*C.card ≤ 5*F.card := by
    have lo := sum_le_sum (s := I) (fun z hz =>
      H.rich inj (ok _ (mem_filter.mp hz).1) (mem_filter.mp hz).2)
    rw [sum_const,smul_eq_mul,← mul_sum] at lo
    apply lo.trans
    apply Nat.mul_le_mul_left
    unfold F
    rw [card_biUnion]
    · simp [R]
    intro i _ j _ n
    exact disjoint_left.mpr fun t hi hj => n ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))
  have sub : F ⊆ W.biUnion D := by
    rintro ⟨z,c⟩ h
    obtain ⟨i,hi,g⟩ := mem_biUnion.mp h
    obtain ⟨zi,ci⟩ := mem_product.mp g
    change z ∈ ({i} : Finset G) at zi
    obtain rfl := mem_singleton.mp zi
    obtain ⟨cc,u,hu,k⟩ := mem_filter.mp ci
    exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨cc,z,k⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hi,k⟩,mem_singleton_self _⟩⟩⟩
  have up := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ d)
  have := H.big
  have := H.ne
  have := H.rare
  have := remove W C
  have w : W.card ≤ 2*C.card := by omega
  have bound : I.card ≤ 1320*a := by
    apply le_of_mul_le_mul_right _ (show 0<C.card by omega)
    nlinarith only [low,up,Nat.mul_le_mul_right a w]
  have := remove Y I
  omega

end Frame
end
end Green27.Sign
