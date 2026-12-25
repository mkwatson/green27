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

def Record (W : Finset G) (s c u : G) := ∃ v ∈ W, v ≠ c ∧ s+c=triple u+v
def Chart (W C : Finset G) (a : ℕ) (s : G) (J : Finset G) (d : G → G) :=
  J ⊆ W ∧ W.card ≤ J.card+45*a ∧ Set.InjOn d J ∧
  ∀ i ∈ J, d i ∈ C ∧ Record W s (d i) i

namespace Frame
variable (H : Frame A W C E a)
include H

lemma chart (s : G) (U : Finset G) (sub : U ⊆ C) (large : C.card ≤ U.card + 44*a)
    (ex : ∀ c ∈ U, ∃ u ∈ W, Record W s c u) :
    ∃ J d, Chart W C a s J d := by
  have pick (c) : ∃ u, c ∈ U → u ∈ W ∧ Record W s c u := by
    by_cases h : c ∈ U
    · obtain ⟨u,hu,r⟩ := ex _ h
      exact ⟨_,fun _ => ⟨hu,r⟩⟩
    exact ⟨0,fun k => (h k).elim⟩
  choose F hF using pick
  have fi : Set.InjOn F U := by
    intro c hc d hd e
    obtain ⟨x,hx,nx,ex⟩ := (hF _ hc).2
    obtain ⟨y,hy,_,ey⟩ := (hF _ hd).2
    rw [e] at ex
    exact (H.sid (sub hc) hy (H.sub (sub hd)) hx (by linear_combination ex-ey)).elim
      And.left (fun k => (nx k.1.symm).elim)
  let J := U.image F
  have get (i) : ∃ c, i ∈ J → c ∈ U ∧ F c=i := by
    by_cases h : i ∈ J
    · obtain ⟨c,hc,eq⟩ := mem_image.mp h
      exact ⟨c,fun _ => ⟨hc,eq⟩⟩
    exact ⟨0,fun n => (h n).elim⟩
  choose d hd using get
  refine ⟨J,d,image_subset_iff.mpr (fun _ h => (hF _ h).1),?_,?_,?_⟩
  · have := remove W C
    have := H.rare
    unfold J
    rw [card_image_of_injOn fi]
    omega
  · intro i hi j hj eq
    exact (hd i hi).2.symm.trans ((congrArg F eq).trans (hd j hj).2)
  intro i hi
  obtain ⟨m,e⟩ := hd _ hi
  have r := (hF _ m).2
  rw [e] at r
  exact ⟨sub m, r⟩

end Frame

variable {p : ℕ} [Fact p.Prime] {A' W' C' E' : Finset (ZMod p)} {w b : ZMod p}

lemma triple_inj (hp : 3 < p) : Function.Injective (triple : ZMod p → ZMod p) := by
  have n : (3 : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
  intro i j e
  unfold triple at e
  exact mul_left_cancel₀ n (by linear_combination e)

lemma uniqDouble (no : ¬Good W' w) (hw : w ∈ W') : solo W' w w := by
  intro x hx y hy eq
  by_contra n
  exact no ⟨x,hx,y,hy,w,hw,congrArg (· + w) eq,fun h => n (.inl ⟨h.1.symm,h.2.1.symm⟩)⟩

lemma original {u v x y : ZMod p} (no : ¬Good W' w)
    (hu : u ∈ W') (hv : v ∈ W') (hx : x ∈ W') (hy : y ∈ W')
    (eq : triple w+b=u+v+(x+y))
    (alt : ¬ ((w+w=u+v ∧ w+b=x+y) ∨ (w+w=x+y ∧ w+b=u+v))) :
    ¬ (b=u ∨ b=v ∨ b=x ∨ b=y) := by
  have all (i j k) (hi : i ∈ W') (hj : j ∈ W') (hk : k ∈ W') (e : triple w=i+j+k) :
      i=w ∧ j=w ∧ k=w := Classical.byContradiction fun n => no ⟨_,hi,_,hj,_,hk,e,n⟩
  rintro (r|r|r|r)
  · obtain ⟨q,s,t⟩ := all _ _ _ hv hx hy (by linear_combination eq-r)
    exact alt (.inr ⟨by rw [s,t],by rw [q,r,add_comm]⟩)
  · obtain ⟨q,s,t⟩ := all _ _ _ hu hx hy (by linear_combination eq-r)
    exact alt (.inr ⟨by rw [s,t],by rw [q,r]⟩)
  · obtain ⟨q,s,t⟩ := all _ _ _ hu hv hy (by linear_combination eq-r)
    exact alt (.inl ⟨by rw [q,s],by rw [t,r,add_comm]⟩)
  · obtain ⟨q,s,t⟩ := all _ _ _ hu hv hx (by linear_combination eq-r)
    exact alt (.inl ⟨by rw [q,s],by rw [t,r]⟩)

lemma Frame.records (H : Frame A' W' C' E' a) (hp : 3 < p)
    (hw : w ∈ W') (no : ¬Good W' w) (dbl : w+w ∈ A')
    (out : ∀ e ∈ E', ¬Supplies W' e w) :
    ∃ J d, Chart W' C' a (triple w) J d := by
  have inj := triple_inj hp
  let P := insert (triple w) E'
  have l : P.card ≤ 8 := (card_insert_le _ _).trans
    (by have := (H.residual inj).1; omega)
  obtain ⟨X,sz,rg⟩ := H.sp P l
  let U := row C' A' w \ X
  have sub : U ⊆ C' := sdiff_subset.trans (filter_subset _ _)
  have size : C'.card ≤ U.card + 44*a := by
    have k := H.star inj hw
    unfold holes at k
    have := remove C' (row C' A' w)
    have := remove (row C' A' w) X
    unfold U
    omega
  apply H.chart _ _ sub size
  intro c hc
  have yes := (mem_filter.mp (mem_sdiff.mp hc).1).2
  obtain ⟨i,hi,j,hj,eq,alt⟩ := H.ok _ dbl (w+c) yes
  have f : triple w+c=i+j := by unfold triple; linear_combination eq
  have cw := H.sub (sub hc)
  have rc := rg _ cw (mem_sdiff.mp hc).2
  have cp : ∀ x, occ x [c] ≤ 2 := by intro x; simp [occ]; split <;> decide
  have mark : Half.Cost P 1 (triple w) := Half.unit (mem_insert_self _ _)
  have tag (x) (hx : x ∈ E') : Half.Cost P 1 x := Half.unit (mem_insert_of_mem hx)
  have bad (r s) (hr : r ∈ E') (hs : s ∈ A') (g : triple w+c=r+s) : False := by
    rcases H.dec hs with ⟨x,hx,y,hy,rfl⟩|t
    · have k := rc [c] [x,y] (.inl (by simp)) (by simp [cw]) (by simp [hx,hy]) cp (cap2 _ _)
        (by convert ((tag r hr).minus mark).up Subset.rfl (show 1+1 ≤ 256 by decide) using 1
            simp; linear_combination g)
      by_cases n : c=x
      · exact out _ hr ⟨_,hy,by change triple w=_; linear_combination g-n⟩
      by_cases m : c=y
      · exact out _ hr ⟨_,hx,by change triple w=_; linear_combination g-m⟩
      simp [occ,n,m] at k
    have k := rc [c] [] (.inl (by simp)) (by simp [cw]) (by simp) cp (by simp [occ])
      (by convert (((tag r hr).plus (tag s t)).minus mark).up Subset.rfl
            (show 1+1+1 ≤ 256 by decide) using 1
          simp; linear_combination g)
    simp [occ] at k
  rcases H.dec hi with ⟨u,hu,v,hv,rfl⟩|r
  case inr => exact (bad _ _ r hj f).elim
  rcases H.dec hj with ⟨x,hx,y,hy,rfl⟩|r
  case inr => exact (bad _ _ r hi (f.trans (add_comm _ _))).elim
  have n := original no hu hv hx hy f alt
  by_cases k : high4 u v x y
  · obtain ⟨i,wi,j,wj,e,form⟩ := high_out hu hv hx hy k
    refine ⟨i,wi,j,wj,?_,f.trans e⟩
    intro q
    have wi' := inj (add_right_cancel (show triple w+c=triple i+c by rw [f,e,q]))
    rw [← wi',q] at form
    exact alt (by grind)
  have k' := rc [c] [u,v,x,y] (.inl (by simp)) (by simp [cw]) (by simp [hu,hv,hx,hy])
    cp (capFour k) (by
      convert ((Half.Cost.zero P 0).minus mark).up Subset.rfl (show 0+1 ≤ 256 by decide) using 1
      simp; linear_combination f)
  push Not at n
  simp [occ,n.1,n.2.1,n.2.2.1,n.2.2.2] at k'

end
end Green27.Sign
