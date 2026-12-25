module
public import Sign.Count

@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

variable {G : Type*} [CommRing G] [DecidableEq G]
  {A W P C E : Finset G} {a : ℕ} {e c d u v x y : G}

def row (C A : Finset G) (w : G) := C.filter fun c => w+c ∈ A
def holes (C A : Finset G) (w : G) := C \ row C A w
def triple (u : G) := u+u+u
def reach (W C : Finset G) (e : G) := C.filter fun c => ∃ u ∈ W, e+c = triple u

/-- The regular part of a square model, after translating the ambient set. -/
structure Frame (A W C E : Finset G) (a : ℕ) : Prop where
  ok : NoUniqueSums A
  sub : C ⊆ W
  reg : ∀ c ∈ C, Regular W ∅ c
  sp : Sparse W a 8
  wide : Sparse W (W.card/10) (a+1)
  ne : 10 ≤ a
  big : 1000000*a ≤ C.card
  cap : W.card ≤ a*a
  thin : (W \ C).card * W.card ≤ a*a
  err : E = A \ (W+W)
  few : E.card ≤ a*a
  lack : ((C+C) \ A).card ≤ a*a
  low : ∀ w ∈ W, a ≤ (row C A w).card
  high : ∀ w ∉ W, (row C A w).card ≤ 4*a

namespace Frame

variable (H : Frame A W C E a)
include H

lemma one (hc : c ∈ C) : c ∈ W := H.sub hc

lemma dec (he : e ∈ A) : (∃ x ∈ W, ∃ y ∈ W, x+y=e) ∨ e ∈ E := by
  by_cases h : e ∈ W+W
  · exact .inl (mem_add.mp h)
  exact .inr (H.err.symm ▸ mem_sdiff.mpr ⟨he,h⟩)

lemma rare : (W \ C).card ≤ a := by
  have hc := H.big
  have le := card_le_card H.sub
  have ha := H.ne
  have q : a ≤ W.card := by omega
  exact le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ q).trans H.thin) (by omega : 0<a)

lemma sid (hc : c ∈ C) (hd : d ∈ W) (hu : u ∈ W) (hv : v ∈ W) (eq : c+d=u+v) :
    c=u ∧ d=v ∨ c=v ∧ d=u := pair (H.reg _ hc) (H.sub hc) hd hu hv eq

lemma dif (hc : c ∈ C) (hd : d ∈ C) (hu : u ∈ C) (hv : v ∈ C)
    (n : c ≠ d) (eq : c-d=u-v) : c=u ∧ d=v := by
  rcases H.sid hc (H.sub hv) (H.sub hu) (H.sub hd) (by linear_combination eq) with h|h
  · exact ⟨h.1,h.2.symm⟩
  exact (n h.1).elim

lemma reach_pair (inj : Function.Injective (triple : G → G)) (n : x ≠ y) :
    (reach W C x).card + (reach W C y).card ≤ W.card + 1 := by
  let U (z : G) := W.filter fun u => triple u-z ∈ C
  have size (z : G) : (reach W C z).card ≤ (U z).card := by
    apply le_trans _ (card_image_le (s := U z) (f := fun u => triple u-z))
    apply card_le_card
    intro c hc
    obtain ⟨cc,u,hu,eq⟩ := mem_filter.mp hc
    have e : triple u-z=c := by linear_combination -eq
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,by rw [e]; exact cc⟩,e⟩
  have k : (U x ∩ U y).card ≤ 1 := by
    apply atMost
    intro i hi j hj
    obtain ⟨ix,iy⟩ := mem_inter.mp hi
    obtain ⟨jx,jy⟩ := mem_inter.mp hj
    have eq := H.dif (mem_filter.mp ix).2 (mem_filter.mp iy).2 (mem_filter.mp jx).2
      (mem_filter.mp jy).2 (by intro h; exact n (sub_right_inj.mp h)) (by abel)
    have t := sub_left_inj.mp eq.1
    exact inj t
  have l : (U x ∪ U y).card ≤ W.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := card_union_add_card_inter (U x) (U y)
  have := size x
  have := size y
  omega

lemma pair_cost (S : Finset G) :
    ((C ×ˢ C).filter fun i => i.1+i.2 ∈ S).card ≤ S.card*2 := by
  apply fibers (fun i : G × G => i.1+i.2)
  · exact fun _ h => (mem_filter.mp h).2
  intro z hz
  rcases (((C ×ˢ C).filter fun i => i.1+i.2 ∈ S).filter
    fun i => i.1+i.2=z).eq_empty_or_nonempty with h|⟨⟨c,d⟩,h⟩
  · rw [h]; simp
  obtain ⟨cd,eq⟩ := mem_filter.mp h
  obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp cd).1
  apply le_trans _ (card_le_two (a := (c,d)) (b := (d,c)))
  apply card_le_card
  rintro ⟨u,v⟩ huv
  obtain ⟨uv,ev⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp uv).1
  rcases H.sid hc (H.sub hd) (H.sub hu) (H.sub hv) (eq.trans ev.symm) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

end Frame

end
end Green27.Sign
