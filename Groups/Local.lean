/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.TwiceOdd
public import Mathlib.Algebra.Pointwise.Stabilizer

/-! When small primes are fixed, a bounded subgroup determines the exact answer. -/
@[expose] public section
namespace Green27.Groups
open Finset
open scoped Classical Pointwise
noncomputable section

def cap (k : ℕ) := (k + 2^(k-1)).choose (2^(k-1))

def LocalLaw : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Finite G], 3 ≤ Nat.card G → ∀ k : ℕ,
    Green27.minimum G ≤ k ↔
      ∃ K : AddSubgroup G, 3 ≤ Nat.card K ∧ Nat.card K ≤ cap k ∧ Green27.minimum K ≤ k

section
variable {G : Type*} [AddCommGroup G] {A : Finset G}

def first (A : Finset G) (t : ℕ) (x : G) := A.filter fun a => x-a ∈ (t-1) • A

lemma enough {B : Finset G} (ok : NoUniqueSums B) (ne : B.Nonempty) :
    2 ≤ B.card := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨c,hc,d,_,e,n⟩ := ok _ ha _ ha
  exact one_lt_card.mpr ⟨a,ha,c,hc,
    fun p => n (.inl ⟨p,add_left_cancel (e.trans (by rw [p]))⟩)⟩

/-- The possible first letters of a doubled word either include the whole
alphabet or outnumber those of the smaller half with fewer choices. -/
lemma first_grows (ok : NoUniqueSums A) (opt : A.card = Green27.minimum G)
    (j : ℕ) {x : G} (hx : x ∈ ((2:ℕ)^j) • A) :
    first A (2^j) x = A ∨ j+1 ≤ (first A (2^j) x).card := by
  induction j generalizing x with
  | zero =>
    right
    rw [pow_zero,one_nsmul] at hx
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by simp⟩⟩
  | succ j ih =>
    let t := (2:ℕ)^j
    have tp : 1 ≤ t := by unfold t; exact Nat.succ_le_of_lt (by positivity)
    rw [pow_succ,mul_two,add_nsmul] at hx
    rw [pow_succ,mul_two]
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    let X := first A t u
    let Y := first A t v
    let W := first A (t+t) (u+v)
    have embed {a b : G} (hb : b ∈ t • A) : first A t a ⊆ first A (t+t) (a+b) := by
      intro c hc
      obtain ⟨ca,r⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨ca,by
        rw [show t+t-1=t-1+t by omega,add_nsmul,add_sub_right_comm]
        exact add_mem_add r hb⟩
    have xs : X ⊆ W := embed hv
    have ys : Y ⊆ W := by unfold W; rw [add_comm u v]; exact embed hu
    have ws : W ⊆ A := filter_subset _ _
    change W=A ∨ j+1+1 ≤ W.card
    by_cases eq : W=A
    · exact .inl eq
    right
    by_contra! low
    have full {a : G} (ha : a ∈ t • A) (sub : first A t a ⊆ W) : first A t a = W := by
      rcases ih ha with all|many
      · exact (eq (Subset.antisymm ws (all ▸ sub))).elim
      exact eq_of_subset_of_card_le sub (by change j+1 ≤ (first A t a).card at many; omega)
    have xu : X = W := full hu xs
    have yv : Y = W := full hv ys
    have wn : W.Nonempty := by
      obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (show u ∈ (t-1) • A + A by
        rw [←succ_nsmul,Nat.sub_add_cancel tp]; exact hu)
      exact ⟨b,xs (mem_filter.mpr ⟨hb,by rw [←e,add_sub_cancel_right]; exact ha⟩)⟩
    have closed : NoUniqueSums W := by
      intro a ha b hb
      obtain ⟨c,hc,d,hd,e,n⟩ := ok a (ws ha) b (ws hb)
      have ua : u-a ∈ (t-1) • A := (mem_filter.mp (show a ∈ X from xu.symm ▸ ha)).2
      have vb : v-b ∈ (t-1) • A := (mem_filter.mp (show b ∈ Y from yv.symm ▸ hb)).2
      have lift {i l : G} (hi : i ∈ A) (hl : l ∈ A) (il : a+b=i+l) : i ∈ W := by
        refine mem_filter.mpr ⟨hi,?_⟩
        rw [show t+t-1=(t-1+(t-1))+1 by omega,succ_nsmul,add_nsmul]
        have h : u+v-i = (u-a)+(v-b)+l := by rw [sub_add_sub_comm,il]; abel
        rw [h]; exact add_mem_add (add_mem_add ua vb) hl
      exact ⟨_,lift hc hd e,_,lift hd hc (e.trans (add_comm _ _)),e,n⟩
    have lt := card_lt_card (show W ⊂ A from ⟨ws,fun g => eq (Subset.antisymm ws g)⟩)
    exact lt.not_ge (opt.le.trans (min_le (enough closed wn) closed))

theorem support [Finite G] (z : 0 ∈ A) (ok : NoUniqueSums A)
    (opt : A.card = Green27.minimum G) {k : ℕ} (bound : A.card ≤ k) :
    ∃ K : AddSubgroup G, Nat.card K ≤ cap k ∧ ∀ a ∈ A, a ∈ K := by
  let t := (2:ℕ)^(k-1)
  let T := t • A
  let K := AddAction.stabilizer G T
  have sub (a : G) (ha : a ∈ A) : a ∈ K := by
    apply AddAction.mem_stabilizer_finset'.mpr
    intro x hx
    have eq : first A t x = A := by
      rcases first_grows ok opt (k-1) hx with done|large
      · exact done
      apply eq_of_subset_of_card_le (filter_subset _ _)
      exact bound.trans ((show k ≤ k-1+1 by omega).trans large)
    have rest : x-0 ∈ (t-1) • A := (mem_filter.mp (show (0:G) ∈ first A t x by rw [eq]; exact z)).2
    rw [sub_zero] at rest
    have p : 1 ≤ t := by unfold t; exact Nat.succ_le_of_lt (by positivity)
    change a+x ∈ t • A
    have u := add_mem_add rest ha
    rwa [←succ_nsmul,Nat.sub_add_cancel p,add_comm x a] at u
  have tz : 0 ∈ T := zero_mem_nsmul z
  have inclusion (x : K) : x.val ∈ T := by
    have h : x.val + 0 ∈ T := AddAction.mem_stabilizer_finset'.mp x.property tz
    rwa [add_zero] at h
  let g : K → T := fun x => ⟨x.val,inclusion x⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun y : T => y.val) e)
  have small : Nat.card K ≤ T.card := by simpa using Nat.card_le_card_of_injective g inj
  exact ⟨K,small.trans ((card_nsmul_le_choose A t).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right bound _))),sub⟩

lemma restrict_subgroup (ok : NoUniqueSums A) {K : AddSubgroup G} (sub : ∀ a ∈ A, a ∈ K) :
    ∃ S : Finset K, S.card = A.card ∧ NoUniqueSums S := by
  let S := A.subtype (· ∈ K)
  have mem (x : K) : x ∈ S ↔ x.val ∈ A := mem_subtype
  have eq : S.image K.subtype = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem y).mp hy
    intro hx
    exact mem_image.mpr ⟨⟨x,sub _ hx⟩,(mem _).mpr hx,rfl⟩
  refine ⟨S,(card_image_of_injective S K.subtype_injective).symm.trans (congrArg card eq),?_⟩
  intro a ha b hb
  obtain ⟨c,hc,d,hd,e,n⟩ := ok _ ((mem a).mp ha) _ ((mem b).mp hb)
  refine ⟨⟨c,sub _ hc⟩,(mem _).mpr hc,⟨d,sub _ hd⟩,(mem _).mpr hd,Subtype.ext e,?_⟩
  rintro (⟨r,s⟩|⟨r,s⟩)
  · exact n (.inl ⟨congrArg Subtype.val r,congrArg Subtype.val s⟩)
  exact n (.inr ⟨congrArg Subtype.val r,congrArg Subtype.val s⟩)

end

theorem local_law : LocalLaw := by
  intro G _ _ size k
  constructor
  · intro h
    obtain ⟨A,eq,sz,ok⟩ := attained G size
    obtain ⟨V,z,vc,good⟩ := shift (card_pos.mp (by omega)) ok
    obtain ⟨K,small,sub⟩ := support (k := k) z good (vc.trans eq) (by omega)
    obtain ⟨S,sc,s⟩ := restrict_subgroup good sub
    have l := (three_lower (by omega) s).1
    have c : S.card ≤ Nat.card K := by
      let _ := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact card_le_univ _
    exact ⟨K,l.trans c,small,(min_le (by omega) s).trans (by omega)⟩
  rintro ⟨K,big,_,up⟩
  obtain ⟨A,eq,sz,ok⟩ := attained K big
  obtain ⟨S,sc,h⟩ := transfer K.subtype K.subtype_injective ok
  exact (min_le (by omega) h).trans (by omega)

theorem no_witness {G : Type*} [AddCommGroup G] [Finite G] (small : Nat.card G < 3)
    {A : Finset G} (sz : 2 ≤ A.card) : ¬NoUniqueSums A := by
  intro h
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at small
  exact small.not_ge ((three_lower sz h).1.trans (card_le_univ A))

end
end Green27.Groups
