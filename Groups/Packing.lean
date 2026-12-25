/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Groups.DoubleCover

/-! Compress the projected support. A name with only one original point in its
neighborhood has to admit an exchange against every other such name. -/
@[expose] public section
namespace Green27.Groups.Packing
open Finset Half Tableaux Relative Radius Referee
open scoped Pointwise Classical
noncomputable section
set_option maxHeartbeats 900000
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
  {S V P D : Finset H} {n d b r e : ℕ}

def scale (d : ℕ) := 100 * (6^d * 7^d)
def budget (d : ℕ) := scale d ^ d
def Stable (V P : Finset H) (d r e b : ℕ) :=
  ∀ D : Finset H, D.card ≤ (6^d+1)*P.card + 2048*r →
    (V.filter (paired V ((8*(6^d*7^d)*e) • signed D))).card ≤ 2*b+2

lemma scale_pos (d : ℕ) : 1 ≤ scale d := by unfold scale; exact Nat.succ_le_of_lt (by positivity)

lemma compress (zero : (0:H) ∈ S) (sn : S.card ≤ n)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ V P : Finset H, ∃ e : ℕ, V ⊆ S ∧ 0 ∈ V ∧ 1 ≤ e ∧ e ≤ budget d ∧
      P.card ≤ budget d * (2048*r) ∧ Covers S V P e ∧ Stable V P d r e (n/d) := by
  let b := n/d
  let B := 2048*r
  let state (j : ℕ) := ∃ V P : Finset H, ∃ e : ℕ, V ⊆ S ∧ 0 ∈ V ∧ 1 ≤ e ∧
    e ≤ scale d ^ j ∧ P.card ≤ scale d ^ j * B ∧ Covers S V P e ∧ V.card + j*(b+1) ≤ n
  have init : state 0 := by
    refine ⟨S,∅,1,Subset.rfl,zero,le_rfl,by simp,by simp,?_,by simpa⟩
    exact fun x hx => ⟨x,hx,by rw [sub_self]; exact Cost.zero _ _⟩
  let I := (range (d+1)).filter state
  have mem : 0 ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),init⟩
  let j := I.max' ⟨_,mem⟩
  obtain ⟨jl,V,P,e,sub,vz,ep,el,pc,cv,limit⟩ := mem_filter.mp (I.max'_mem ⟨_,mem⟩)
  change _ + j*(b+1) ≤ n at limit
  change P.card ≤ scale d ^ j * B at pc
  have jd : j < d := by
    apply lt_of_not_ge
    intro le
    have l := (Nat.mul_le_mul_right (b+1) le).trans ((Nat.le_add_left _ _).trans limit)
    have w := (Nat.div_lt_iff_lt_mul hd).mp (show n/d < b+1 from Nat.lt_succ_self _)
    rw [mul_comm] at w
    exact w.not_ge l
  have hb : scale d ^ j ≤ budget d := Nat.pow_le_pow_right (scale_pos _) jd.le
  refine ⟨V,P,e,sub,vz,ep,el.trans hb,pc.trans (Nat.mul_le_mul_right _ hb),cv,?_⟩
  intro D len
  let m := 8*(6^d*7^d)*e
  let F := m • signed D
  by_contra! low
  obtain ⟨U,uv,uc,cov⟩ := packing V (F := F) (Cost.zero _ _)
    (by unfold F; rw [← neg_nsmul,Color.symm])
  have cut : (insert 0 U).card+b+1 ≤ V.card := by
    change 2*b+2 < (V.filter (paired V F)).card at low
    have := card_insert_le (0:H) U
    omega
  have e' : e+2*m ≤ scale d^(j+1) := by
    have t := Nat.le_mul_of_pos_left e (show 0 < (6:ℕ)^d*7^d by positivity)
    rw [pow_succ']
    apply le_trans _ (Nat.mul_le_mul_left _ el)
    unfold scale m
    nlinarith only [t,Nat.zero_le e]
  have p' : (P ∪ D).card ≤ scale d^(j+1)*B := by
    have h : 6^d + 3 ≤ scale d := by
      have a := Nat.le_mul_of_pos_right ((6:ℕ)^d) (by positivity : 0 < (7:ℕ)^d)
      have c : 0 < (6:ℕ)^d := by positivity
      unfold scale; omega
    have base : B ≤ scale d ^ j * B := Nat.le_mul_of_pos_left _ (pow_pos (scale_pos _) _)
    rw [pow_succ',mul_assoc]
    apply (card_union_le _ _).trans
    change D.card ≤ (6^d+1)*P.card+B at len
    calc
      _ ≤ P.card + ((6^d+1)*P.card+B) := Nat.add_le_add_left len _
      _ ≤ (6^d+3)*(scale d ^ j * B) := by
        have := Nat.mul_le_mul_left (6^d+1) pc
        rw [show (6:ℕ)^d+3 = (6^d+1)+2 by omega,Nat.add_mul (6^d+1) 2]
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have next : state (j+1) := by
    refine ⟨insert 0 U,P ∪ D,e+2*m,insert_subset zero (uv.trans sub),
      mem_insert_self _ _,by omega,e',p',?_,by rw [Nat.succ_mul]; omega⟩
    intro x hx
    obtain ⟨v,hv,c⟩ := cv x hx
    obtain ⟨u,hu,y,hy,eq⟩ := mem_add.mp (cov hv)
    have cost : Cost D (2*m) (v-u) := by
      rw [← eq,add_sub_cancel_left,Cost,mul_smul]
      exact hy
    refine ⟨u,mem_insert_of_mem hu,?_⟩
    rw [← sub_add_sub_cancel x v u]
    exact (c.up subset_union_left le_rfl).plus (cost.up subset_union_right le_rfl)
  exact (Nat.lt_succ_self j).not_ge (Finset.le_max' I _ (mem_filter.mpr
    ⟨mem_range.mpr (by omega),next⟩))

lemma Stable.paid (st : Stable V P d r e b) (ep : 1 ≤ e)
    (D : Finset H) (len : D.card ≤ 2048*r) :
    (V.filter (paired V (links (e • signed P) D))).card ≤ 2*b+2 := by
  have hn := st (P ∪ D) ((card_union_le _ _).trans (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (by positivity)) len))
  apply le_trans _ hn
  apply card_le_card
  intro x hx
  obtain ⟨xv,y,hy,ne,h⟩ := mem_filter.mp hx
  obtain ⟨a,ha,c,hc,eq⟩ := mem_add.mp h
  have l : Cost P (4*e) a := by rw [Cost,mul_smul]; exact ha
  have m : Cost D 2 c := hc
  refine mem_filter.mpr ⟨xv,y,hy,ne,?_⟩
  rw [← eq]
  apply ((l.up subset_union_left le_rfl).plus (m.up subset_union_right le_rfl)).up Subset.rfl ?_
  have u := Nat.le_mul_of_pos_left e (show 0 < (6:ℕ)^d*7^d by positivity)
  rw [mul_assoc]
  omega

def cluster (A : Finset G) (f : G →+ H) (F : Finset H) (i : H) :=
  A.filter fun a => f a-i ∈ F

lemma single_exit {A : Finset G} {f : G →+ H} {F : Finset H} {i j : H}
    (ok : NoUniqueSums A) (z : 0 ∈ F) (hi : i ∈ A.image f) (hj : j ∈ A.image f)
    (li : (cluster A f F i).card < 2) (lj : (cluster A f F j).card < 2) :
    HasExit (A.image f) (slice (A.image f) F i) (slice (A.image f) F j) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨u,hu,v,hv,eq,n⟩ := ok _ hx _ hy
  have only {a c : G} (ha : a ∈ A) (hc : c ∈ A) (l : (cluster A f F (f a)).card < 2)
      (h : f c ∈ slice (A.image f) F (f a)) : a=c := by
    by_contra ne
    exact l.not_ge (one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,by simpa⟩,c,
      mem_filter.mpr ⟨hc,(mem_filter.mp h).2⟩,ne⟩)
  refine ⟨f x,mem_filter.mpr ⟨mem_image_of_mem f hx,by simpa⟩, f y,
    mem_filter.mpr ⟨mem_image_of_mem f hy,by simpa⟩,_,mem_image_of_mem f hu,
    _,mem_image_of_mem f hv,by rw [←map_add,←map_add,eq],?_⟩
  rintro (⟨a,c⟩|⟨a,c⟩)
  · exact n (.inl ⟨only hx hu li a,only hy hv lj c⟩)
  exact n (.inr ⟨only hx hv li a,only hy hu lj c⟩)

lemma half {A : Finset G} {f : G →+ H} (ok : NoUniqueSums A)
    (sub : V ⊆ A.image f) (cv : Covers (A.image f) V P e)
    (st : Stable V P d r e b) (ep : 1 ≤ e) (hr : 0 < r) (size : V.card ≤ r^2) :
    2*V.card ≤ A.card+10*(b+1) := by
  let F := e • signed P
  have z : 0 ∈ F := Cost.zero _ _
  have neg : -F=F := by unfold F; rw [←neg_nsmul,Color.symm]
  have cov : A.image f ⊆ V + F := by
    intro x hx
    obtain ⟨y,hy,c⟩ := cv x hx
    exact mem_add.mpr ⟨y,hy,x-y,c,by abel⟩
  let I := V.filter fun x => ¬paired V (4 • F) x
  let T := cluster A f F
  let B := I.filter fun x => (T x).card < 2
  have ib : I ⊆ V := filter_subset _ _
  have bs : B ⊆ I := filter_subset _ _
  have bv := bs.trans ib
  let paid := fun (Q : Finset H) => paired V (links F Q)
  have mono : ∀ ⦃D E : Finset H⦄, D ⊆ E → ∀ x, paid D x → paid E x := by
    rintro D E de x ⟨y,hy,ne,u⟩
    exact ⟨y,hy,ne,add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left (signed_mono de)) u⟩
  obtain ⟨D,_,len,X,xs,sz,hit⟩ := score_pins V B r hr size bv paid mono
    (fun i hi => ⟨B,Subset.rfl, by omega,fun j hj =>
      pin neg cov (mem_filter.mp (bs hi)).2 (mem_filter.mp (bs hj)).2
        (single_exit ok z (sub (bv hi)) (sub (bv hj)) (mem_filter.mp hi).2 (mem_filter.mp hj).2)⟩)
  have many : (V \ I) ∪ X ⊆ V.filter (paid D) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨xv,m⟩ := mem_sdiff.mp h
      have paired' : paired V (4 • F) x := Classical.byContradiction fun n =>
        m (mem_filter.mpr ⟨xv,n⟩)
      obtain ⟨y,hy,ne,g⟩ := paired'
      exact mem_filter.mpr ⟨xv,y,hy,ne,links_basic g D⟩
    exact mem_filter.mpr ⟨bv (xs h),hit _ h⟩
  have bound := (card_le_card many).trans (st.paid ep D len)
  have dis : Disjoint (V \ I) X :=
    disjoint_left.mpr fun _ h u => (mem_sdiff.mp h).2 (bs (xs u))
  rw [card_union_of_disjoint dis,card_sdiff_of_subset ib] at bound
  have distinct : ((I \ B : Finset H) : Set H).PairwiseDisjoint T := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro a ai aj
    have u : Cost P e (f a-i) := (mem_filter.mp ai).2
    have v : Cost P e (f a-j) := (mem_filter.mp aj).2
    apply (mem_filter.mp (mem_sdiff.mp hi).1).2
    refine ⟨j,ib (mem_sdiff.mp hj).1,ne.symm,?_⟩
    rw [show i-j=(f a-j)-(f a-i) by abel]
    unfold F
    rw [←mul_nsmul]
    exact (v.minus u).up Subset.rfl (by omega)
  have count : 2*(I \ B).card ≤ A.card := by
    rw [mul_comm,← Nat.nsmul_eq_mul,← sum_const]
    apply le_trans _ (show (∑ i ∈ I \ B, (T i).card) ≤ A.card by
      rw [←card_biUnion distinct]; exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _))
    apply sum_le_sum
    intro i hi
    obtain ⟨ii,no⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun s => no (mem_filter.mpr ⟨ii,s⟩)
  rw [card_sdiff_of_subset bs] at count
  have := card_le_card ib
  have := card_le_card bs
  omega

end
end Green27.Groups.Packing
