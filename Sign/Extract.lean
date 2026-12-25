module
public import Sign.Centers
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

variable {X Y D : Finset G} {b n q r : ℕ}

lemma Sparse.shrink (sp : Sparse X q b) (sub : W ⊆ X) (k : q ≤ a) (l : r ≤ b) :
    Sparse W a r := by
  intro P sz
  obtain ⟨B,u,h⟩ := sp P (sz.trans l)
  exact ⟨B,u.trans k,fun c hc nc => (h c (sub hc) nc).mono sub Subset.rfl⟩

lemma extract_frame (ok : NoUniqueSums A) (xl : n ≤ X.card+b) (xu : X.card ≤ n+b)
    (err : distance A (X+X) ≤ b*b)
    (bs : 8 ≤ b) (bq : b ≤ q) (qa : 10*q ≤ a) (an : 2000000*a ≤ n)
    (cost : 100*q*n ≤ a*a)
    (sp : ∀ Y : Finset G, X ⊆ Y → Y.card ≤ X.card+b →
      Sparse Y q 8 ∧ Sparse Y (n/64) (a+1)) :
    ∃ W C E, Frame A W C E a ∧ W.card ≤ n+2*b := by
  have spx := (sp X Subset.rfl (by omega)).1
  obtain ⟨B,sz,rg⟩ := spx ∅ (by simp)
  let D := X \ B
  have sub : D ⊆ X := sdiff_subset
  have reg (c) (hc : c ∈ D) : Regular X ∅ c := rg c (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2
  have dx : X.card ≤ D.card + q :=
    (remove X B).trans (Nat.add_le_add_left sz _)
  let W := centers D A a
  unfold distance at err
  have ext : (W \ X).card ≤ b := newCenters sub reg spx qa bq (by omega) (by omega)
  have poor : (D \ W).card ≤ b :=
    oldCenters sub reg (by omega) (by omega) (by omega) (by omega)
  have wu : W.card ≤ n+2*b := by have := remove W X; omega
  let Y := X ∪ W
  have ys : Y.card ≤ X.card+b := by
    have sub : Y ⊆ X ∪ (W \ X) := by
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact mem_union_left _ h
      by_cases m : i ∈ X
      · exact mem_union_left _ m
      exact mem_union_right _ (mem_sdiff.mpr ⟨h,m⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ext _))
  obtain ⟨small,wide⟩ := sp Y subset_union_left ys
  have wy : W ⊆ Y := subset_union_right
  obtain ⟨Z,zc,g⟩ := small ∅ (by simp)
  let C := (D ∩ W) \ Z
  have cd : C ⊆ D := sdiff_subset.trans inter_subset_left
  have cw : C ⊆ W := sdiff_subset.trans inter_subset_right
  have cx := cd.trans sub
  have dc : (D \ C).card ≤ b+q := by
    have s : D \ C ⊆ (D \ W) ∪ Z := by
      intro i hi
      obtain ⟨m,l⟩ := mem_sdiff.mp hi
      by_cases j : i ∈ Z
      · exact mem_union_right _ j
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,fun w =>
        l (mem_sdiff.mpr ⟨mem_inter.mpr ⟨m,w⟩,j⟩)⟩)
    exact (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add poor zc))
  have lo := remove D C
  have cl : n ≤ C.card+4*q := by omega
  have xc : (X \ C).card ≤ 4*q := by
    have := card_sdiff_add_card_eq_card cx; omega
  have wc : (W \ C).card ≤ 6*q := by
    have := card_sdiff_add_card_eq_card cw; omega
  have le := card_le_card cw
  have cap : W.card ≤ a*a := by
    nlinarith only [cost,(show n+2*b ≤ 2*n by omega),
      wu,Nat.mul_le_mul_right n (show 2 ≤ 100*q by omega)]
  have regC (c) (hc : c ∈ C) : Regular W ∅ c :=
    (g c (wy (cw hc)) (mem_sdiff.mp hc).2).mono wy Subset.rfl
  refine ⟨W,C,A \ (W+W),⟨ok,cw,regC,small.shrink wy (by omega) le_rfl,
    wide.shrink wy (by omega) le_rfl,by omega,by omega,cap,?_,rfl,?_,?_,?_,?_⟩,wu⟩
  · have h := Nat.mul_le_mul wc (show W.card ≤ 2*n by omega)
    nlinarith only [h,cost,Nat.zero_le (q*n)]
  · have s : A \ (W+W) ⊆ (A \ (X+X)) ∪ ((X \ C)+X) := by
      intro i hi
      obtain ⟨m,l⟩ := mem_sdiff.mp hi
      by_cases h : i ∈ X+X
      · obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp h
        apply mem_union_right
        by_cases e : u ∈ C
        · have v0 : v ∉ C := fun k => l (add_mem_add (cw e) (cw k))
          rw [add_comm u v]; exact add_mem_add (mem_sdiff.mpr ⟨hv,v0⟩) hu
        exact add_mem_add (mem_sdiff.mpr ⟨hu,e⟩) hv
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,h⟩)
    apply (card_le_card s).trans
    apply (card_union_le _ _).trans
    apply le_trans (Nat.add_le_add (show (A \ (X+X)).card ≤ b*b by omega)
      (card_add_le.trans (Nat.mul_le_mul xc (show X.card ≤ 2*n by omega))))
    nlinarith only [cost,Nat.mul_le_mul bq (show b ≤ n by omega),Nat.zero_le (q*n)]
  · have s : (C+C) \ A ⊆ (X+X) \ A := by
      intro i hi
      obtain ⟨m,l⟩ := mem_sdiff.mp hi
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp m
      exact mem_sdiff.mpr ⟨add_mem_add (cx hu) (cx hv),l⟩
    exact (card_le_card s).trans ((show ((X+X) \ A).card ≤ b*b by omega).trans
      (Nat.mul_le_mul (by omega) (by omega)))
  · intro w hw
    have t : row D A w ⊆ row C A w ∪ (D \ C) := by
      intro i hi
      obtain ⟨m,h⟩ := mem_filter.mp hi
      by_cases j : i ∈ C
      · exact mem_union_left _ (mem_filter.mpr ⟨j,h⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨m,j⟩)
    have l : 2*a ≤ (row D A w).card := (mem_filter.mp hw).2
    have := (card_le_card t).trans (card_union_le _ _)
    omega
  intro w hw
  have k := mt (isCenter (D := D) (A := A) (show 0<a by omega) w).2 hw
  have l : (row C A w).card ≤ (row D A w).card := card_le_card (filter_subset_filter _ cd)
  omega

end
end Green27.Sign
