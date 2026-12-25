module
public import Sign.Regular
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {I : Finset α} {Y : Finset β}
  {f : α → Finset β} {a b : ℕ}

omit [DecidableEq α] in
lemma cover_card (sub : ∀ i ∈ I, f i ⊆ Y)
    (few : ∀ y ∈ Y, (I.filter fun i => y ∈ f i).card ≤ b) :
    ∑ i ∈ I, (f i).card ≤ Y.card*b := by
  calc
    _ = ∑ i ∈ I, ∑ y ∈ Y, if y ∈ f i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← card_filter, show Y.filter (· ∈ f i) = f i from by
        ext y; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub i hi h)]
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [smul_eq_mul] using sum_le_card_nsmul Y
        (fun y => ∑ i ∈ I, if y ∈ f i then 1 else 0) b
        (fun y hy => by simpa only [card_filter] using few y hy)

omit [DecidableEq α] in
lemma pack (lo : ∀ i ∈ I, a ≤ (f i).card) (sub : ∀ i ∈ I, f i ⊆ Y)
    (few : ∀ y ∈ Y, (I.filter fun i => y ∈ f i).card ≤ b) :
    I.card*a ≤ Y.card*b := by
  have h := sum_le_sum lo
  simp only [sum_const, smul_eq_mul] at h
  exact h.trans (cover_card sub few)

omit [DecidableEq α] in
lemma fibers (g : α → β) (sub : ∀ i ∈ I, g i ∈ Y)
    (few : ∀ y ∈ Y, (I.filter fun i => g i = y).card ≤ b) :
    I.card ≤ Y.card*b := by
  have s : I.filter (fun i => g i ∈ Y) = I := filter_true_of_mem sub
  rw [← s, ← sum_card_fiberwise_eq_card_filter]
  simpa using sum_le_card_nsmul Y (fun y => (I.filter fun i => g i = y).card) b few

omit [DecidableEq α] in
lemma atMost (h : ∀ i ∈ I, ∀ j ∈ I, i=j) : I.card ≤ 1 :=
  card_le_one.mpr h


lemma remove (I J : Finset α) : I.card ≤ (I \ J).card + J.card := card_le_card_sdiff_add_card


lemma union_count (sub : ∀ i ∈ I, f i ⊆ Y)
    (thin : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i ∩ f j).card ≤ 1)
    (lo : ∀ i ∈ I, a ≤ (f i).card) :
    I.card*a ≤ Y.card + I.card*I.card := by
  let U (i : α) := (I.erase i).biUnion fun j => f i ∩ f j
  let R (i : α) := f i \ U i
  have u (i) (hi : i ∈ I) : (U i).card ≤ I.card := by
    apply le_trans (card_biUnion_le_card_mul _ _ 1 ?_)
    · rw [mul_one]; exact card_le_card (erase_subset _ _)
    intro j hj
    exact thin _ hi _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
  have r : ∑ i ∈ I, (R i).card ≤ Y.card * 1 := by
    apply cover_card (fun i hi => sdiff_subset.trans (sub _ hi))
    intro y _
    apply atMost
    intro i hi j hj
    obtain ⟨im,hy⟩ := mem_filter.mp hi
    obtain ⟨jm,hy'⟩ := mem_filter.mp hj
    by_contra ne
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨Ne.symm ne,jm⟩,
      mem_inter.mpr ⟨sdiff_subset hy,sdiff_subset hy'⟩⟩)
  have h := sum_le_sum (s := I) (fun i hi =>
    (lo i hi).trans ((remove (f i) (U i)).trans (Nat.add_le_add_left (u i hi) (R i).card)))
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  unfold R at r
  unfold R at h
  omega

lemma many (lo : ∀ i ∈ I, a ≤ (f i).card) :
    I.card*a ≤ (I.biUnion fun i => ({i} : Finset α) ×ˢ f i).card := by
  rw [card_biUnion]
  · simpa using sum_le_sum lo
  intro x _ y _ n
  simp only [Function.onFun]
  apply disjoint_left.mpr
  intro z hz hy
  exact n ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
    (mem_singleton.mp (mem_product.mp hy).1))

end

variable {G : Type*} [CommRing G] [DecidableEq G] {W P C : Finset G} {a : ℕ}
  {c d x y u v z t : G}

lemma recover4 (h : Regular W ∅ c) (hc : c ∈ W) (hd : d ∈ W) (hx : x ∈ W)
    (hy : y ∈ W) (hu : u ∈ W) (hv : v ∈ W) (hz : z ∈ W) (ht : t ∈ W)
    (cd : c ≠ d) (xy : x ≠ y) (uv : u ≠ v) (zt : z ≠ t)
    (cx : c ≠ x) (cy : c ≠ y) (eq : c+d-(x+y) = u+v-(z+t)) : c=u ∨ c=v := by
  have k := h [c,d,z,t] [u,v,x,y] (.inl (by simp)) (by simp [hc,hd,hz,ht]) (by simp [hu,hv,hx,hy])
    (cap4 cd zt) (cap4 uv xy) (plain (by simp; linear_combination eq))
  by_contra! bad
  simp [occ,bad.1,bad.2,cx,cy] at k

lemma twoSums (h : Regular W ∅ c) (k : Regular W ∅ d)
    (hc : c ∈ W) (hd : d ∈ W) (hx : x ∈ W) (hy : y ∈ W) (hu : u ∈ W)
    (hv : v ∈ W) (hz : z ∈ W) (ht : t ∈ W)
    (cd : c ≠ d) (xy : x ≠ y) (uv : u ≠ v) (zt : z ≠ t)
    (cx : c ≠ x) (cy : c ≠ y) (dx : d ≠ x) (dy : d ≠ y)
    (eq : c+d-(x+y) = u+v-(z+t)) :
    (c=u ∧ d=v ∨ c=v ∧ d=u) ∧ (x+y=z+t) := by
  have f := recover4 h hc hd hx hy hu hv hz ht cd xy uv zt cx cy eq
  have g := recover4 k hd hc hx hy hu hv hz ht cd.symm xy uv zt dx dy
    (by rw [add_comm d c,eq])
  have e : c=u ∧ d=v ∨ c=v ∧ d=u := by
    rcases f with rfl|rfl <;> rcases g with rfl|rfl <;> first | contradiction | simp
  refine ⟨e,?_⟩
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linear_combination -eq

end
end Green27.Sign
