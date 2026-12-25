module
public import Sign.Frame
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

variable {X D : Finset G} {b n q : ℕ}

def centers (D A : Finset G) (a : ℕ) :=
  (A-D).filter fun w => 2*a ≤ (row D A w).card

lemma isCenter (pos : 0 < a) (w : G) :
    w ∈ centers D A a ↔ 2*a ≤ (row D A w).card := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (row D A w).card by omega)
  obtain ⟨dc,m⟩ := mem_filter.mp hc
  exact mem_sub.mpr ⟨_,m,_,dc,add_sub_cancel_right _ _⟩

lemma restricted (s : D ⊆ X) (reg : ∀ c ∈ D, Regular X ∅ c)
    (i j : G) (n : i ≠ j) :
    (({i}+D) ∩ ({j}+D)).card ≤ 1 := by
  apply atMost
  intro x hx y hy
  have read (x k : G) (h : x ∈ ({k} : Finset G)+D) : x-k ∈ D := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp h
    obtain rfl := mem_singleton.mp hu
    rwa [add_sub_cancel_left]
  have a := read _ _ (mem_inter.mp hx).1
  have b := read _ _ (mem_inter.mp hx).2
  have c := read _ _ (mem_inter.mp hy).1
  have d := read _ _ (mem_inter.mp hy).2
  rcases pair (reg _ a) (s a) (s d) (s c) (s b) (by abel) with h|h
  · exact sub_left_inj.mp h.1
  exact (n (sub_right_inj.mp h.1)).elim

lemma newCenters (s : D ⊆ X) (reg : ∀ c ∈ D, Regular X ∅ c)
    (sp : Sparse X q 8) (tiny : 10*q ≤ a) (bq : b ≤ q) (pos : 0 < b)
    (err : (A \ (X+X)).card ≤ b*b) :
    (centers D A a \ X).card ≤ b := by
  by_contra! gt
  obtain ⟨I,sub,sz⟩ := exists_subset_card_eq (show b ≤ (centers D A a \ X).card from gt.le)
  let F (w : G) := (({w}+D) ∩ (A \ (X+X)))
  have lo (i) (hi : i ∈ I) : a ≤ (F i).card := by
    obtain ⟨m,out⟩ := mem_sdiff.mp (sub hi)
    have low := (mem_filter.mp m).2
    obtain ⟨B,hb,rg⟩ := sp {i} (by simp)
    have k : (row D A i \ B).card ≤ (F i).card := by
      apply card_le_card_of_injOn (fun x => i+x)
      · intro x hx
        obtain ⟨l,r⟩ := mem_sdiff.mp hx
        obtain ⟨d,h⟩ := mem_filter.mp l
        refine mem_inter.mpr ⟨add_mem_add (mem_singleton_self _) d,mem_sdiff.mpr ⟨h,?_⟩⟩
        intro e
        obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp e
        change u+v=i+x at eq
        have f := rg _ (s d) r [u,v] [x] (.inl (by simp)) (by simp [hu,hv])
          (by simp [s d]) (cap2 _ _) (by intro y; simp [occ]; split <;> decide)
          (stamp (by rw [mem_singleton]; simp; linear_combination eq))
        have xu : x ≠ u := by
          intro h; rw [h,add_comm i] at eq; exact out ((add_left_cancel eq) ▸ hv)
        have xv : x ≠ v := by
          intro h; rw [h] at eq; exact out ((add_right_cancel eq) ▸ hu)
        simp [occ,xu,xv] at f
      exact fun x _ y _ e => add_left_cancel e
    have := remove (row D A i) B
    omega
  have thin (i) (_ : i ∈ I) (j) (_ : j ∈ I) (n : i ≠ j) : (F i ∩ F j).card ≤ 1 := by
    apply le_trans _ (restricted s reg i j n)
    exact card_le_card (fun z h => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp (mem_inter.mp h).2).1⟩)
  have h := union_count (Y := A \ (X+X)) (fun _ _ => inter_subset_right) thin lo
  rw [sz] at h
  nlinarith only [h,err,Nat.mul_le_mul_left (b+1) (show 10*b ≤ a by omega),
    Nat.mul_le_mul_left b pos, pos]

lemma oldCenters (s : D ⊆ X) (reg : ∀ c ∈ D, Regular X ∅ c)
    (ap : 0 < a) (big : 2*a+2*b ≤ D.card) (pos : 0 < b) (err : ((X+X) \ A).card ≤ b*b) :
    (D \ centers D A a).card ≤ b := by
  let I := D \ centers D A a
  let F (w : G) := ({w}+D) ∩ ((X+X) \ A)
  have lo (w) (hw : w ∈ I) : 2*b ≤ (F w).card := by
    obtain ⟨m,no⟩ := mem_sdiff.mp hw
    have lt := mt (isCenter ap w).2 no
    have q : (D \ row D A w).card ≤ (F w).card := by
      apply card_le_card_of_injOn (fun x => w+x)
      · intro x hx
        obtain ⟨xd,r⟩ := mem_sdiff.mp hx
        exact mem_inter.mpr ⟨add_mem_add (mem_singleton_self _) xd,
          mem_sdiff.mpr ⟨add_mem_add (s m) (s xd),fun l => r (mem_filter.mpr ⟨xd,l⟩)⟩⟩
      exact fun _ _ _ _ e => add_left_cancel e
    have := remove D (row D A w)
    omega
  have hit (z) (_ : z ∈ (X+X) \ A) : (I.filter fun w => z ∈ F w).card ≤ 2 := by
    let R := I.filter fun w => z ∈ F w
    have get (w) (hw : w ∈ R) : w ∈ D ∧ z-w ∈ D := by
      obtain ⟨m,k⟩ := mem_filter.mp hw
      obtain ⟨i,hi,j,hj,e⟩ := mem_add.mp (mem_inter.mp k).1
      rw [← e,mem_singleton.mp hi,add_sub_cancel_left]
      exact ⟨sdiff_subset m,hj⟩
    change R.card ≤ 2
    rcases R.eq_empty_or_nonempty with h|⟨w,hw⟩
    · simp [h]
    apply le_trans _ (card_le_two (a := w) (b := z-w))
    apply card_le_card
    intro x hx
    obtain ⟨c,d⟩ := get w hw
    obtain ⟨e,f⟩ := get x hx
    rcases pair (reg _ e) (s e) (s f) (s c) (s d) (by abel) with h|h
    · exact mem_insert.mpr (.inl h.1)
    exact mem_insert.mpr (.inr (mem_singleton.mpr h.1))
  have h := pack lo (fun _ _ => inter_subset_right) hit
  change I.card ≤ _
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [h,err]

end
end Green27.Sign
