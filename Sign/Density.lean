module
public import Sign.Remainder
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p a : ℕ} [Fact p.Prime] {A W C E J : Finset (ZMod p)}
  {i c r v : ZMod p} {d : ZMod p → ZMod p}

/-- A replacement at the tripled letter transfers the record to the
fourth letter. The input cannot occur in the new four letters. -/
lemma transfer_record (hp : 3 < p) (nr : ¬Good W r)
    (hc : c ∈ W) (reg : Regular W {triple r} c)
    (hi : Good W i) (hv : v ∈ W) (nv : v ≠ r) (nc : v ≠ c)
    (eq : triple r+c=triple i+v) : v ≠ i ∧ Record W (triple r) c v := by
  obtain ⟨x,hx,y,hy,z,hz,e,ne⟩ := hi
  have k : triple r+c=x+y+(z+v) := by unfold triple at eq ⊢; linear_combination eq+e
  have no : ¬ (c=x ∨ c=y ∨ c=z ∨ c=v) := by
    rintro (b|b|b|b)
    · exact nr ⟨_,hy,_,hz,_,hv,by unfold triple at k; linear_combination k-b,
        fun h => nv h.2.2⟩
    · exact nr ⟨_,hx,_,hz,_,hv,by unfold triple at k; linear_combination k-b,
        fun h => nv h.2.2⟩
    · exact nr ⟨_,hx,_,hy,_,hv,by unfold triple at k; linear_combination k-b,
        fun h => nv h.2.2⟩
    exact nc b.symm
  have yes : high4 x y z v := by
    by_contra bad
    have m := reg [x,y,z,v] [c] (.inl (by simp)) (by simp [hx,hy,hz,hv]) (by simp [hc])
      (capFour bad) (by intro j; simp [occ]; split <;> decide)
      (stamp (by simp; linear_combination -k))
    push Not at no
    simp [occ,no.1,no.2.1,no.2.2.1,no.2.2.2] at m
  have f : ¬(x=y ∧ x=z) := by
    rintro ⟨b,u⟩
    have ix : i=x := triple_inj hp (by unfold triple; rw [← b,← u] at e; exact e)
    exact ne ⟨ix.symm,b.symm.trans ix.symm,u.symm.trans ix.symm⟩
  refine ⟨?_,?_⟩
  · intro q
    rcases yes with a|⟨b,u⟩|⟨b,u⟩|⟨b,u⟩
    · exact f a
    · exact ne ⟨u.trans q,b.symm.trans (u.trans q),by linear_combination -e+b-2*u-2*q⟩
    · exact ne ⟨u.trans q,by linear_combination -e+b-2*u-2*q,b.symm.trans (u.trans q)⟩
    exact ne ⟨by linear_combination -e+b-2*u-2*q,u.trans q,b.symm.trans (u.trans q)⟩
  rcases yes with a|⟨b,u⟩|⟨b,u⟩|⟨b,u⟩
  · exact (f a).elim
  · exact ⟨_,hz,fun g => no (.inr (.inr (.inl g.symm))),by
      unfold triple at k ⊢; linear_combination k-b+2*u⟩
  · exact ⟨_,hy,fun g => no (.inr (.inl g.symm)),by
      unfold triple at k ⊢; linear_combination k-b+2*u⟩
  exact ⟨_,hx,fun g => no (.inl g.symm),by
    unfold triple at k ⊢; linear_combination k-b+2*u⟩

namespace Frame
variable (H : Frame A W C E a)
include H

lemma record_input {b : ZMod p} (hc : c ∈ C) (hb : b ∈ C)
    (u : Record W (triple r) c i) (w : Record W (triple r) b i) : c=b := by
  obtain ⟨y,hy,n,e⟩ := u
  obtain ⟨z,hz,_,f⟩ := w
  exact (H.sid hc hz (H.sub hb) hy (by linear_combination e-f)).elim
    And.left (fun q => (n q.1.symm).elim)

/-- Most records at the only unbalanced letter must end at that letter.
Otherwise their transfers inject into the complement of the chart. -/
lemma dense (hp : 3 < p) (nr : ¬Good W r)
    (good : ∀ x ∈ W, x ≠ r → Good W x) (ch : Chart W C a (triple r) J d) :
    W.card ≤ 2*(W.filter fun i => i ≠ r ∧ triple i-(r+r) ∈ C).card := by
  obtain ⟨X,sz,reg⟩ := H.sp {triple r} (by simp)
  obtain ⟨js,jl,di,rc⟩ := ch
  let F (i : ZMod p) := triple r + d i - triple i
  let U := J.filter fun i => d i ∉ X
  let B := U.filter fun i => F i ≠ r
  have uj : U ⊆ J := filter_subset _ _
  have bj : B ⊆ J := (filter_subset _ _).trans uj
  have ir (i) (hi : i ∈ J) : i ≠ r := by
    obtain ⟨v,_,ne,eq⟩ := (rc _ hi).2
    rintro rfl
    exact ne (add_left_cancel eq.symm)
  have base (i) (hi : i ∈ J) : F i ∈ W ∧ F i ≠ d i ∧ triple r+d i=triple i+F i := by
    obtain ⟨v,hv,n,e⟩ := (rc _ hi).2
    rwa [show F i = v by unfold F; linear_combination e, and_iff_right hv,and_iff_right n]
  have transfer (i) (hi : i ∈ B) : F i ≠ i ∧ Record W (triple r) (d i) (F i) := by
    obtain ⟨u,n⟩ := mem_filter.mp hi
    obtain ⟨j,nx⟩ := mem_filter.mp u
    have m := H.sub (rc i j).1
    obtain ⟨fv,ne,eq⟩ := base _ j
    exact transfer_record hp nr m (reg _ m nx) (good _ (js j) (ir i j)) fv n ne eq
  have thin : B.card ≤ (W \ J).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      refine mem_sdiff.mpr ⟨(base _ (bj hi)).1,?_⟩
      intro m
      have same := H.record_input (rc _ (bj hi)).1 (rc _ m).1 (transfer i hi).2 (rc _ m).2
      exact (transfer _ hi).1 (di m (bj hi) same.symm)
    intro i hi j hj eq
    have k := (transfer _ hi).2
    rw [eq] at k
    exact di (bj hi) (bj hj) (H.record_input (rc _ (bj hi)).1 (rc _ (bj hj)).1 k (transfer _ hj).2)
  have keep : U \ B ⊆ W.filter fun i => i ≠ r ∧ triple i-(r+r) ∈ C := by
    intro i hi
    obtain ⟨u,n⟩ := mem_sdiff.mp hi
    have j := uj u
    have y : F i = r := Classical.byContradiction fun e => n (mem_filter.mpr ⟨u,e⟩)
    have e := (base _ j).2.2
    rw [y] at e
    have z : triple i-(r+r)= d i := by unfold triple at *; linear_combination -e
    exact mem_filter.mpr ⟨js j,ir _ j,by rw [z]; exact (rc _ j).1⟩
  have drop : (J \ U).card ≤ X.card := by
    apply card_le_card_of_injOn d
    · intro i hi
      obtain ⟨j,n⟩ := mem_sdiff.mp hi
      exact Classical.byContradiction fun e => n (mem_filter.mpr ⟨j,e⟩)
    exact di.mono (fun _ h => sdiff_subset h)
  have := card_le_card keep
  have := remove U B
  have := remove J U
  have := card_sdiff_add_card_eq_card js
  have := card_le_card H.sub
  have := H.big
  omega

lemma dichotomy (hp : 3 < p) :
    Second.IsTernaryBalanced W ∨ W.card*p ≤ 2*3^(W.card+3) := by
  by_cases bal : Second.IsTernaryBalanced W
  · exact .inl bal
  right
  obtain ⟨r,h⟩ := H.anchor hp
  obtain ⟨Q,sub,b,sz⟩ := H.extension hp h
  have ws := (subset_insert r W).trans sub
  let D := W.filter fun i => i ≠ r ∧ triple i-(r+r) ∈ C
  have enough : W.card ≤ 2*D.card := by
    obtain ⟨dbl,k,g⟩ := h
    rcases k with ⟨hr,e⟩|⟨nr,m⟩
    · rw [insert_eq_of_mem hr] at g
      have no : ¬Good W r := by
        intro q
        apply bal
        intro i hi
        by_cases eq : i=r
        · exact eq.symm ▸ q
        exact g _ hi eq
      obtain ⟨J,d,ch⟩ := H.records hp hr no dbl (by simp [e])
      exact H.dense hp no g ch
    have reachD : (reach W C (r+r)).card ≤ D.card := by
      apply le_trans _ (card_image_le (s := D) (f := fun i => triple i-(r+r)))
      apply card_le_card
      intro c hc
      obtain ⟨cc,i,hi,e⟩ := mem_filter.mp hc
      have eq : triple i-(r+r)=c := by linear_combination -e
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_,by rw [eq];exact cc⟩,eq⟩
      exact fun n => nr (n ▸ hi)
    have := (H.residual (triple_inj hp)).2 _ m
    have := remove C (reach W C (r+r))
    have := H.big
    have := H.rare
    have := remove W C
    omega
  have hit : ∀ x ∈ D, ∃ u ∈ Q, ∃ v ∈ Q, ∃ w ∈ Q,
      u ∈ ({r} : Finset (ZMod p)) ∧ x+x+x=u+v+w ∧ ¬(u=x ∧ v=x ∧ w=x) := by
    intro i hi
    obtain ⟨_,ne,c⟩ := mem_filter.mp hi
    have rq := sub (mem_insert_self _ _)
    exact ⟨r,rq,r,rq,_,ws (H.sub c),mem_singleton_self _,by unfold triple; abel,
      fun e => ne e.1.symm⟩
  have price := Rotors.shared_digits Q D {r} ⟨_,sub (mem_insert_self _ _)⟩ b
    ((filter_subset _ _).trans ws) hit
  rw [card_singleton,one_mul] at price
  exact (Nat.mul_le_mul_right p enough).trans (by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (price.trans (Nat.pow_le_pow_right (by decide) sz)))

end Frame

lemma cube_size {S : Finset (ZMod p)} (h : cube S 3 = univ) : T p ≤ S.card := by
  have b := cube_log S (by decide : 0 < 3)
  rw [h,card_univ,ZMod.card] at b
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr b

lemma seed_long {S : Finset (ZMod p)} (two : 2 ≤ S.card)
    (bal : Second.IsTernaryBalanced S) : T p+1 ≤ S.card := by
  obtain ⟨r,hr,t,ht,n⟩ := one_lt_card.mp two
  have h : ∀ x ∈ S.erase r, Good (insert r (S.erase r)) x := by
    rw [insert_erase hr]
    exact fun x hx => bal _ (erase_subset _ _ hx)
  obtain ⟨u,f⟩ := translated_cube (W := S.erase r)
    ⟨t,mem_erase.mpr ⟨n.symm,ht⟩⟩ (notMem_erase _ _) h
  have low := (cube_size f).trans (Nat.cast_le.mpr (card_image_le.trans
    (card_le_card (erase_subset _ _))))
  have up : (S.erase r).card+1 ≤ S.card := by rw [card_erase_of_mem hr]; omega
  exact (add_le_add_left low 1).trans (by exact_mod_cast up)

omit [Fact p.Prime] in
lemma price_length {s n : ℕ} (hp : p.Prime) (many : 2*3^(n+3) ≤ s)
    (cost : s*p ≤ 2*3^(s+3)) : T p+n ≤ s := by
  have low : p*3^n ≤ 3^s := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < 2*3^3)
    have h := (Nat.mul_le_mul_right p many).trans cost
    rw [pow_add,pow_add] at h
    convert h using 1 <;> ring
  have pp := hp.pos
  have z := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp.pos (by positivity))) (Nat.cast_le.mpr low)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity)
    (by positivity),log_pow,log_pow] at z
  have pos : 0 < log 3 := log_pos (by norm_num)
  have eq : T p * log 3 = log p := div_mul_cancel₀ _ pos.ne'
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [eq,z]

lemma Frame.length (H : Frame A W C E a) (hp : 3 < p) :
    T p+1 ≤ W.card ∧ (∃ Q, W ⊆ Q ∧ Second.IsTernaryBalanced Q ∧ Q.card ≤ W.card+3) ∧
      (Second.IsTernaryBalanced W ∨ W.card*p ≤ 2*3^(W.card+3)) := by
  have dich := H.dichotomy hp
  obtain ⟨r,h⟩ := H.anchor hp
  obtain ⟨Q,sub,bal,sz⟩ := H.extension hp h
  refine ⟨?_,⟨Q,(subset_insert _ _).trans sub,bal,sz⟩,dich⟩
  have := card_le_card H.sub
  have := H.big
  have := H.ne
  rcases dich with b|cost
  · exact seed_long (by omega) b
  simpa using price_length (n := 1) Fact.out (by norm_num; omega) cost

end
end Green27.Sign
