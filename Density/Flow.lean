module
public import Density.Trace

@[expose] public section
namespace Green27.Term.Walk
open Matrix Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {V : Type} [Fintype V] [DecidableEq V] (w : Walk V)
variable {B R : Finset V} {i j x y : V}

lemma qp (x : V) : 0 < w.q x := (w.rangeD (singleton_nonempty x)).1
lemma qu (x : V) : w.q x ≤ 1 := (w.rangeD (singleton_nonempty x)).2

lemma stationary (u : V → ℝ) (x : V) :
    ∑ i, w.q i * (u i - w.av u i) = 0 := by
  let A := w.M ∅
  have z : A.det = 0 := by
    apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := fun _ => (1 : ℝ)) (i := x)
    · ext i; simp [A,w.action,av]; norm_num
    · exact mem_nonZeroDivisors_of_ne_zero one_ne_zero
  have col (j k : V) : A.adjugate k j = w.q j := by
    have d : A.adjugate j j = w.q j := by
      rw [adjugate_apply]
      have r : A.updateRow j (Pi.single j 1) = w.M {j} := by
        ext a b
        by_cases e : a = j
        · subst a; simp [M,Pi.single_apply,eq_comm]
        simp [A,M,e]
      rw [r]; rfl
    let v := fun i => A.adjugate i j
    have e : w.M {j} *ᵥ v = w.M {j} *ᵥ (fun _ => w.q j) := by
      ext a
      rw [w.action,w.action]
      by_cases m : a = j
      · subst a; simp [v,d]
      have h : (w.M ∅ *ᵥ v) a = 0 := by
        change (A * A.adjugate) a j = _
        rw [mul_adjugate,z]; simp
      rw [w.action] at h
      simp only [mem_singleton,m,notMem_empty,ite_false] at h ⊢
      rw [h]
      unfold av; ring
    exact congrFun (mulVec_injective_iff_isUnit.mpr
      ((w.M {j}).isUnit_iff_isUnit_det.mpr (w.unit (singleton_nonempty j))) e) k
  have h : (A.adjugate *ᵥ (A *ᵥ u)) x = 0 := by
    rw [mulVec_mulVec,adjugate_mul,z]; simp
  rw [mulVec,dotProduct] at h
  simp only [col] at h
  simp only [show A = w.M ∅ from rfl,w.action,notMem_empty,ite_false] at h
  exact h

lemma balance (_ne : B.Nonempty) (hy : y ∈ B) :
    ∑ i ∈ B, w.q i * w.K B y i = w.q y := by
  have h := w.stationary (w.F B y) y
  rw [← sum_subset (subset_univ B) (fun i _ hi => by
    rw [w.F_off hy hi]; simp [K])] at h
  simp_rw [mul_sub] at h
  rw [sum_sub_distrib] at h
  have t : ∑ i ∈ B, w.q i * w.F B y i = w.q y := by
    apply Eq.trans (sum_congr rfl (g := fun i => w.q i * if i = y then 1 else 0)
      (fun i hi => by rw [w.F_on hi]))
    simp [mul_ite,hy]
  rw [t] at h
  exact (sub_eq_zero.mp h).symm

lemma integrate (ne : B.Nonempty) (u : V → ℝ) :
    ∑ x ∈ B, w.q x * (∑ y ∈ B, w.K B y x * u y) =
      ∑ y ∈ B, w.q y * u y := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← sum_mul,w.balance ne hy]

lemma Hnn (y x : V) : 0 ≤ w.H R y x := w.F_nn (mem_insert_self y R) x
lemma Hself (y : V) : w.H R y y = 1 := by
  simp [H,w.F_on (mem_insert_self y R)]
lemma Hzero (m : x ∈ R) (n : y ∉ R) : w.H R y x = 0 := by
  rw [H,w.F_on (mem_insert_of_mem m),ite_eq_right (by rintro rfl; contradiction)]
lemma Hone (y x : V) : w.H R y x ≤ 1 :=
  (single_le_sum (f := fun i => w.F (insert y R) i x)
    (fun _ h => w.F_nn h x) (mem_insert_self y R)).trans_eq
      (w.F_sum (insert_nonempty _ _) x)

lemma Hhar (m : x ∉ R) (n : x ≠ y) : w.H R y x = w.av (w.H R y) x :=
  w.F_off (mem_insert_self y R) (by simp [m,n])

lemma Hsup (m : x ∉ R) (y : V) : w.av (w.H R y) x ≤ w.H R y x := by
  by_cases h : x = y
  · subst x
    rw [w.Hself]
    unfold av
    linarith [w.Hone (R := R) y (w.f y),w.Hone (R := R) y (w.g y),
      w.Hone (R := R) y (w.h y)]
  exact (w.Hhar m h).ge

lemma hit_mul (my : y ∉ R) (x z : V) :
    w.H R y x * w.H R z y ≤ w.H R z x := by
  apply w.compare (fun i => w.H R y i * w.H R z y) (w.H R z) (insert_nonempty y R)
  · intro i hi
    rcases mem_insert.mp hi with rfl|m
    · rw [w.Hself,one_mul]
    rw [w.Hzero m my,zero_mul]
    exact w.Hnn _ _
  intro i hi
  obtain ⟨n,m⟩ := not_or.mp (mt mem_insert.mpr hi)
  have a : w.av (fun i => w.H R y i * w.H R z y) i = w.H R y i * w.H R z y := by
    conv_rhs => rw [w.Hhar m n]
    unfold av; ring
  rw [a,sub_self]
  exact sub_nonneg.mpr (w.Hsup m _)

lemma hit_ret (mx : x ∉ R) (my : y ∉ R) (n : x ≠ y) :
    w.H R y x * w.H R x y ≤ w.ret R x := by
  rw [w.Hhar mx n]
  change _ ≤ w.av (w.H R x) x
  unfold av
  linarith [w.hit_mul my (w.f x) x,w.hit_mul my (w.g x) x,w.hit_mul my (w.h x) x]

lemma hit_edge (e : w.edge x y) (m : x ∉ R) : 1/3 ≤ w.H R y x := by
  by_cases n : x = y
  · subst x; rw [w.Hself]; norm_num
  rw [w.Hhar m n]
  unfold av
  have a := w.Hnn (R := R) y (w.f x)
  have b := w.Hnn (R := R) y (w.g x)
  have c := w.Hnn (R := R) y (w.h x)
  have d := w.Hself (R := R) y
  rcases e with e|e|e <;> rw [e] <;> linarith

lemma ret_loop (e : w.edge x x) (R : Finset V) : 1/3 ≤ w.ret R x := by
  change _ ≤ w.av (w.H R x) x
  unfold av
  have a := w.Hnn (R := R) x (w.f x)
  have b := w.Hnn (R := R) x (w.g x)
  have c := w.Hnn (R := R) x (w.h x)
  have d := w.Hself (R := R) x
  rcases e with e|e|e <;> rw [e] <;> linarith

lemma ret_nn (R : Finset V) (x : V) : 0 ≤ w.ret R x :=
  w.K_nn (mem_insert_self x R) x

/-- A greedy set of boundaries with no large single return left. -/
theorem boundaries (o : V) {a d : ℝ} (ha : 0 < a) (lo : a ≤ w.q o) (hd : 0 < d) :
    ∃ R : Finset V, R.Nonempty ∧ (R.card:ℝ)* (a*d) ≤ 1 + a*d ∧
      ∀ x ∉ R, w.ret R x < d := by
  let S := univ.filter fun B : Finset V => B.Nonempty ∧ a ≤ w.D B ∧
    (B.card:ℝ)*(a*d) ≤ w.D B + a*d
  have s : {o} ∈ S := mem_filter.mpr ⟨mem_univ _,singleton_nonempty o,lo,by
    simp; exact le_trans ha.le lo⟩
  obtain ⟨R,m,maxR⟩ := S.exists_max_image Finset.card ⟨_,s⟩
  obtain ⟨ne,hq,hc⟩ := (mem_filter.mp m).2
  refine ⟨R,ne,hc.trans (add_le_add_left (w.rangeD ne).2 _),?_⟩
  intro x hx
  by_contra! bad
  have u := w.drop (mem_insert_self x R)
  rw [erase_insert hx] at u
  change w.D R = w.D (insert x R) * (1 - w.ret R x) at u
  have p := (w.rangeD (insert_nonempty x R)).1
  have j : a ≤ w.D (insert x R) := by nlinarith
  have g := mul_le_mul j bad hd.le p.le
  have v : insert x R ∈ S := mem_filter.mpr ⟨mem_univ _,insert_nonempty _ _,j,by
    rw [card_insert_of_notMem hx]; push_cast; linarith⟩
  have := maxR _ v
  rw [card_insert_of_notMem hx] at this
  omega

end
end Green27.Term.Walk
