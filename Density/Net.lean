module
public import Density.Block

@[expose] public section
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable (w : Walk V) {A R W S U : Finset V} {x y z : V} {m : ℕ} {h t b a r : ℝ}

def DAG (B : Finset V) := ∀ S : Finset V, S.Nonempty → Disjoint S B →
  ∃ x ∈ S, ∀ y ∈ S, ¬ w.edge x y

lemma net (ne : R.Nonempty) (lo : ∀ x, a ≤ w.q x)
    (hr : 0 < r) (hu : r ≤ 1) (low : ∀ x ∉ R, w.ret R x ≤ 1/2) :
    ∃ S : Finset V, (S.card:ℝ)*(a*(r^2/2)) ≤ 2*(R.card:ℝ)^2 + R.card ∧
      ∀ x ∉ R, ∃ y ∈ S, w.distR R x y ≤ r := by
  let T := univ.filter fun B : Finset V => Disjoint R B ∧
    ∀ x ∈ B, ∀ y ∈ B, x ≠ y → r < w.distR R x y
  have n : (∅ : Finset V) ∈ T := by simp [T]
  obtain ⟨S,hs,top⟩ := T.exists_max_image card ⟨∅,n⟩
  obtain ⟨d,g⟩ := (mem_filter.mp hs).2
  let W := R ∪ S
  have rw' : R ⊆ W := subset_union_left
  have sw : S ⊆ W := subset_union_right
  let v := fun i => ∑ j ∈ R, w.K W j i
  have pos (i) : 0 ≤ v i := sum_nonneg fun _ m => w.K_nn (rw' m) i
  have jp (i) : 0 ≤ w.jump R W i := sum_nonneg fun _ m =>
    mul_nonneg (w.K_nn m i) (sq_nonneg _)
  have vn : (∑ i ∈ W, w.q i * v i) ≤ R.card := by
    unfold v
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ R, (1:ℝ) := sum_le_sum fun j hj =>
        (w.balance (ne.mono rw') (rw' hj)).le.trans (w.qu j)
      _ = _ := by simp
  have bound (i) (hi : i ∈ S) : r^2/2 ≤ w.jump R W i + v i := by
    have off : i ∉ R := fun m => disjoint_left.mp d m hi
    have ret : w.K W i i ≤ 1/2 := by
      have e : (∑ j ∈ W, w.K W j i * w.H R i j) = w.ret R i :=
        w.expand_av (ne.mono rw') _ (fun j hj => w.Hhar
          (fun k => hj (rw' k)) (by rintro rfl; exact hj (sw hi))) i
      have l := single_le_sum (f := fun j => w.K W j i * w.H R i j)
        (fun j m => mul_nonneg (w.K_nn m i) (w.Hnn _ _)) (sw hi)
      rw [e,w.Hself,mul_one] at l
      exact l.trans (low i off)
    have t : (∑ j ∈ S.erase i, w.K W j i) * r^2 ≤ w.jump R W i := by
      rw [sum_mul]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        ((erase_subset i S).trans sw) (f := fun j => w.K W j i * w.distR R i j ^ 2)
        (fun j m _ => mul_nonneg (w.K_nn m i) (sq_nonneg _)))
      exact sum_le_sum fun j m => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le (g _ hi _ (mem_erase.mp m).2 (mem_erase.mp m).1.symm).le _)
        (w.K_nn (sw (mem_erase.mp m).2) i)
    have s := w.K_sum (ne.mono rw') i
    change (∑ j ∈ R ∪ S, w.K W j i) = 1 at s
    rw [sum_union d,← add_sum_erase S _ hi] at s
    change v i + _ = 1 at s
    have u : r^2 ≤ 1 := pow_le_one₀ hr.le hu
    linarith only [congrArg (fun e : ℝ => e*r^2) s,t,
      mul_le_mul_of_nonneg_left u (pos i),mul_le_mul_of_nonneg_right ret (sq_nonneg r)]
  refine ⟨S,?_,?_⟩
  · rw [← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ i ∈ S, w.q i * (w.jump R W i + v i) :=
        sum_le_sum fun i hi => mul_le_mul (lo i) (bound i hi) (by positivity) (w.qp i).le
      _ ≤ ∑ i ∈ W, w.q i * (w.jump R W i + v i) :=
        sum_le_sum_of_subset_of_nonneg sw (fun i _ _ =>
          mul_nonneg (w.qp i).le (add_nonneg (jp i) (pos i)))
      _ ≤ _ := by simp_rw [mul_add,sum_add_distrib]; exact add_le_add (w.energyBound rw') vn
  intro x hx
  by_contra! bad
  have out : x ∉ S := by intro h; have := bad _ h; rw [w.self] at this; linarith
  have k : insert x S ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · exact disjoint_left.mpr fun y hy m =>
        (mem_insert.mp m).elim (fun e => hx (e ▸ hy)) (disjoint_left.mp d hy)
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|u
    · exact bad j (mem_of_mem_insert_of_ne hj e.symm)
    rcases mem_insert.mp hj with rfl|l
    · rw [w.sym]; exact bad _ u
    exact g i u j l e
  have := top _ k
  rw [card_insert_of_notMem out] at this
  omega

def ball (R : Finset V) (z : V) (r : ℝ) :=
  univ.filter fun x => x ∉ R ∧ w.distR R x z ≤ 3*r

theorem cut_all (cover : ∀ x ∉ R, ∃ z ∈ S, w.distR R x z ≤ r)
    (short : ∀ x ∉ U, ∀ y, w.edge x y → w.distR R x y < r)
    (B : V → Finset V)
    (charts : ∀ z, Nonempty (w.Chart (w.ball R z r) R h t b m))
    (cut : ∀ z, ∀ X ⊆ w.ball R z r, Disjoint X (B z) →
      ∀ i j, via X w.edge i j → w.distR R i j < r) :
    w.DAG (R ∪ U ∪ S.biUnion B) := by
  intro X ne dis
  have out (i) (hi : i ∈ X) := disjoint_left.mp dis hi
  have off (i) (hi : i ∈ X) : i ∉ R := fun m => out i hi
    (mem_union_left _ (mem_union_left _ m))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨z,hz,l⟩ := cover x (off x hx)
  obtain ⟨c⟩ := charts z
  let A := w.ball R z r
  let Y := X ∩ A
  have sy : Y ⊆ A := inter_subset_right
  have yx : Y ⊆ X := inter_subset_left
  have d : Disjoint Y (B z) := disjoint_left.mpr fun i hi m =>
    out i (yx hi) (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,m⟩))
  have nn : 0 ≤ w.distR R x z := sum_nonneg fun _ _ => abs_nonneg _
  have k : x ∈ Y := mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,off _ hx,by linarith⟩⟩
  let Z := Y.filter (via Y w.edge x)
  obtain ⟨i,hi,top⟩ := Z.exists_max_image c.rank
    ⟨x,mem_filter.mpr ⟨k,here k _⟩⟩
  obtain ⟨yi,p⟩ := mem_filter.mp hi
  refine ⟨i,yx yi,?_⟩
  intro j hj e
  have a := cut z Y sy d x i p
  have o : i ∉ U := fun m => out _ (yx yi) (mem_union_left _ (mem_union_right _ m))
  have v := short i o j e
  have yj : j ∈ Y := by
    refine mem_inter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,off _ hj,?_⟩⟩
    linarith [w.tri R j i z,w.tri R i x z,w.sym R i j,w.sym R i x]
  exact (c.inc i (sy yi) j (sy yj) e).not_ge (top j (mem_filter.mpr ⟨yj,p.more e yj⟩))

end
end Green27.Term.Walk
