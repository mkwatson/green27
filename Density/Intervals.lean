module
public import Density.Energy

@[expose] public section
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {w : Walk V} {A R W S U : Finset V} {x y z : V} {m : ℕ} {h t b a r : ℝ}

namespace Chart
variable (c : w.Chart A R h t b m)
include c

/-- A jump is expensive when the only intermediate trace points between
the marked ends are far from its start. -/
lemma expensive (sw : R ⊆ W) (sub : ∀ i ∈ W, i ∉ R → i ∈ A) (hx : x ∈ A)
    (hz : z ∈ A) (wz : z ∈ W) (n : x ≠ z) (hit : b ≤ w.H R z x)
    (sep : ∀ i ∈ W, i ∈ A → c.rank x < c.rank i → (c.rank i < c.rank z ∨ i = z) → r ≤ w.distR R x i)
    (hr : 0 < r) (tiny : (m:ℝ)*t ≤ h*(b/4)) (small : t ≤ b/4) :
    b/2*r^2 ≤ w.jump R W x := by
  let E := W.filter fun j => j ∈ A ∧ c.rank j ≤ c.rank x
  let μ := fun i => w.K W i x
  have pos := c.pos.trans_le c.th
  have nn (i) (hi : i ∈ W) : 0 ≤ μ i := w.K_nn hi x
  have eq (j) (hj : j ∈ W) :
      ∑ i ∈ W, μ i * w.H R j i = w.av (w.H R j) x :=
    w.expand_av ⟨j,hj⟩ _ (fun i hi =>
      w.Hhar (fun k => hi (sw k)) (by rintro rfl; contradiction)) x
  have l : (∑ i ∈ E, μ i) ≤ b/4 := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_comm (b/4)]
    refine (c.charge (S := E) (fun _ hi => (mem_filter.mp hi).2.1)
      (filter_subset _ _) μ nn ?_).trans tiny
    intro j hj
    obtain ⟨wj,aj,v⟩ := mem_filter.mp hj
    rw [eq j wj]
    by_cases e : x = j
    · subst j; exact (c.self _ hx).le
    rw [← w.Hhar (c.off _ hx) e]
    exact (c.back x hx j aj e v).le
  have point (i) (hi : i ∈ W) : w.H R z i * r^2 ≤
      (if i ∈ E then r^2 else 0) + t*r^2 + w.distR R x i ^ 2 := by
    have u := mul_le_mul_of_nonneg_right (w.Hone (R := R) z i) (sq_nonneg r)
    have ht := c.pos
    by_cases k : i ∈ E
    · rw [ite_eq_left k]; nlinarith [sq_nonneg (w.distR R x i),mul_nonneg ht.le (sq_nonneg r)]
    rw [ite_eq_right k,zero_add]
    by_cases e : i ∈ R
    · rw [w.Hzero e (c.off _ hz),zero_mul]; positivity
    have ai := sub _ hi e
    have v : c.rank x < c.rank i := lt_of_not_ge fun p => k (mem_filter.mpr ⟨hi,ai,p⟩)
    by_cases v' : c.rank i < c.rank z ∨ i = z
    · have s := pow_le_pow_left₀ hr.le (sep i hi ai v v') 2
      linarith [mul_nonneg ht.le (sq_nonneg r)]
    have d := c.back i ai z hz (not_or.mp v').2 (le_of_not_gt (not_or.mp v').1)
    exact (mul_le_mul_of_nonneg_right d.le (sq_nonneg r)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have v : (∑ i ∈ W, if i ∈ E then μ i*r^2 else 0) = (∑ i ∈ E, μ i)*r^2 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset _ _),sum_mul]
  have tot : ∑ i ∈ W, μ i = 1 := w.K_sum ⟨z,wz⟩ x
  have e := eq z wz
  rw [← w.Hhar (c.off _ hx) n] at e
  have k : ∑ i ∈ W, μ i * (if i ∈ E then r^2 else 0) ≤ b/4*r^2 := by
    simp only [mul_ite,mul_zero]
    rw [v]; exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  have g : (∑ i ∈ W, μ i*w.H R z i)*r^2 ≤
      (∑ i ∈ W, μ i * (if i ∈ E then r^2 else 0)) +
        (∑ i ∈ W, μ i)*(t*r^2) + ∑ i ∈ W, μ i * w.distR R x i^2 := by
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (point i hi) (nn _ hi)
  rw [e,tot] at g
  change b/2*r^2 ≤ ∑ i ∈ W, μ i * w.distR R x i^2
  linarith only [g,k,mul_le_mul_of_nonneg_right hit (sq_nonneg r),
    mul_le_mul_of_nonneg_right small (sq_nonneg r)]

omit c [Fintype V] in
lemma intervals (k : V → ℕ) (P : Finset (V × V))
    (ord : ∀ p ∈ P, k p.1 < k p.2) :
    ∃ J ⊆ P,
      (∀ p ∈ J, ∀ q ∈ J, p ≠ q → k p.2 ≤ k q.1 ∨ k q.2 ≤ k p.1) ∧
      ∀ p ∈ P, ∃ q ∈ J, k p.1 < k q.2 ∧ k q.2 ≤ k p.2 := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨q,hq,mn⟩ := P.exists_min_image (fun p => k p.2) ne
    let U := P.filter fun p => k q.2 ≤ k p.1
    have sub : U ⊂ P := ⟨filter_subset _ _,fun e => (ord _ hq).not_ge (mem_filter.mp (e hq)).2⟩
    obtain ⟨J,s,r,g⟩ := ih U sub (fun _ h => ord _ (sub.1 h))
    refine ⟨insert q J,insert_subset hq (s.trans sub.1),?_,?_⟩
    · intro i hi j hj n
      rcases mem_insert.mp hi with rfl|a
      · exact Or.inl (mem_filter.mp (s (mem_of_mem_insert_of_ne hj n.symm))).2
      rcases mem_insert.mp hj with rfl|b
      · exact Or.inr (mem_filter.mp (s a)).2
      exact r i a j b n
    intro p hp
    rcases lt_or_ge (k p.1) (k q.2) with b|b
    · exact ⟨_,mem_insert_self _ _,b,mn p hp⟩
    obtain ⟨z,hz,d⟩ := g p (mem_filter.mpr ⟨hp,b⟩)
    exact ⟨_,mem_insert_of_mem hz,d⟩

end Chart
end
end Green27.Term.Walk
