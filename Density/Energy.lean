module
public import Density.Cuts

@[expose] public section
/-!
# Quadratic variation without stopping times
-/
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] [DecidableEq V]
variable (w : Walk V) {A R W S U : Finset V} {x y z : V} {m : ℕ} {h t b a r : ℝ}

def jump (R W : Finset V) (x : V) :=
  ∑ i ∈ W, w.K W i x * (w.distR R x i)^2

lemma scalar (rw' : R ⊆ W) (hz : z ∈ R) :
    (∑ x ∈ W, w.q x * ∑ i ∈ W, w.K W i x * (w.F R z x - w.F R z i)^2) ≤ 2 := by
  let u := w.F R z
  have nw : W.Nonempty := ⟨z,rw' hz⟩
  have eq (x) :
      (∑ i ∈ W, w.K W i x * (u x-u i)^2) =
       (∑ i ∈ W, w.K W i x * u i^2) - u x^2 + 2*u x*(u x - w.av u x) := by
    have e := w.expand_av nw u (fun i hi => w.F_off hz (fun e => hi (rw' e))) x
    calc
      _ = (∑ i ∈ W, w.K W i x * u i^2) - 2*u x*(∑ i ∈ W, w.K W i x * u i) +
          (∑ i ∈ W, w.K W i x)*u x^2 := by
        rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [e,w.K_sum nw]; ring
  have cost (x) :
      w.q x * (2*u x*(u x - w.av u x)) ≤ if x = z then 2 else 0 := by
    by_cases e : x = z
    · subst x
      have s : u z = 1 := by simp [u,w.F_on hz]
      have l : 0 ≤ w.av u z := w.K_nn hz z
      rw [s,ite_eq_left rfl]
      nlinarith [w.qp z,w.qu z]
    rw [ite_eq_right e]
    by_cases k : x ∈ R
    · have a : u x = 0 := by simp [u,w.F_on k,e]
      simp [a]
    have a : u x = w.av u x := w.F_off hz k
    rw [sub_eq_zero.mpr a]; simp
  have e := w.integrate nw (fun i => u i^2)
  have endcost : ∑ x ∈ W, w.q x * (2*u x*(u x - w.av u x)) ≤ 2 := by
    apply (sum_le_sum (fun x _ => cost x)).trans
    simp [rw' hz]
  change (∑ x ∈ W, w.q x * ∑ i ∈ W, w.K W i x * (u x-u i)^2) ≤ 2
  simp_rw [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [e,sub_self,zero_add]
  simpa only [mul_sub,sum_sub_distrib] using endcost

lemma energyBound (rw' : R ⊆ W) :
    (∑ x ∈ W, w.q x * w.jump R W x) ≤ 2*(R.card:ℝ)^2 := by
  let d := fun z x i => (w.F R z x - w.F R z i)^2
  have sq (x i) : w.distR R x i ^ 2 ≤ (R.card:ℝ) * ∑ z ∈ R, d z x i := by
    simpa [distR,d] using sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ))
      (fun z => |w.F R z x - w.F R z i|)
  let v := fun z x => w.q x * ∑ i ∈ W, w.K W i x * d z x i
  have c (x) : w.q x * w.jump R W x ≤ (R.card:ℝ) * ∑ z ∈ R, v z x := by
    unfold v jump
    simp_rw [← mul_sum]
    rw [sum_comm (s := R),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (w.qp x).le
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_sum,mul_left_comm (R.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (sq x i) (w.K_nn hi x)
  refine (sum_le_sum (fun x _ => c x)).trans ?_
  rw [← mul_sum,sum_comm]
  have k := sum_le_card_nsmul R (fun z => ∑ x ∈ W, v z x) 2
    (fun _ hz => w.scalar rw' hz)
  rw [nsmul_eq_mul] at k
  exact (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) R.card)).trans_eq (by ring)

lemma budget (rw' : R ⊆ W) (sw : S ⊆ W) (lo : ∀ x, a ≤ w.q x)
    {c : ℝ} (hc : 0 ≤ c) (high : ∀ x ∈ S, c ≤ w.jump R W x) :
    (S.card:ℝ) * (a*c) ≤ 2*(R.card:ℝ)^2 := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (w.energyBound rw')
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sw (f := fun x => w.q x * w.jump R W x)
    (fun x _ _ => mul_nonneg (w.qp x).le (sum_nonneg fun i hi =>
      mul_nonneg (w.K_nn hi x) (sq_nonneg _))))
  exact sum_le_sum fun x hx => mul_le_mul (lo x) (high x hx) hc (w.qp x).le

lemma edgeK (e : w.edge x y) : 1/3 ≤ w.K univ y x := by
  unfold K av
  have u := w.F_nn (mem_univ y) (w.f x)
  have v := w.F_nn (mem_univ y) (w.g x)
  have r := w.F_nn (mem_univ y) (w.h x)
  have j : w.F univ y y = 1 := by simp [w.F_on (mem_univ y)]
  rcases e with e|e|e <;> rw [e] <;> linarith

lemma long (lo : ∀ x, a ≤ w.q x) (hr : 0 < r) (R : Finset V) :
    ∃ S : Finset V, (S.card:ℝ) * (a*(1/3*r^2)) ≤ 2*(R.card:ℝ)^2 ∧
    ∀ x ∉ S, ∀ y, w.edge x y → w.distR R x y < r := by
  let S := univ.filter fun x => ∃ y, w.edge x y ∧ r ≤ w.distR R x y
  refine ⟨S,w.budget (subset_univ _) (subset_univ _) lo (by positivity) ?_,
    fun x hx y e => lt_of_not_ge (fun l => hx (mem_filter.mpr ⟨mem_univ _,y,e,l⟩))⟩
  intro x hx
  obtain ⟨y,e,d⟩ := (mem_filter.mp hx).2
  apply (mul_le_mul (w.edgeK e) (pow_le_pow_left₀ hr.le d 2) (sq_nonneg _) (w.K_nn (mem_univ y) x)).trans
  exact single_le_sum (f := fun i => w.K univ i x * w.distR R x i^2)
    (fun _ hi => mul_nonneg (w.K_nn hi x) (sq_nonneg _)) (mem_univ y)

end
end Green27.Term.Walk
