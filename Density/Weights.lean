module
public import Density.Feedback

@[expose] public section
/-!
# Integer stationary weights and the reduced determinant
-/
namespace Green27.Term.Walk
open Matrix Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V] (w : Walk V)
variable {x o : V} {B U : Finset V}

lemma trim (A : Matrix V V ℝ) (p : V → Prop) [DecidablePred p]
    (onRows : ∀ i, ¬ p i → ∀ j, A i j = if i = j then 1 else 0) :
    A.det = (A.toSquareBlockProp p).det := by
  have u : A.toSquareBlockProp (fun i => ¬ p i) = 1 := by
    ext i j
    change A i.val j.val = _
    simp only [onRows i i.property,one_apply,Subtype.val_inj]
  rw [twoBlockTriangular_det A p,u,det_one,mul_one]
  intro i hi j hj
  rw [onRows i hi,ite_eq_right (by rintro rfl; contradiction)]

lemma scale (o : V) :
    ((rooted w.f w.g w.h o).det : ℝ) = 3^(Fintype.card V - 1)*w.q o := by
  rw [Int.cast_det,q,D,trim _ (fun i => i ≠ o)]
  · have e : (rooted w.f w.g w.h o).map (fun i => (i:ℝ)) =
        (3:ℝ) • (w.M {o}).toSquareBlockProp (fun i => i ≠ o) := by
      ext i j
      change ((rooted w.f w.g w.h o i j : ℤ) : ℝ) = 3 * w.M {o} i.val j.val
      simp only [rooted,M,of_apply,mem_singleton,i.property,ite_false,av,Int.cast_sub,
        apply_ite (fun i : ℤ => (i:ℝ)),Int.cast_ofNat,Int.cast_zero,Int.cast_one]
      by_cases e : i.val = j.val <;> simp only [e,ite_true,ite_false] <;> ring
    rw [e,det_smul,Fintype.card_subtype_compl]
    simp
  intro i hi j
  have h : i = o := not_not.mp hi
  simp [M,h]

/-- The divisor normalized at the graph order. -/
theorem weights (o : V) {C d L : ℕ}
    (hd : 3^L ≤ d) (size : Fintype.card V ≤ L+C)
    (div : ∀ x, (d:ℤ) ∣ (rooted w.f w.g w.h x).det) :
    ∃ (n : V → ℕ) (s : ℝ) (k : ℕ), 0 < s ∧ 1/(3:ℝ)^C ≤ s ∧ k ≤ C ∧
      (d:ℝ)/3^L = 3^k*s ∧ ∀ x, 0 < n x ∧ n x ≤ 3^C ∧ w.q x = s * n x := by
  let j := Fintype.card V - 1
  have dp : 0 < (d:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by positivity) hd)
  let s := (d:ℝ)/3^j
  have sp : 0 < s := by unfold s; positivity
  have sl : 1/(3:ℝ)^C ≤ s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      (3:ℝ)^j ≤ 3^(L+C) := pow_le_pow_right₀ (by norm_num) (by unfold j; omega)
      _ ≤ _ := by rw [pow_add]; gcongr; exact_mod_cast hd
  have get (x) : ∃ k : ℕ, 0 < k ∧ k ≤ 3^C ∧ w.q x = s * k := by
    obtain ⟨v,hv⟩ := div x
    have e : w.q x = s * (v:ℝ) := by
      have h := (w.scale x).symm
      rw [hv,Int.cast_mul,Int.cast_natCast] at h
      unfold s
      rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
      exact h
    have pos : 0 < v := by
      have h := w.qp x
      rw [e] at h
      exact_mod_cast pos_of_mul_pos_right h sp.le
    have h : 0 < (v:ℝ) := by exact_mod_cast pos
    have u := (mul_le_mul_of_nonneg_right sl h.le).trans (e.ge.trans (w.qu x))
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul] at u
    refine ⟨v.toNat,by omega,?_,?_⟩
    · exact Int.toNat_le.mpr (by exact_mod_cast u)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg pos.le]
    exact e
  choose n good using get
  have su : s ≤ 1 :=
    (le_mul_of_one_le_right sp.le
      (show 1 ≤ (n o:ℝ) by exact_mod_cast (good o).1)).trans
        ((good o).2.2.ge.trans (w.qu o))
  have le : L ≤ j := by
    have l : (3:ℝ)^L ≤ d := by exact_mod_cast hd
    have u : (d:ℝ) ≤ 3^j := (div_le_one (by positivity)).mp su
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<3)).mp (l.trans u)
  refine ⟨n,s,j-L,sp,sl,by unfold j; omega,?_,good⟩
  unfold s
  conv_rhs => rw [show j = j-L+L from (Nat.sub_add_cancel le).symm,pow_add]
  rw [show j-L+L-L = j-L by omega]
  field_simp

/-- The remaining vertices can be processed in reverse topological order. -/
lemma sink (dag : w.DAG B) (sub : B ⊆ U) (n : U ≠ univ) :
    ∃ x ∉ U, w.f x ∈ U ∧ w.g x ∈ U ∧ w.h x ∈ U := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ U := by
    by_contra! bad
    exact n (eq_univ_of_forall bad)
  obtain ⟨x,hx,v⟩ := dag (univ \ U) ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩
    (disjoint_left.mpr fun i hi m => (mem_sdiff.mp hi).2 (sub m))
  have k (i) (h : w.edge x i) : i ∈ U := by
    by_contra b
    exact v i (mem_sdiff.mpr ⟨mem_univ _,b⟩) h
  exact ⟨x,(mem_sdiff.mp hx).2,k _ (Or.inl rfl),k _ (Or.inr (Or.inl rfl)),
    k _ (Or.inr (Or.inr rfl))⟩

lemma acyclic (dag : w.DAG B) : w.D B = 1 := by
  suffices ∀ U, B ⊆ U → w.D U = 1 from this B Subset.rfl
  intro U
  refine strongDownwardInductionOn U (n := Fintype.card V)
    (p := fun U => B ⊆ U → w.D U = 1) ?_ (card_le_univ U)
  intro U ih _ sub
  by_cases e : U = univ
  · rw [e,w.Duniv]
  obtain ⟨x,hx,u,v,r⟩ := w.sink dag sub e
  have l := w.drop (mem_insert_self x U)
  rw [erase_insert hx,ih (card_le_univ _) (ssubset_insert hx) (sub.trans (subset_insert _ _))] at l
  have a (j) (m : j ∈ U) : w.F (insert x U) x j = 0 := w.Hzero m hx
  simpa [K,av,a _ u,a _ v,a _ r] using l

def reduced (B : Finset V) (o : V) : Matrix {i // i ∈ B.erase o} {i // i ∈ B.erase o} ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - w.K B j.val i.val

lemma reduce (dag : w.DAG B) (ho : o ∈ B) : (w.reduced B o).det = w.q o := by
  let N := w.M {o} * (w.M B)⁻¹
  have row (i j) : N i j =
      w.F B j i - if i = o then 0 else w.K B j i := by
    change (w.M {o} *ᵥ w.F B j) i = _
    simp only [w.action,mem_singleton,K]
  have d : N.det = w.q o := by
    unfold N
    rw [det_mul,det_nonsing_inv,show (w.M B).det = 1 from w.acyclic dag,Ring.inverse_one,mul_one]
    rfl
  have e : N.toSquareBlockProp (fun i => i ∈ B.erase o) = w.reduced B o := by
    ext i j
    obtain ⟨n,m⟩ := mem_erase.mp i.property
    change N i.val j.val = (if i = j then 1 else 0) - _
    simp only [row,w.F_on m,ite_eq_right n,Subtype.val_inj]
  have t := trim N (fun i => i ∈ B.erase o)
  rw [show Subtype.fintype (fun i => i ∈ B.erase o) = Finset.Subtype.fintype (B.erase o)
    from Subsingleton.elim _ _] at t
  refine (congrArg Matrix.det e.symm).trans ((t ?_).symm.trans d)
  intro i hi j
  rw [row]
  by_cases h : i = o
  · subst i; simp [w.F_on ho]
  have k : i ∉ B := fun m => hi (mem_erase.mpr ⟨h,m⟩)
  simpa [h,k] using w.F_eq ⟨o,ho⟩ j i

end
end Green27.Term.Walk
