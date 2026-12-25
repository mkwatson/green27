module
public import Density.Graph
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
/-!
# Finite traces of a walk

Identity rows impose Dirichlet data. Inverting this matrix gives first
entrance columns. Replacing one row gives the return identity.
-/
namespace Green27.Term
open Finset Matrix
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

structure Walk (V : Type) [Fintype V] [DecidableEq V] where
  f : V → V
  g : V → V
  h : V → V
  conn : Connected f g h

namespace Walk
variable {V : Type} [Fintype V] [DecidableEq V] (w : Walk V)

def av (u : V → ℝ) (i : V) : ℝ := (u (w.f i) + u (w.g i) + u (w.h i)) / 3
def edge (i j : V) := w.f i = j ∨ w.g i = j ∨ w.h i = j

def M (B : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) -
    if i ∈ B then 0 else w.av (fun z => if z = j then 1 else 0) i

def D (B : Finset V) := (w.M B).det
def q (x : V) := w.D {x}
def F (B : Finset V) (y x : V) := (w.M B)⁻¹ x y
def K (B : Finset V) (y x : V) := w.av (w.F B y) x
def H (R : Finset V) (y : V) := w.F (insert y R) y
def ret (R : Finset V) (y : V) := w.K (insert y R) y y

variable {B R : Finset V} {i j x y : V}

lemma bound (u : V → ℝ) {c : ℝ} (ne : B.Nonempty)
    (onB : ∀ i ∈ B, u i ≤ c) (sub : ∀ i ∉ B, u i ≤ w.av u i) (x : V) : u x ≤ c := by
  obtain ⟨z,_,top⟩ := univ.exists_max_image u ⟨x,mem_univ _⟩
  apply (top x (mem_univ x)).trans
  by_contra! bad
  let U := univ.filter fun i => u i = u z
  have mem (i) : i ∈ U ↔ u i = u z := by simp [U]
  have cl (i) (hi : i ∈ U) : w.f i ∈ U ∧ w.g i ∈ U ∧ w.h i ∈ U := by
    have ei := (mem i).mp hi
    have a := sub i (fun h => bad.not_ge (ei ▸ onB i h))
    unfold av at a
    simp only [mem]
    have s := top (w.f i) (mem_univ _)
    have t := top (w.g i) (mem_univ _)
    have v := top (w.h i) (mem_univ _)
    constructor
    · linarith
    constructor <;> linarith
  have eq := w.conn U ⟨z,(mem z).mpr rfl⟩ cl
  obtain ⟨b,hb⟩ := ne
  exact bad.not_ge (((mem b).mp (eq.symm ▸ mem_univ b)).symm.le.trans (onB b hb))

lemma compare (u v : V → ℝ) (ne : B.Nonempty) (onB : ∀ i ∈ B, u i ≤ v i)
    (sub : ∀ i ∉ B, u i - w.av u i ≤ v i - w.av v i) (x : V) : u x ≤ v x := by
  apply sub_nonpos.mp
  apply w.bound (fun i => u i - v i) ne (fun i m => sub_nonpos.mpr (onB i m)) _ x
  intro i hi
  have h := sub i hi
  unfold av at h ⊢
  linarith

lemma action (B : Finset V) (u : V → ℝ) (i : V) :
    (w.M B *ᵥ u) i = u i - if i ∈ B then 0 else w.av u i := by
  by_cases h : i ∈ B
  · simp [M,mulVec,dotProduct,h,ite_mul]
  simp only [M,mulVec,dotProduct,of_apply,h,ite_false,av,sub_mul,sum_sub_distrib,
    div_mul_eq_mul_div,add_mul,sum_add_distrib,← sum_div]
  simp [ite_mul]

lemma unit (ne : B.Nonempty) : IsUnit (w.M B).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  have go (u v : V → ℝ) (e : w.M B *ᵥ u = w.M B *ᵥ v) : u ≤ v := by
    have a (i) := congrFun e i
    simp only [w.action] at a
    apply w.compare u v ne
    · intro i hi
      exact le_of_eq (by simpa [hi] using a i)
    intro i hi
    exact le_of_eq (by simpa [hi] using a i)
  exact fun u v h => le_antisymm (go u v h) (go v u h.symm)

lemma F_eq (ne : B.Nonempty) (y x : V) :
    w.F B y x - (if x ∈ B then 0 else w.K B y x) = if x = y then 1 else 0 := by
  have e := congrArg (fun A : Matrix V V ℝ => A x y)
    (Matrix.mul_nonsing_inv (w.M B) (w.unit ne))
  change (w.M B *ᵥ w.F B y) x = (1 : Matrix V V ℝ) x y at e
  rw [w.action,Matrix.one_apply] at e
  exact e

lemma F_on (hx : x ∈ B) (y : V) : w.F B y x = if x = y then 1 else 0 := by
  simpa [hx] using w.F_eq ⟨x,hx⟩ y x

lemma F_off (hy : y ∈ B) (hx : x ∉ B) : w.F B y x = w.K B y x := by
  have n : x ≠ y := fun e => hx (e.symm ▸ hy)
  simpa [hx,n,sub_eq_zero] using w.F_eq ⟨y,hy⟩ y x

lemma F_nn (hy : y ∈ B) (x : V) : 0 ≤ w.F B y x := by
  apply w.compare (fun _ => 0) (w.F B y) ⟨y,hy⟩
  · intro i hi
    rw [w.F_on hi]
    split <;> norm_num
  intro i hi
  rw [show w.av (w.F B y) i = w.F B y i from (w.F_off hy hi).symm]
  simp [av]

lemma av_sum {ι : Type} (s : Finset ι) (u : ι → V → ℝ) (x : V) :
    w.av (fun i => ∑ j ∈ s, u j i) x = ∑ j ∈ s, w.av (u j) x := by
  simp only [av,← sum_div,sum_add_distrib]

lemma expansion (ne : B.Nonempty) (u : V → ℝ)
    (har : ∀ i ∉ B, u i = w.av u i) (x : V) :
    ∑ y ∈ B, w.F B y x * u y = u x := by
  let v := fun i => ∑ y ∈ B, w.F B y i * u y
  have e : w.M B *ᵥ v = w.M B *ᵥ u := by
    ext i
    rw [w.action,w.action]
    by_cases hi : i ∈ B
    · simp [v,w.F_on hi,ite_mul,hi]
    simp only [hi,ite_false,sub_eq_sub_iff_add_eq_add]
    have h : v i = w.av v i := by
      unfold v
      rw [w.av_sum B (fun y z => w.F B y z * u y)]
      apply sum_congr rfl
      intro j hj
      rw [w.F_off hj hi]
      unfold K av
      ring
    rw [h,← har i hi]
    ring
  exact congrFun (mulVec_injective_iff_isUnit.mpr ((w.M B).isUnit_iff_isUnit_det.mpr (w.unit ne)) e) x

lemma expand_av (ne : B.Nonempty) (u : V → ℝ)
    (har : ∀ i ∉ B, u i = w.av u i) (x : V) :
    ∑ y ∈ B, w.K B y x * u y = w.av u x := by
  have a := congrArg (fun f => w.av f x) (funext (w.expansion ne u har))
  rw [w.av_sum B (fun j i => w.F B j i * u j)] at a
  refine Eq.trans (sum_congr rfl ?_) a
  intro y _
  unfold K av
  ring

lemma K_nn (hy : y ∈ B) (x : V) : 0 ≤ w.K B y x := by
  unfold K av
  exact div_nonneg (add_nonneg (add_nonneg (w.F_nn hy _) (w.F_nn hy _))
    (w.F_nn hy _)) (by norm_num)

lemma K_sum (ne : B.Nonempty) (x : V) : ∑ y ∈ B, w.K B y x = 1 := by
  simpa [show ∀ x, w.av (fun _ => 1) x = 1 by intro; norm_num [av]] using
    w.expand_av ne (fun _ => 1) (by intros; norm_num [av]) x

lemma F_sum (ne : B.Nonempty) (x : V) : ∑ y ∈ B, w.F B y x = 1 := by
  simpa using w.expansion ne (fun _ => 1) (by intros; norm_num [av]) x

lemma drop (hx : x ∈ B) : w.D (B.erase x) = w.D B * (1 - w.K B x x) := by
  let A := w.M (B.erase x)
  let N := A * (w.M B)⁻¹
  have e : A = N * w.M B := by
    unfold N
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (w.unit ⟨x,hx⟩),Matrix.mul_one]
  have row (i) (n : i ≠ x) (j) : N i j = if i = j then 1 else 0 := by
    have d : A i = w.M B i := by ext k; simp [A,M,n]
    change (A i) ⬝ᵥ _ = _
    rw [d]
    exact (congrArg (fun a : Matrix V V ℝ => a i j)
      (Matrix.mul_nonsing_inv _ (w.unit ⟨x,hx⟩))).trans Matrix.one_apply
  have n : N = (1 : Matrix V V ℝ).updateRow x (N x) := by
    ext i j
    by_cases m : i = x
    · subst i; simp
    simp [row _ m,Matrix.one_apply,m]
  have det : N.det = N x x := by
    conv_lhs => rw [n,← Matrix.cramer_transpose_apply,transpose_one,cramer_one]
    rfl
  have u : N x x = 1 - w.K B x x := by
    change (w.M (B.erase x) *ᵥ w.F B x) x = _
    rw [w.action,w.F_on hx]
    simp [K]
  change A.det = _
  rw [e,det_mul,det,u,mul_comm]
  rfl

lemma Duniv : w.D univ = 1 := by
  have e : w.M univ = 1 := by ext; simp [M,Matrix.one_apply]
  rw [D,e,det_one]

lemma rangeD (ne : B.Nonempty) : 0 < w.D B ∧ w.D B ≤ 1 := by
  revert ne
  refine Finset.strongDownwardInductionOn B (n := Fintype.card V)
    (p := fun s => s.Nonempty → 0 < w.D s ∧ w.D s ≤ 1) ?_ (card_le_univ B)
  · intro B ih _ ne
    by_cases all : B = univ
    · rw [all,w.Duniv]; norm_num
    obtain ⟨x,hx⟩ : ∃ x, x ∉ B := by
      by_contra! h
      exact all (eq_univ_of_forall h)
    have a := ih (card_le_univ (insert x B)) (ssubset_insert hx) (insert_nonempty _ _)
    have b := w.drop (mem_insert_self x B)
    rw [erase_insert hx] at b
    have t := w.K_nn (mem_insert_self x B) x
    have l : w.K (insert x B) x x ≤ 1 :=
      (single_le_sum (f := fun y => w.K (insert x B) y x)
        (fun y hy => w.K_nn hy x) (mem_insert_self _ _)).trans_eq
          (w.K_sum (insert_nonempty _ _) x)
    have nz : w.D B ≠ 0 := (w.unit ne).ne_zero
    constructor
    · exact lt_of_le_of_ne (b.symm ▸ mul_nonneg a.1.le (sub_nonneg.mpr l) :
        0 ≤ w.D B) (Ne.symm nz)
    nlinarith [a.1,a.2]

end Walk
end
end Green27.Term
