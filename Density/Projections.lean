module
public import Density.Products
public import Density.Windows
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
namespace Green27.Term
open Matrix Finset Filter
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- Each averaging operation on a group of coordinates is a symmetric idempotent. -/
def Projection (P : Square n) : Prop := Pᵀ=P ∧ P*P=P

def energy (A : Square n) := trace (Aᵀ * A)

lemma entry (A : Square n) (i j : Fin n) : A i j ^ 2 ≤ energy A := by
  unfold energy Matrix.trace
  have elem (j) : (Aᵀ * A).diag j = ∑ i, (A i j)^2 := by
    simp [Matrix.diag,Matrix.mul_apply,sq]
  simp_rw [elem]
  exact (single_le_sum (f := fun k => (A k j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun k => ∑ i, (A i k)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))

lemma energy_left {P : Square n} (p : Projection P) (A : Square n) :
    energy (P*A) < energy A ∨ P*A=A := by
  by_cases eq : P*A=A
  · exact Or.inr eq
  have pt : (P*A)ᵀ = Aᵀ*P := by rw [transpose_mul,p.1]
  have u : (A-P*A)ᵀ*(A-P*A) = Aᵀ*A-(P*A)ᵀ*(P*A) := by
    rw [transpose_sub,pt,sub_mul,mul_sub,mul_sub,Matrix.mul_assoc Aᵀ P A,
      Matrix.mul_assoc Aᵀ P (P*A),← Matrix.mul_assoc P P A,p.2,sub_self,sub_zero]
  have v : energy (A-P*A)=energy A-energy (P*A) := by
    unfold energy
    rw [u,trace_sub]
  have nz : ∃ i j, (A-P*A) i j ≠ 0 := by
    by_contra! bad
    exact eq (sub_eq_zero.mp (show A-P*A=0 by ext i j; exact bad i j)).symm
  obtain ⟨i,j,h⟩ := nz
  have pos := (sq_pos_of_ne_zero h).trans_le (entry (A-P*A) i j)
  exact Or.inl (sub_pos.mp (v ▸ pos : 0 < energy A-energy (P*A)))

lemma projection_drop {P : Square n} (p : Projection P) : Dissipates energy P := by
  refine ⟨energy_left p,fun A => ?_⟩
  have tr (M : Square n) : energy Mᵀ = energy M := by
    unfold energy
    rw [transpose_transpose,trace_mul_comm]
  have q := energy_left p Aᵀ
  rw [← p.1,← transpose_mul,tr,tr] at q
  exact q.imp_right (fun h => by simpa using congrArg Matrix.transpose h)

theorem compact_products (F : Finset (Square n)) (pr : ∀ A ∈ F, Projection A) :
    IsCompact (products F) := by
  let b := energy (1 : Square n)+1
  have cm : IsCompact ((Set.Icc (-b) b).matrix : Set (Square n)) :=
    isCompact_Icc.matrix
  apply cm.of_isClosed_subset isClosed_closure
  apply closure_minimal _ cm.isClosed
  intro A ha
  change A ∈ Submonoid.closure (F : Set (Square n)) at ha
  have e : energy A ≤ energy (1 : Square n) := by
    induction ha using Submonoid.closure_induction_left with
    | one => exact le_rfl
    | mul_left g hg v _ h =>
      rcases energy_left (pr g hg) v with l|l
      · exact l.le.trans h
      rwa [l]
  intro i j
  have h := (entry A i j).trans e
  unfold b
  exact ⟨by nlinarith [sq_nonneg (A i j+1)],by nlinarith [sq_nonneg (A i j-1)]⟩

theorem countable_projections (F : Finset (Square n)) (pr : ∀ A ∈ F, Projection A) :
    (products F).Countable :=
  countable_products F energy
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace)
    (fun _ m => projection_drop (pr _ m)) (compact_products F pr)

/-- The finite-dimensional representation obtained by cutting the graph.
A single dimension suffices by padding smaller operations with identity
blocks. The finite functions are the possible determinant formulas. -/
def MatrixRepresentation : Prop :=
  ∀ C : ℕ, ∃ n : ℕ, ∃ F : Finset (Square n), ∃ G : Finset (Square n → ℝ),
    (∀ A ∈ F, Projection A) ∧ (∀ g ∈ G, Continuous g) ∧
    ∀ᶠ p : ℕ in Fidelity.primesAtTop, Sign.seedMin p ≤ Nat.log 3 p+C →
      ∃ g ∈ G, ∃ A ∈ Submonoid.closure (F : Set (Square n)), g A = mantissa p

theorem digit_restriction (rep : MatrixRepresentation) : DigitRestriction := by
  intro C
  obtain ⟨n,F,G,pr,ct,r⟩ := rep C
  refine ⟨⋃ g ∈ G, g '' products F,?_,?_,?_⟩
  · exact G.finite_toSet.isCompact_biUnion (fun g hg => (compact_products F pr).image (ct g hg))
  · exact G.countable_toSet.biUnion (fun g _ => (countable_projections F pr).image g)
  filter_upwards [r] with p h k
  obtain ⟨g,m,A,a,e⟩ := h k
  exact Set.mem_iUnion₂.mpr ⟨g,m,A,subset_closure a,e⟩

end
end Green27.Term
