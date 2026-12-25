module
public import Density.Sweep

@[expose] public section
/-!
# Compression of a common divisor of all rooted minors

The functions used for the readout are explicit determinant polynomials.
Only the sequence of subset averages has unbounded length.
-/
namespace Green27.Term
open Finset Matrix _root_.Green27.Term.Walk
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

def value {l k : ℕ} (e d : ℕ) (X Y : Fin k → Finset (Fin l)) (A : Square l) :=
  (3:ℝ)^e * (Matrix.of fun i j : Fin k =>
    (if i = j then (1:ℝ) else 0) - readPair A (X i) (Y j)).det / d

lemma value_cont {l k : ℕ} (e d : ℕ) (X Y : Fin k → Finset (Fin l)) :
    Continuous (value e d X Y) := by
  unfold value
  refine (continuous_const.mul (Continuous.matrix_det (continuous_matrix ?_))).div_const _
  intro i j
  simp only [of_apply,readPair,readAt]
  apply continuous_const.sub
  apply continuous_const.mul
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  exact continuous_id.matrix_elem _ _

def values (l N C : ℕ) : Finset (Square l → ℝ) :=
  (range (N+1)).biUnion fun k => (range (C+1)).biUnion fun e =>
    (range (3^C+1)).biUnion fun d =>
      (univ : Finset ((Fin k → Finset (Fin l)) × (Fin k → Finset (Fin l)))).image
        fun p => value e d p.1 p.2

lemma values_cont (l N C : ℕ) : ∀ v ∈ values l N C, Continuous v := by
  intro v hv
  obtain ⟨k,_,m⟩ := mem_biUnion.mp hv
  obtain ⟨e,_,r⟩ := mem_biUnion.mp m
  obtain ⟨d,_,s⟩ := mem_biUnion.mp r
  obtain ⟨p,_,rfl⟩ := mem_image.mp s
  exact value_cont _ _ _ _

lemma realize {l N C : ℕ} {V : Type} [Fintype V] [DecidableEq V] (w : Walk V)
    {B : Finset V} (dag : w.DAG B) (ne : B.Nonempty) (sz : B.card ≤ N)
    {s : ℝ} (sp : 0 < s) {n : V → ℕ}
    (wt : ∀ x, 0 < n x ∧ n x ≤ 3^C ∧ w.q x = s*n x)
    (p : 0 < l) (room : N*(3*3^C) ≤ l) {e : ℕ} (le : e ≤ C) :
    ∃ v ∈ values l N C, ∃ A : Square l, word A ∧ v A = (3:ℝ)^e*s := by
  obtain ⟨o,ho⟩ := ne
  have h (x) := (wt x).2.2
  have cap := (w.start_size n sp h (fun i => (wt i).2.1) B).trans
    ((Nat.mul_le_mul_right _ sz).trans room)
  obtain ⟨A,t,X,Y,ok⟩ := w.endpoints n dag sp h (fun x => (wt x).1) cap p
  let k := (B.erase o).card
  let u : Fin k ≃ {i // i ∈ B.erase o} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (B.erase o))).symm
  let L := fun i => X (u i).val
  let R := fun i => Y (u i).val
  have uk (i) := (mem_erase.mp (u i).property).2
  have eq : (Matrix.of fun i j : Fin k => (if i = j then (1:ℝ) else 0) -
      readPair A (L i) (R j)) = (w.reduced B o).submatrix u u := by
    ext i j
    simp only [L,R,of_apply,ok _ (uk i) _ (uk j),submatrix_apply,reduced,u.injective.eq_iff]
  have small : k ≤ N := (card_le_card (erase_subset o B)).trans sz
  have m : value e (n o) L R ∈ values l N C := by
    refine mem_biUnion.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le small),mem_biUnion.mpr
      ⟨e,mem_range.mpr (Nat.lt_succ_of_le le),mem_biUnion.mpr
      ⟨n o,mem_range.mpr (Nat.lt_succ_of_le (wt o).2.1),?_⟩⟩⟩
    exact mem_image.mpr ⟨(L,R),mem_univ _,rfl⟩
  refine ⟨_,m,A,t,?_⟩
  rw [value,eq,det_submatrix_equiv_self,w.reduce dag ho,h o,← mul_assoc,mul_div_cancel_right₀]
  exact_mod_cast (wt o).1.ne'

theorem graphCompression : GraphCompression := by
  intro C
  let a := 1/(3:ℝ)^C
  have ap : 0 < a := by unfold a; positivity
  have au : a ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := C)) |>.trans (by norm_num)
  obtain ⟨N,cut⟩ := Walk.feedback ap au
  let l := N*(3*3^C)+1
  refine ⟨l,averages l,values l N C,avg_all l,values_cont _ _ _,?_⟩
  intro V _ _ f g h d L two con big size div
  let w : Walk V := ⟨f,g,h,con⟩
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨n,s,e,sp,low,le,eq,wt⟩ := w.weights o big size div
  have lo (x) : a ≤ w.q x := by
    rw [(wt x).2.2]
    exact low.trans (le_mul_of_one_le_right sp.le (by exact_mod_cast (wt x).1))
  obtain ⟨B,ne,sz,dag⟩ := cut w o lo
  rw [eq]
  exact realize w dag ne sz sp wt (Nat.succ_pos _) (Nat.le_succ _) le

end
end Green27.Term
