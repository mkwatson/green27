module
public import Density.Projections
public import Sign
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
/-!
# From optimal seeds to integer Laplacians

The graph statement is independent of balance and primes. It
concerns finite strongly connected walks with three arrows per vertex,
allowing repetitions, whose integer cofactors have a large common divisor.
-/
namespace Green27.Term
open Finset Matrix Filter Sign
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} [Fact p.Prime]

/-- A nonempty set closed under all three arrows is the entire graph. -/
def Connected (f g h : V → V) : Prop :=
  ∀ U : Finset V, U.Nonempty → (∀ i ∈ U, f i ∈ U ∧ g i ∈ U ∧ h i ∈ U) →
    U = univ

/-- Delete row and column o in the integer row Laplacian. -/
def rooted (f g h : V → V) (o : V) : Matrix {i // i ≠ o} {i // i ≠ o} ℤ :=
  Matrix.of fun i j =>
    (if i.val = j.val then 3 else 0) - (if f i.val = j.val then 1 else 0)
    - (if g i.val = j.val then 1 else 0) - (if h i.val = j.val then 1 else 0)

private lemma pick (a : V → ZMod p) (o x : V) (c : ZMod p) :
    (∑ j : {i // i ≠ o}, (if x = j.val then c else 0) * (a j.val - a o)) =
      c * (a x - a o) := by
  by_cases e : x = o
  · subst x
    simp [fun j : {i // i ≠ o} => Ne.symm j.property]
  rw [sum_eq_single (⟨x,e⟩ : {i // i ≠ o})]
  · simp
  · intro y _ ny
    have u : x ≠ y.val := fun k => ny (Subtype.ext k.symm)
    simp [u]
  · simp

/-- A nonconstant harmonic labelling with distinct labels kills every
integer cofactor modulo p. -/
theorem divides_rooted (two : 2 ≤ Fintype.card V) (f g h : V → V)
    (a : V → ZMod p) (inj : Function.Injective a)
    (bal : ∀ x, 3 * a x = a (f x) + a (g x) + a (h x)) (o : V) :
    (p:ℤ) ∣ (rooted f g h o).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_det]
  let v : {i // i ≠ o} → ZMod p := fun i => a i.val - a o
  have z : ((rooted f g h o).map fun x => (x : ZMod p)) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,rooted,Matrix.of_apply,
      Int.cast_sub,apply_ite (fun x : ℤ => (x : ZMod p)),Int.cast_ofNat,Int.cast_one,
      Int.cast_zero,v,sub_mul,Finset.sum_sub_distrib,pick,Pi.zero_apply]
    linear_combination bal i.val
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x,hx⟩ := exists_ne o
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors z (i := ⟨x,hx⟩)
  exact mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr (fun e => hx (inj e)))

/-- Any choice of one changed rule per vertex of a minimum seed
gives a strongly connected walk. -/
lemma connected_rules {S : Finset (ZMod p)} (size : S.card = seedMin p)
    (f g h : S → S)
    (rules : ∀ i : S, 3 * i.val = (f i).val + (g i).val + (h i).val ∧
      ¬ ((f i).val = i.val ∧ (g i).val = i.val ∧ (h i).val = i.val)) :
    Connected f g h := by
  intro U ne closed
  let W := U.image (fun i => i.val)
  have bal : Second.IsTernaryBalanced W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,w⟩ := closed i hi
    exact ⟨_,mem_image_of_mem _ u,_,mem_image_of_mem _ v,_,mem_image_of_mem _ w,
      by linear_combination (rules i).1,(rules i).2⟩
  have two : 2 ≤ W.card := by
    obtain ⟨i,m⟩ := ne
    have ix : i.val ∈ W := mem_image_of_mem _ m
    obtain ⟨x,hx,y,hy,z,hz,_,diff⟩ := bal _ ix
    by_contra! bad
    have eq (b) (hb : b ∈ W) := card_le_one.mp (show W.card ≤ 1 by omega) b hb _ ix
    exact diff ⟨eq x hx,eq y hy,eq z hz⟩
  apply eq_of_subset_of_card_le (subset_univ U)
  rw [card_univ,Fintype.card_coe,size]
  exact (seed_le two bal).trans card_image_le

theorem optimal_graph (pr : p.Prime) (big : 20 ≤ Nat.log 3 p) :
    ∃ S : Finset (ZMod p), S.card = seedMin p ∧ 2 ≤ S.card ∧
    ∃ f g h : S → S, Connected f g h ∧ ∀ o : S, (p:ℤ) ∣ (rooted f g h o).det := by
  obtain ⟨S,eq,two,bal,_⟩ := optimal pr big
  have pickRule (i : S) : ∃ u v w : S, 3*i.val = u.val+v.val+w.val ∧
      ¬ (u.val = i.val ∧ v.val = i.val ∧ w.val = i.val) := by
    obtain ⟨u,m,v,n,w,r,e,d⟩ := bal _ i.property
    exact ⟨⟨u,m⟩,⟨v,n⟩,⟨w,r⟩,by change 3*i.val = u+v+w; linear_combination e,d⟩
  choose f g h rules using pickRule
  exact ⟨S,eq,two,f,g,h,connected_rules eq f g h rules,divides_rooted
    (by simpa using two) f g h Subtype.val Subtype.val_injective (fun i => (rules i).1)⟩

/-- The finite graph statement proved in Density.Compress. The divisor
d can be composite. L specifies the scale at which d is read. -/
def GraphCompression : Prop :=
  ∀ C : ℕ, ∃ n : ℕ, ∃ F : Finset (Square n), ∃ G : Finset (Square n → ℝ),
    (∀ A ∈ F, Projection A) ∧ (∀ g ∈ G, Continuous g) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (f g h : V → V) (d L : ℕ),
      2 ≤ Fintype.card V → Connected f g h → 3^L ≤ d → Fintype.card V ≤ L+C →
      (∀ o : V, (d:ℤ) ∣ (rooted f g h o).det) →
      ∃ g ∈ G, ∃ A ∈ Submonoid.closure (F : Set (Square n)), g A = (d:ℝ)/3^L

theorem encode (graph : GraphCompression) : MatrixRepresentation := by
  intro C
  obtain ⟨n,F,G,proj,cont,compress⟩ := graph C
  refine ⟨n,F,G,proj,cont,?_⟩
  rw [Fidelity.primesAtTop,eventually_inf_principal]
  filter_upwards [levels 20] with p big pr small
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨S,eq,two,f,g,h,c,div⟩ := optimal_graph pr big
  exact compress S f g h p (Nat.log 3 p) (by simpa using two) c
    (Nat.pow_log_le_self 3 pr.ne_zero) (by simpa [eq] using small) div

end
end Green27.Term
