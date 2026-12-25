module
public import Density.Average
public import Density.Copies

@[expose] public section
namespace Green27.Term.Walk
open Finset Matrix
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] [DecidableEq V]
variable (w : Walk V) (n : V → ℕ) {a : ℝ} {x y z : V} {B U : Finset V} {l : ℕ}

/-- On the current cut each copy holds the boundary law of its head. -/
def Holds (B U : Finset V) (Y : V → Finset (Fin l)) :=
  ∃ A : Square l, word A ∧ ∃ f : Dart V → Fin l, Set.InjOn f (w.live n B U) ∧
    ∀ i ∈ w.live n B U, ∀ y ∈ B, readAt A (f i) (Y y) = w.F B y (w.dest i)

lemma begin_at (cap : (w.live n B B).card ≤ l) (p : 0 < l) :
    ∃ Y : V → Finset (Fin l), w.Holds n B B Y := by
  let S := w.live n B B
  let e : S ↪ Fin l := (Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin l) by simpa using cap)).some
  let f := fun i => if h : i ∈ S then e ⟨i,h⟩ else (⟨0,p⟩ : Fin l)
  have inj : Set.InjOn f S := by
    intro i hi j hj d
    change i ∈ S at hi
    change j ∈ S at hj
    simp only [f,dite_eq_left hi,dite_eq_left hj] at d
    exact congrArg Subtype.val (e.injective d)
  let Y := fun y => (S.filter (fun i => w.dest i = y)).image f
  refine ⟨Y,1,(Submonoid.one_mem _),f,inj,?_⟩
  intro i hi y _
  have a := ((w.first n).mp hi).2
  have iff : f i ∈ Y y ↔ w.dest i = y := by
    constructor
    · intro m
      obtain ⟨j,hj,d⟩ := mem_image.mp m
      exact (inj (mem_filter.mp hj).1 hi d) ▸ (mem_filter.mp hj).2
    exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)
  rw [w.F_on a]
  simp [readAt,Matrix.one_apply,iff]

lemma advance (ha : 0 < a) (wt : ∀ i, w.q i = a*n i) (pos : ∀ i, 0 < n i)
    (sub : B ⊆ U) (hx : x ∉ U) (s : w.f x ∈ U ∧ w.g x ∈ U ∧ w.h x ∈ U)
    (Y : V → Finset (Fin l)) (rep : w.Holds n B U Y) : w.Holds n B (insert x U) Y := by
  have off : x ∉ B := fun h => hx (sub h)
  obtain ⟨d,e⟩ := w.exchange n off hx s
  obtain ⟨A,p,f,inj,ok⟩ := rep
  have eq : (w.enter n x).card = (out n x).card :=
    (w.enter_card n ha wt x).trans (out_card n x).symm
  obtain ⟨g,m,step⟩ := recycle d e eq f inj
  let S := (out n x).image f
  have q : avg S ∈ averages l := mem_image_of_mem _ (mem_univ S)
  have j : Set.InjOn f (out n x) := fun _ hi _ hj r => inj (d hi) (d hj) r
  have k : S.card = 3*n x := (card_image_iff.mpr j).trans (out_card n x)
  refine ⟨avg S * A,Submonoid.mul_mem _ (Submonoid.subset_closure q) p,g,m,?_⟩
  intro i hi y hy
  rcases step i hi with ⟨t,u⟩|⟨t,u,v⟩
  · have b := (mem_filter.mp t).2
    rw [read_avg u,k,b,w.F_off hy off]
    have a1 : ∑ l ∈ S, readAt A l (Y y) = 3*(n x:ℝ)* w.K B y x := by
      unfold S
      rw [sum_image j]
      exact (sum_congr rfl (fun z hz => ok z (d hz) y hy)).trans (w.sum_out n x (w.F B y))
    rw [a1,Nat.cast_mul,Nat.cast_ofNat,inv_mul_cancel_left₀]
    have := pos x
    positivity
  rw [read_out v,u]
  exact ok _ t _ hy

theorem sweep (dag : w.DAG B) (ha : 0 < a) (wt : ∀ i, w.q i = a*n i)
    (pos : ∀ i, 0 < n i) (cap : (w.live n B B).card ≤ l) (p : 0 < l) :
    ∃ Y : V → Finset (Fin l), w.Holds n B univ Y := by
  obtain ⟨Y,r⟩ := w.begin_at n cap p
  refine ⟨Y,?_⟩
  suffices ∀ U, B ⊆ U → w.Holds n B U Y → w.Holds n B univ Y from this B Subset.rfl r
  intro U
  refine strongDownwardInductionOn U (n := Fintype.card V)
    (p := fun U => B ⊆ U → w.Holds n B U Y → w.Holds n B univ Y) ?_ (card_le_univ U)
  intro U ih _ sub rep
  by_cases e : U = univ
  · rwa [e] at rep
  obtain ⟨x,hx,v⟩ := w.sink dag sub e
  exact ih (card_le_univ _) (ssubset_insert hx) (sub.trans (subset_insert _ _))
    (w.advance n ha wt pos sub hx v Y rep)

def readPair (A : Square l) (X Y : Finset (Fin l)) :=
  (X.card:ℝ)⁻¹ * ∑ i ∈ X, readAt A i Y

theorem endpoints (dag : w.DAG B) (ha : 0 < a) (wt : ∀ i, w.q i = a*n i)
    (pos : ∀ i, 0 < n i) (cap : (w.live n B B).card ≤ l) (p : 0 < l) :
    ∃ A : Square l, word A ∧ ∃ X Y : V → Finset (Fin l),
      ∀ i ∈ B, ∀ j ∈ B, readPair A (X i) (Y j) = w.K B j i := by
  obtain ⟨Y,A,g,f,inj,eq⟩ := w.sweep n dag ha wt pos cap p
  refine ⟨A,g,fun i => (out n i).image f,Y,?_⟩
  intro i hi j hj
  have e := w.last n hi
  have d : Set.InjOn f (out n i) := fun _ m _ l r => inj (e m) (e l) r
  unfold readPair
  rw [card_image_iff.mpr d,sum_image d,out_card]
  have h := (sum_congr (s₁ := out n i) rfl (fun z hz => eq z (e hz) j hj)).trans
    (w.sum_out n i (w.F B j))
  rw [h,Nat.cast_mul,Nat.cast_ofNat,inv_mul_cancel_left₀]
  · rfl
  have := pos i
  positivity

end
end Green27.Term.Walk
