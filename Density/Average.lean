module
public import Density.Graph

@[expose] public section
/-!
# A fixed bank of coordinates
-/
namespace Green27.Term
open Finset Matrix
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {n : ℕ} {I : Type}

def avg (S : Finset (Fin n)) : Square n :=
  Matrix.of fun i j => if i ∈ S then (if j ∈ S then (S.card:ℝ)⁻¹ else 0)
    else if i = j then 1 else 0

def averages (n : ℕ) := univ.image (@avg n)

def word (P : Square n) := P ∈ Submonoid.closure (averages n : Set (Square n))

def readAt (A : Square n) (k : Fin n) (X : Finset (Fin n)) := ∑ i ∈ X, A k i

lemma avg_in {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) (A : Square n) (i : Fin n) :
    (avg S * A) k i = (S.card:ℝ)⁻¹ * ∑ j ∈ S, A j i := by
  simp [Matrix.mul_apply,avg,hk,ite_mul,← mul_sum]

lemma avg_out {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) (A : Square n) (i : Fin n) :
    (avg S * A) k i = A k i := by
  simp [Matrix.mul_apply,avg,hk,ite_mul]

lemma avg_proj (S : Finset (Fin n)) : Projection (avg S) := by
  constructor
  · ext i j
    by_cases e : i = j
    · subst i; rfl
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [avg,e,Ne.symm e,a,b]
  ext i j
  by_cases h : i ∈ S
  · rw [avg_in h]
    have u : ∑ k ∈ S, avg S k j = ∑ _ ∈ S, avg S i j := by
      exact sum_congr rfl fun k hk => by simp [avg,h,hk]
    rw [u,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀]
    exact_mod_cast (card_pos.mpr ⟨i,h⟩).ne'
  exact avg_out h _ _

lemma avg_all (n : ℕ) : ∀ A ∈ averages n, Projection A := by
  intro A h
  obtain ⟨S,_,rfl⟩ := mem_image.mp h
  exact avg_proj S

lemma read_avg {S : Finset (Fin n)} {k : Fin n} (hk : k ∈ S) (A : Square n)
    (X : Finset (Fin n)) :
    readAt (avg S * A) k X = (S.card:ℝ)⁻¹ * ∑ j ∈ S, readAt A j X := by
  simp only [readAt,avg_in hk,← mul_sum]
  rw [sum_comm]

lemma read_out {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) (A : Square n)
    (X : Finset (Fin n)) : readAt (avg S * A) k X = readAt A k X := by
  simp only [readAt,avg_out hk]

/-- Reuse the slots of E for the equal number of new copies in T. -/
lemma recycle [DecidableEq I] {L L' E T : Finset I} (ele : E ⊆ L)
    (sub : L' ⊆ T ∪ (L \ E)) (eq : T.card = E.card)
    (f : I → Fin n) (hf : Set.InjOn f L) :
    ∃ g : I → Fin n, Set.InjOn g L' ∧ ∀ i ∈ L',
      (i ∈ T ∧ g i ∈ E.image f) ∨ (i ∈ L ∧ g i = f i ∧ g i ∉ E.image f) := by
  let b : T ≃ E := Fintype.equivOfCardEq (by simpa using eq)
  let a : I → I := fun i => if hi : i ∈ T then (b ⟨i,hi⟩).val else i
  have l (i) (hi : i ∈ T) : a i ∈ E := by simp [a,hi]
  have r (i) (hi : i ∈ L') (n : i ∉ T) := mem_sdiff.mp ((mem_union.mp (sub hi)).resolve_left n)
  have e (i) (hi : i ∉ T) : a i = i := dite_eq_right hi
  have mem (i) (hi : i ∈ L') : a i ∈ L := by
    by_cases h : i ∈ T
    · exact ele (l i h)
    rw [e i h]
    exact (r i hi h).1
  have iff (i) (hi : i ∈ L') : a i ∈ E ↔ i ∈ T := by
    refine ⟨fun m => ?_,l i⟩
    by_contra no
    rw [e i no] at m
    exact (r i hi no).2 m
  refine ⟨f ∘ a,?_,?_⟩
  · intro i hi j hj d
    have v := hf (mem i hi) (mem j hj) d
    by_cases h : i ∈ T
    · have k := (iff j hj).mp (v ▸ l i h)
      simp only [a,dite_eq_left h,dite_eq_left k] at v
      exact congrArg Subtype.val (b.injective (Subtype.ext v))
    have k : j ∉ T := fun m => h ((iff i hi).mp (v.symm ▸ l j m))
    rwa [e i h,e j k] at v
  intro i hi
  by_cases h : i ∈ T
  · exact Or.inl ⟨h,mem_image_of_mem f (l i h)⟩
  refine Or.inr ⟨(r i hi h).1,congrArg f (e i h),?_⟩
  intro m
  obtain ⟨j,hj,d⟩ := mem_image.mp m
  exact h ((iff i hi).mp ((hf (ele hj) (mem i hi) d) ▸ hj))

end
end Green27.Term
