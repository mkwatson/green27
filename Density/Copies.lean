module
public import Density.Weights

@[expose] public section
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] [DecidableEq V]
variable (w : Walk V) (n : V → ℕ) {a : ℝ} {x y z : V} {B U : Finset V}
abbrev Dart (V : Type) := V × Fin 3 × ℕ

def dest (i : Dart V) :=
  if i.2.1 = 0 then w.f i.1 else if i.2.1 = 1 then w.g i.1 else w.h i.1

def out (x : V) : Finset (Dart V) :=
  (univ ×ˢ range (n x)).image (fun j => (x,j))

def allD : Finset (Dart V) := univ.biUnion (out n)
def enter (x : V) := (allD n).filter fun i => w.dest i = x
def live (B U : Finset V) :=
  (allD n).filter fun i => (i.1 ∉ U ∨ i.1 ∈ B) ∧ w.dest i ∈ U

omit [Fintype V] in
lemma depart {i : Dart V} : i ∈ out n x ↔ i.1 = x ∧ i.2.2 < n x := by
  rcases i with ⟨j,k,r⟩
  simp [out,eq_comm,and_comm]

lemma all_mem {i : Dart V} : i ∈ allD n ↔ i.2.2 < n i.1 := by
  simp [allD,depart]

omit [Fintype V] in
lemma out_card (x : V) : (out n x).card = 3*n x := by
  rw [out,card_image_of_injective _ (fun u v (e : (x,u) = (x,v)) => (Prod.mk.inj e).2)]
  simp

lemma sum_out (x : V) (u : V → ℝ) :
    ∑ i ∈ out n x, u (w.dest i) = (3*(n x:ℝ)) * w.av u x := by
  rw [out,sum_image (fun i _ j _ h => (Prod.mk.inj h).2),sum_product]
  simp [Fin.sum_univ_succ,dest,av,nsmul_eq_mul]
  ring

lemma enter_card (ha : 0 < a) (wt : ∀ i, w.q i = a*n i) (x : V) :
    (w.enter n x).card = 3*n x := by
  let u := fun j : V => if j = x then (1:ℝ) else 0
  have eq (i j) (e : i ≠ j) : Disjoint (out n i) (out n j) := by
    exact disjoint_left.mpr fun _ hi hj =>
      e (((depart n).mp hi).1.symm.trans ((depart n).mp hj).1)
  have e : ((w.enter n x).card:ℝ) = ∑ i, (3*(n i:ℝ))*w.av u i := by
    unfold enter allD
    rw [← sum_boole (R := ℝ),sum_biUnion (fun i _ j _ h => eq i j h)]
    exact sum_congr rfl fun i _ => w.sum_out n i u
  have v := w.stationary u x
  simp_rw [mul_sub,sum_sub_distrib] at v
  have l : (∑ i, w.q i * u i) = w.q x := by simp [u,mul_ite]
  rw [l,sub_eq_zero] at v
  simp_rw [wt] at v
  have t : ((w.enter n x).card:ℝ) = 3*n x := by
    rw [e]
    apply mul_left_cancel₀ ha.ne'
    rw [mul_sum]
    calc
      _ = 3 * ∑ i, a*n i*w.av u i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← v]; ring
  exact_mod_cast t

lemma first {i : Dart V} : i ∈ w.live n B B ↔ i ∈ allD n ∧ w.dest i ∈ B := by
  simp [live]; tauto

lemma last (e : x ∈ B) : out n x ⊆ w.live n B univ := by
  intro i hi
  obtain ⟨r,l⟩ := (depart n).mp hi
  simp [live,all_mem,r,e,l]

lemma start_size (ha : 0 < a) (wt : ∀ i, w.q i = a*n i)
    {k : ℕ} (bound : ∀ x, n x ≤ k) (B : Finset V) :
    (w.live n B B).card ≤ B.card * (3*k) := by
  have sub : w.live n B B ⊆ B.biUnion (w.enter n) := by
    intro i hi
    obtain ⟨p,q⟩ := (w.first n).mp hi
    exact mem_biUnion.mpr ⟨_,q,mem_filter.mpr ⟨p,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa only [smul_eq_mul] using sum_le_card_nsmul B (fun x => (w.enter n x).card)
    (3*k) (fun i _ => by rw [w.enter_card n ha wt]; exact Nat.mul_le_mul_left _ (bound i))

lemma exchange (b : x ∉ B) (hx : x ∉ U) (m : w.f x ∈ U ∧ w.g x ∈ U ∧ w.h x ∈ U) :
    out n x ⊆ w.live n B U ∧
    w.live n B (insert x U) ⊆ w.enter n x ∪ (w.live n B U \ out n x) := by
  have q (i : Dart V) (e : i.1 = x) : w.dest i ∈ U := by
    unfold dest; rw [e]; split_ifs <;> tauto
  constructor
  · intro i hi
    obtain ⟨e,l⟩ := (depart n).mp hi
    exact mem_filter.mpr ⟨(all_mem n).mpr (by rwa [e]),Or.inl (by rwa [e]),q i e⟩
  · intro i hi
    obtain ⟨l,o,d⟩ := mem_filter.mp hi
    rcases mem_insert.mp d with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨l,e⟩)
    have ne : i.1 ≠ x := by
      intro z
      rw [z] at o
      simp [b] at o
    have v : i.1 ∉ U ∨ i.1 ∈ B := o.imp_left (fun k t => k (mem_insert_of_mem t))
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨l,v,e⟩,
      fun f => ne ((depart n).mp f).1⟩)

end
end Green27.Term.Walk
