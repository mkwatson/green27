module
public import Density.Order

@[expose] public section
/-!
# Counting crossings and separated jumps in finite traces
-/
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {w : Walk V} {A R W S U : Finset V} {x y z : V} {m : ℕ} {h t b a r : ℝ}

namespace Chart
variable (c : w.Chart A R h t b m)
include c

lemma cover (sub : S ⊆ A) :
    ∃ E ⊆ S, E.card ≤ m ∧ ∀ i ∈ S, ∃ j ∈ E, h ≤ w.H R j i := by
  have aux (B : Finset V) (s : B ⊆ A) : ∃ E ⊆ B,
      (∀ i ∈ E, ∀ j ∈ E, i ≠ j → w.H R j i < h) ∧
      ∀ i ∈ B, ∃ j ∈ E, h ≤ w.H R j i ∨ i = j := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      rcases B.eq_empty_or_nonempty with rfl|ne
      · exact ⟨∅,Subset.rfl,by simp,by simp⟩
      obtain ⟨j,hj,top⟩ := B.exists_max_image c.rank ne
      let P := B.filter fun i => w.H R j i < h ∧ i ≠ j
      have sub' : P ⊂ B := ⟨filter_subset _ _,fun bad => (mem_filter.mp (bad hj)).2.2 rfl⟩
      obtain ⟨E,inE,rare,hit⟩ := ih P sub' (sub'.1.trans s)
      refine ⟨insert j E,insert_subset hj (inE.trans sub'.1),?_,?_⟩
      · intro i hi k hk n
        rcases mem_insert.mp hi with rfl|u
        · have l := sub'.1 (inE (mem_of_mem_insert_of_ne hk n.symm))
          exact (c.back _ (s hj) _ (s l) n (top k l)).trans_le c.th
        rcases mem_insert.mp hk with rfl|v
        · exact (mem_filter.mp (inE u)).2.1
        exact rare i u k v n
      intro i hi
      by_cases l : h ≤ w.H R j i ∨ i = j
      · exact ⟨_,mem_insert_self _ _,l⟩
      push Not at l
      obtain ⟨k,hk,d⟩ := hit i (mem_filter.mpr ⟨hi,l⟩)
      exact ⟨_,mem_insert_of_mem hk,d⟩
  obtain ⟨E,e,n,v⟩ := aux S sub
  have k : E.card ≤ m := by
    by_contra! big
    obtain ⟨F,d,l⟩ := exists_subset_card_eq big.le
    obtain ⟨i,hi,j,hj,ne,p⟩ := c.thin F ((d.trans e).trans sub) l
    exact (n i (d hi) j (d hj) ne).not_ge p
  refine ⟨E,e,k,?_⟩
  intro i hi
  obtain ⟨j,hj,p|rfl⟩ := v i hi
  · exact ⟨_,hj,p⟩
  exact ⟨_,hj,by rw [w.Hself]; exact c.hu⟩

lemma charge (sub : S ⊆ A) (sw : S ⊆ W) (μ : V → ℝ)
    (nn : ∀ i ∈ W, 0 ≤ μ i)
    (cheap : ∀ j ∈ S, ∑ i ∈ W, μ i * w.H R j i ≤ t) :
    (∑ i ∈ S, μ i)*h ≤ (m:ℝ)*t := by
  obtain ⟨E,e,k,v⟩ := c.cover sub
  rw [sum_mul]
  have z (i) (hi : i ∈ W) (j : V) := mul_nonneg (nn i hi) (w.Hnn (R := R) j i)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ E, μ i * w.H R j i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,hj,s⟩ := v i hi
      exact (mul_le_mul_of_nonneg_left s (nn i (sw hi))).trans
        (single_le_sum (f := fun j => μ i * w.H R j i) (fun j _ => z _ (sw hi) j) hj)
    _ ≤ ∑ i ∈ W, ∑ j ∈ E, μ i * w.H R j i :=
      sum_le_sum_of_subset_of_nonneg sw (fun i hi _ => sum_nonneg fun j _ => z i hi j)
    _ ≤ _ := by
      rw [sum_comm]
      have l := sum_le_card_nsmul E (fun j => ∑ i ∈ W, μ i * w.H R j i) t
        (fun j hj => cheap j (e hj))
      rw [nsmul_eq_mul] at l
      exact l.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k) c.pos.le)

lemma direct (sub : S ⊆ A) (no : ∀ j ∈ S, w.H R j y ≤ t)
    (ne : R.Nonempty) (tiny : (m:ℝ)*t ≤ h/2) :
    1/2 ≤ ∑ i ∈ R, w.F (R ∪ S) i y := by
  have dis : Disjoint R S := disjoint_left.mpr fun i hi m => c.off _ (sub m) hi
  have n := ne.mono (subset_union_left (s₂ := S))
  have v := c.charge sub subset_union_right (fun i => w.F (R ∪ S) i y)
    (fun _ hi => w.F_nn hi y) (fun j hj => by
      rw [w.expansion n (w.H R j) (fun i hi => w.Hhar
        (fun e => hi (mem_union_left S e)) (by rintro rfl; exact hi (mem_union_right R hj)))]
      exact no j hj)
  have g := w.F_sum n y
  rw [sum_union dis] at g
  have p := c.pos.trans_le c.th
  nlinarith

lemma crossing (sub : S ⊆ A) (ne : R.Nonempty) (tiny : (m:ℝ)*t ≤ h/2)
    (lo : ∀ i, a ≤ w.q i) (edge : ∀ i ∈ S, ∃ y ∈ A, w.edge i y ∧ ∀ j ∈ S, c.rank j < c.rank y) :
    (S.card:ℝ) * (a/6) ≤ R.card := by
  let W := R ∪ S
  have sw : S ⊆ W := subset_union_right
  have rw' : R ⊆ W := subset_union_left
  have v (i) (hi : i ∈ S) : 1/6 ≤ ∑ j ∈ R, w.K W j i := by
    obtain ⟨y,hy,e,top⟩ := edge i hi
    have q := c.direct (y := y) sub (fun j hj =>
      (c.back y hy j (sub hj) (by rintro rfl; exact (top _ hj).false) (top _ hj).le).le)
      ne tiny
    let u := fun x => ∑ j ∈ R, w.F W j x
    have l : 1/2 ≤ u y := q
    have d (x) : 0 ≤ u x := sum_nonneg fun j hj => w.F_nn (rw' hj) x
    change 1/6 ≤ ∑ j ∈ R, w.av (w.F W j) i
    rw [← w.av_sum]
    change 1/6 ≤ w.av u i
    unfold av
    rcases e with e|e|e <;> rw [e] <;> linarith [d (w.f i),d (w.g i),d (w.h i)]
  calc
    _ = ∑ _i ∈ S, a/6 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ j ∈ R, w.q i * w.K W j i := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sum,div_eq_mul_one_div]
      exact mul_le_mul (lo i) (v i hi) (by norm_num) (w.qp i).le
    _ ≤ ∑ i ∈ W, ∑ j ∈ R, w.q i * w.K W j i :=
      sum_le_sum_of_subset_of_nonneg sw (fun i _ _ =>
        sum_nonneg fun j hj => mul_nonneg (w.qp i).le (w.K_nn (rw' hj) i))
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ R, (1:ℝ) := sum_le_sum fun j hj =>
          (w.balance (ne.mono rw') (rw' hj)).le.trans (w.qu j)
        _ = _ := by simp

end Chart
end
end Green27.Term.Walk
