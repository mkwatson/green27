module
public import Density.Net

@[expose] public section
/-!
# A uniformly bounded feedback set from large cofactors
-/
namespace Green27.Term.Walk
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

def cap (X c : ℝ) := ⌈X/c⌉₊

lemma fit {n : ℕ} {c x X : ℝ} (p : 0 < c) (h : (n:ℝ)*c ≤ x) (l : x ≤ X) :
    n ≤ cap X c := by
  exact_mod_cast ((le_div_iff₀ p).mpr (h.trans l)).trans (Nat.le_ceil (X/c))

theorem feedback {a : ℝ} (ha : 0 < a) (au : a ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (w : Walk V) (_o : V),
    (∀ x, a ≤ w.q x) → ∃ B : Finset V, B.Nonempty ∧ B.card ≤ N ∧ w.DAG B := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/a)
  have large := (div_lt_iff₀ ha).mp hm
  have one : 1 ≤ (m:ℝ) := by nlinarith
  have pm : 0 < (m:ℝ) := by linarith
  let h := a/(16*(m:ℝ)^2)
  have hp : 0 < h := by unfold h; positivity
  have e : 16*(m:ℝ)^2*h = a := by
    unfold h; exact mul_div_cancel₀ a (by positivity)
  have u : (m:ℝ)*h ≤ (m:ℝ)^2*h := by
    exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
  have hu : h ≤ 1/3 := by linarith [mul_le_mul_of_nonneg_right one hp.le]
  have loc : (m:ℝ)*(6*h+2*m*h) ≤ a/2 := by linarith
  let b := h^(2*m)
  have bp : 0 < b := by unfold b; positivity
  have bu : b ≤ 1 := pow_le_one₀ hp.le (by linarith)
  let t := h*(b/4)/(m+1:ℝ)
  have tp : 0 < t := by unfold t; positivity
  have te : ((m:ℝ)+1)*t = h*(b/4) := mul_div_cancel₀ _ (by positivity)
  have tiny : (m:ℝ)*t ≤ h*(b/4) := by linarith
  have th : t ≤ h := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) tp.le]
  have tb : t ≤ b/4 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) tp.le]
  let d := t^(2*m)*t
  have dp : 0 < d := by unfold d; positivity
  have dt : d ≤ t := mul_le_of_le_one_left tp.le (pow_le_one₀ tp.le (by linarith))
  let K := cap (1+a*d) (a*d)
  let J := cap (2*(K:ℝ)^2) (a*(1/3*h^2))
  let L := cap (2*(K:ℝ)^2+K) (a*(h^2/2))
  let M := cap (2*(K:ℝ)^3) ((a/6)*(a*(b/2*h^2)))
  refine ⟨K+J+L*M,?_⟩
  intro V _ _ w o lo
  obtain ⟨R,ne,k,low⟩ := w.boundaries o ha (lo o) dp
  have kr : R.card ≤ K := fit (by positivity) k le_rfl
  have lk : (R.card:ℝ) ≤ K := by exact_mod_cast kr
  have p (n : ℕ) : 2*(R.card:ℝ)^n ≤ 2*(K:ℝ)^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lk _) (by norm_num)
  obtain ⟨S,s,cover⟩ := w.net ne lo hp (by linarith)
    (fun i hi => by linarith [low i hi])
  have ls : S.card ≤ L := fit (by positivity) s (add_le_add (p 2) lk)
  obtain ⟨U,g,short⟩ := w.long lo hp R
  have ju : U.card ≤ J := fit (by positivity) g (p 2)
  have charts (z) : Nonempty (w.Chart (w.ball R z h) R h t b m) := by
    have off (i) (hi : i ∈ w.ball R z h) := (mem_filter.mp hi).2.1
    refine w.chart off ?_ tp th hu (fun i hi => low i (off i hi))
    intro A sub size
    apply w.pair ne ha hp (show 0 < 6*h by positivity) large loc lo
      (fun i hi => (low i hi).trans_le (dt.trans th)) size (fun i hi => off i (sub hi))
    intro i hi j hj
    linarith only [(mem_filter.mp (sub hi)).2.2,(mem_filter.mp (sub hj)).2.2,
      w.tri R i z j,w.sym R z j]
  choose B size cut using fun z => (charts z).some.block ne lo ha hp bp bu tiny tb
  have v (z) : (B z).card ≤ M := fit (by positivity) (size z) (p 3)
  have l : (S.biUnion B).card ≤ L*M := by
    refine card_biUnion_le.trans ?_
    have k' := sum_le_card_nsmul S (fun z => (B z).card) M (fun z _ => v z)
    rw [smul_eq_mul] at k'
    exact k'.trans (Nat.mul_le_mul_right _ ls)
  exact ⟨_,ne.mono (subset_union_left.trans subset_union_left),
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add kr ju)) l),
    w.cut_all cover short B charts cut⟩

end
end Green27.Term.Walk
