module
public import Density.Intervals

@[expose] public section
namespace Green27.Term
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] [DecidableEq V]
variable {w : Walk V} {A R W S U : Finset V} {x y z : V} {m : ℕ} {h t b a r : ℝ}

lemma via.stays (p : via A w.edge x y) (rank : V → ℕ)
    (inc : ∀ x ∈ A, ∀ y ∈ A, w.edge x y → rank x < rank y) :
    x = y ∨ rank x < rank y := by
  obtain ⟨n,f,rfl,rfl,m,e⟩ := p
  suffices ∀ j ≤ n, f 0 = f j ∨ rank (f 0) < rank (f j) from this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => Or.inl rfl
  | succ j ih =>
    intro hj
    have v := inc _ (m j (by omega)) _ (m _ hj) (e j hj)
    rcases ih (by omega) with d|d
    · rw [d]; exact Or.inr v
    exact Or.inr (d.trans v)

lemma via.cross (p : via A w.edge x y) (rank : V → ℕ) {k : ℕ} (l : rank x < k)
    (h : k ≤ rank y) : ∃ i ∈ A, ∃ j ∈ A, w.edge i j ∧ rank i < k ∧ k ≤ rank j := by
  by_contra! bad
  obtain ⟨n,f,rfl,rfl,m,e⟩ := p
  have u (j) (s : j ≤ n) : rank (f j) < k := by
    induction j with
    | zero => exact l
    | succ j ih => exact bad _ (m j (by omega)) _ (m _ s) (e j s) (ih (by omega))
  exact (u n le_rfl).not_ge h

namespace Walk.Chart
variable (c : w.Chart A R h t b m)
include c

/-- Cut all paths within the chart which change boundary law by r. -/
theorem block (ne : R.Nonempty) (lo : ∀ x, a ≤ w.q x) (ha : 0 < a)
    (hr : 0 < r) (hb : 0 < b) (bu : b ≤ 1)
    (tiny : (m:ℝ)*t ≤ h*(b/4)) (small : t ≤ b/4) :
    ∃ B : Finset V, (B.card:ℝ) * ((a/6)*(a*(b/2*r^2))) ≤ 2*(R.card:ℝ)^3 ∧
      ∀ U ⊆ A, Disjoint U B → ∀ i j, via U w.edge i j → w.distR R i j < r := by
  let P := univ.filter (fun p : V × V => via A w.edge p.1 p.2 ∧ r ≤ w.distR R p.1 p.2)
  have ord (p) (hp : p ∈ P) : c.rank p.1 < c.rank p.2 := by
    obtain ⟨u,v⟩ := (mem_filter.mp hp).2
    rcases u.stays c.rank c.inc with d|d
    · rw [d,w.self] at v; linarith
    exact d
  obtain ⟨J,s,sep,meet⟩ := intervals c.rank P ord
  have ends (p) (hp : p ∈ J) := (mem_filter.mp (s hp)).2.1.ends
  let S := J.image Prod.fst
  let W := R ∪ (S ∪ J.image Prod.snd)
  have wa : ∀ i ∈ W, i ∉ R → i ∈ A := by
    intro i hi n
    rcases mem_union.mp ((mem_union.mp hi).resolve_left n) with k|k
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp k
      exact (ends p hp).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp k
    exact (ends p hp).2
  have eq : S.card = J.card := by
    apply card_image_iff.mpr
    intro p hp q hq e
    by_contra n
    have a' := ord p (s hp)
    have b' := ord q (s hq)
    rw [e] at a'
    exact (sep p hp q hq n).elim a'.not_ge (by rw [e]; exact b'.not_ge)
  have jump (x) (hx : x ∈ S) : b/2*r^2 ≤ w.jump R W x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := (mem_filter.mp (s hp)).2
    obtain ⟨a1,a2⟩ := ends p hp
    have k := ord p (s hp)
    apply c.expensive subset_union_left wa a1 a2
      (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp)))
      (by intro e; rw [e] at k; omega) (c.along _ _ u) _ hr tiny small
    intro i hi ai l d
    rcases d with d|rfl
    · rcases mem_union.mp ((mem_union.mp hi).resolve_left (c.off _ ai)) with e|e
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp e
        have n : p ≠ q := by rintro rfl; omega
        have := ord q (s hq)
        rcases sep p hp q hq n with h'|h' <;> omega
      obtain ⟨q,hq,rfl⟩ := mem_image.mp e
      have n : p ≠ q := by rintro rfl; omega
      have := ord q (s hq)
      rcases sep p hp q hq n with h'|h' <;> omega
    exact v
  have num := w.budget (R := R) (W := W) subset_union_left
    (subset_trans subset_union_left subset_union_right) lo (by positivity) jump
  rw [eq] at num
  let T (q : V × V) := A.filter fun i => c.rank i < c.rank q.2 ∧
    ∃ j ∈ A, w.edge i j ∧ c.rank q.2 ≤ c.rank j
  have cut (q) : ((T q).card:ℝ) * (a/6) ≤ R.card := by
    apply c.crossing (filter_subset _ _) ne _ lo
    · intro i hi
      obtain ⟨_,_,j,hj,e,l⟩ := mem_filter.mp hi
      exact ⟨j,hj,e,fun z hz => ((mem_filter.mp hz).2.1).trans_le l⟩
    have p := c.pos.trans_le c.th
    nlinarith
  refine ⟨J.biUnion T,?_,?_⟩
  · have j : ((J.biUnion T).card:ℝ) ≤ ∑ q ∈ J, ((T q).card:ℝ) := by
      exact_mod_cast card_biUnion_le (s := J) (t := T)
    have l := mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ a/6)
    rw [sum_mul] at l
    have t' := l.trans (sum_le_card_nsmul J (fun q => ((T q).card:ℝ)*(a/6)) R.card
      (fun q _ => cut q))
    rw [nsmul_eq_mul] at t'
    apply le_trans _ (show (R.card:ℝ) * (2*(R.card:ℝ)^2) = 2*(R.card:ℝ)^3 by ring).le
    linarith only [mul_le_mul_of_nonneg_right t' (by positivity : 0 ≤ a*(b/2*r^2)),
      mul_le_mul_of_nonneg_left num (Nat.cast_nonneg (α := ℝ) R.card)]
  intro U sub dis i j path
  by_contra! l
  have e : (i,j) ∈ P := mem_filter.mpr ⟨mem_univ _,path.map sub (by intros; assumption),l⟩
  obtain ⟨q,hq,u,v⟩ := meet _ e
  obtain ⟨x,hx,y,hy,g,p,k⟩ := path.cross c.rank u v
  exact disjoint_left.mp dis hx (mem_biUnion.mpr
    ⟨q,hq,mem_filter.mpr ⟨sub hx,p,y,sub hy,g,k⟩⟩)

end Walk.Chart
end
end Green27.Term
