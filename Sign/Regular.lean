module
public import Beat

@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {W P C : Finset G} {a : ℕ}

/-- Count occurrences, retaining multiplicity. -/
def occ (x : G) : List G → ℕ
  | [] => 0
  | y :: l => (if x = y then 1 else 0) + occ x l

def Regular (W P : Finset G) (c : G) : Prop :=
  ∀ l r : List G, (l.length + r.length ≤ 8 ∨ (l.toFinset ∪ r.toFinset).card ≤ 8) →
    (∀ x ∈ l, x ∈ W) → (∀ x ∈ r, x ∈ W) →
    (∀ x, occ x l ≤ 2) → (∀ x, occ x r ≤ 2) →
    Cost P 256 (l.sum - r.sum) → occ c l = occ c r

def Sparse (W : Finset G) (a b : ℕ) : Prop :=
  ∀ P : Finset G, P.card ≤ b →
    ∃ X : Finset G, X.card ≤ a ∧ ∀ c ∈ W, c ∉ X → Regular W P c

lemma Regular.mono {V Q : Finset G} {x : G} (h : Regular W P x)
    (s : V ⊆ W) (t : Q ⊆ P) : Regular V Q x :=
  fun l r a b c d e f => h l r a (fun _ h => s (b _ h)) (fun _ h => s (c _ h))
    d e (f.up t le_rfl)

lemma reg0 {x : G} (h : Regular W P x) : Regular W ∅ x := h.mono Subset.rfl (empty_subset _)

private lemma read_occ (S : Finset G) (l : List G) (h : ∀ x ∈ l, x ∈ S) :
    valOn S (fun x => occ x l) = l.sum := by
  induction l with
  | nil => simp [valOn, occ]
  | cons y l ih =>
    have s := h y (by simp)
    specialize ih (fun x hx => h x (by simp [hx]))
    simp only [valOn, occ, add_smul, sum_add_distrib, ite_smul, one_smul, zero_smul,
      sum_ite_eq', ite_eq_left s, List.sum_cons] at ih ⊢
    rw [ih]

lemma regular_of_active {X : Finset G}
    (h : ∀ V ⊆ W, V.card ≤ 8 → Active V P 256 → V ⊆ X) {c : G} (nc : c ∉ X) :
    Regular W P c := by
  intro l r small lw rw' cl cr cost
  let S := l.toFinset ∪ r.toFinset
  let V := S.filter fun x => occ x l ≠ occ x r
  have sw : S ⊆ W := union_subset (fun _ h => lw _ (List.mem_toFinset.mp h))
    (fun _ h => rw' _ (List.mem_toFinset.mp h))
  have vs : V ⊆ S := filter_subset _ _
  have bound : V.card ≤ 8 := by
    apply (card_le_card vs).trans
    rcases small with h|h
    · exact (card_union_le _ _).trans ((Nat.add_le_add l.toFinset_card_le r.toFinset_card_le).trans h)
    exact h
  have read : valOn V (fun x => occ x l) - valOn V (fun x => occ x r) = l.sum-r.sum := by
    rw [← read_occ S l (fun x hx => mem_union_left _ (List.mem_toFinset.mpr hx)),
      ← read_occ S r (fun x hx => mem_union_right _ (List.mem_toFinset.mpr hx))]
    unfold valOn
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_subset vs
    intro x hx n
    dsimp only
    rw [show occ x l = occ x r from Classical.byContradiction fun ne => n (mem_filter.mpr ⟨hx,ne⟩), sub_self]
  have v := h V (vs.trans sw) bound ⟨_, _, fun x _ => Nat.lt_succ_of_le (cl x),
    fun x _ => Nat.lt_succ_of_le (cr x), fun _ hx => (mem_filter.mp hx).2, read.symm ▸ cost⟩
  have zero (l : List G) (h : c ∉ l) : occ c l = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.mem_cons, not_or] at h
      simp [occ,h.1,ih h.2]
  by_contra ne
  have m : c ∈ S := by
    by_contra ht
    simp only [S, mem_union, List.mem_toFinset, not_or] at ht
    exact ne ((zero l ht.1).trans (zero r ht.2).symm)
  exact nc (v (mem_filter.mpr ⟨m,ne⟩))

/-- An integer version with a threshold independent of the ambient group. -/
lemma sparse_param (M : ℕ) (posM : M ≠ 0) :
    ∃ k : ℕ, 10 ≤ k ∧ M ≤ k ∧ ∀ (H : Type) [AddCommGroup H] [DecidableEq H]
      (n : ℕ) (V : Finset H), 2^k ≤ n → V.card ≤ 2*n →
      V.card * log 3 - log (cube V 3).card ≤ 4*((n:ℝ)/2^k) → Sparse V (n/M) (n/2^k) := by
  obtain ⟨k,hk,hm,cap⟩ := ((eventually_ge_atTop 10).and
    ((eventually_ge_atTop M).and (Dyadic.exponential 1000000 9))).exists
  refine ⟨k,hk,hm,?_⟩
  intro H _ _ n V big size loss P small
  let b := n / 2^k
  have bound : b * 2^k ≤ n := Nat.div_mul_le_self _ _
  have pos : 1 ≤ b := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).mpr (by simpa)
  have next : n ≤ 2^k*(b+1) := (Nat.lt_mul_div_succ n (by positivity : 0 < 2^k)).le
  have up : (n:ℝ) / 2^k ≤ (b:ℝ) + 1 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast next
  obtain ⟨X,_,ct,loc⟩ := Savings.sparse (a := b) (W := V) (P := P) (r := 256)
    (d := 8) hk (by decide) le_rfl (by omega) (by omega) (loss.trans (by linarith only [up]))
  refine ⟨X, ?_, fun _ _ => regular_of_active loc⟩
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero posM)).mpr
  rw [mul_comm]
  have cheap : 2*M*(1000000*k)^8 ≤ 2^k := by
    apply le_trans _ cap
    rw [pow_succ (1000000*k) 8, mul_comm ((1000000*k)^8)]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    M*X.card ≤ M*Savings.q b k 8 := Nat.mul_le_mul_left _ (by omega)
    _ ≤ M*(2*b*(1000000*k)^8) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = b*(2*M*(1000000*k)^8) := by ring
    _ ≤ n := (Nat.mul_le_mul_left b cheap).trans bound

lemma stamp {x : G} (hx : x ∈ P) : Cost P 256 x := (Half.unit hx).up Subset.rfl

lemma plain {u v : G} (e : u=v) : Cost P 256 (u-v) := by rw [e,sub_self]; exact Cost.zero _ _

lemma pair {c d u v : G} (h : Regular W P c)
    (hc : c ∈ W) (hd : d ∈ W) (hu : u ∈ W) (hv : v ∈ W) (e : c+d=u+v) :
    c=u ∧ d=v ∨ c=v ∧ d=u := by
  have k := h [c,d] [u,v] (.inl (by simp)) (by simp [hc,hd]) (by simp [hu,hv])
    (by intro i; simp [occ]; split_ifs <;> decide) (by intro i; simp [occ]; split_ifs <;> decide)
    (plain (by simpa using e))
  simp [occ] at k
  by_cases a : c=u
  · exact .inl ⟨a, add_left_cancel (a ▸ e)⟩
  by_cases b : c=v
  · exact .inr ⟨b, add_left_cancel (show v+d=v+u by rw [← b, e, b, add_comm])⟩
  simp [a,b] at k

omit [AddCommGroup G] in
lemma cap2 (x y i : G) : occ i [x,y] ≤ 2 := by
  simp only [occ]; split_ifs <;> decide

omit [AddCommGroup G] in
lemma cap3 {x y z : G} (n : ¬(x=y ∧ y=z)) (i : G) : occ i [x,y,z] ≤ 2 := by
  simp only [occ]; split_ifs <;> first | decide | grind

omit [AddCommGroup G] in
lemma cap4 {x y z t : G} (n : x ≠ y) (m : z ≠ t) (i : G) : occ i [x,y,z,t] ≤ 2 := by
  simp only [occ]; split_ifs <;> first | decide | grind

lemma stampDiff {x y : G} (hx : x ∈ P) (hy : y ∈ P) : Cost P 256 (x-y) :=
  ((Half.unit hx).minus (Half.unit hy)).up Subset.rfl

end
end Green27.Sign
