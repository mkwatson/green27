module
public import Density.Local

@[expose] public section
/-!
# Ordering a small ball by high hitting probabilities
-/
namespace Green27.Term
open Finset
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {V : Type} {A B R : Finset V} {x y z : V} {L : V → V → Prop}

/-- Reachability inside a specified set. -/
def route (A : Finset V) (L : V → V → Prop) (x y : V) (n : ℕ) :=
  ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ (∀ j ≤ n, f j ∈ A) ∧ ∀ j < n, L (f j) (f (j+1))

def via (A : Finset V) (L : V → V → Prop) (x y : V) := ∃ n, route A L x y n

lemma here (h : x ∈ A) (L : V → V → Prop) : via A L x x :=
  ⟨0,fun _ => x,rfl,rfl,fun _ _ => h,by simp⟩

lemma via.ends (p : via A L x y) : x ∈ A ∧ y ∈ A := by
  obtain ⟨n,f,rfl,rfl,m,_⟩ := p
  exact ⟨m 0 (by omega),m n le_rfl⟩

lemma via.more (p : via A L x y) (e : L y z) (m : z ∈ A) : via A L x z := by
  obtain ⟨n,f,rfl,rfl,u,v⟩ := p
  refine ⟨n+1,fun i => if i ≤ n then f i else z,by simp,by simp,?_,?_⟩
  · intro j _
    dsimp only
    split
    · exact u _ (by assumption)
    exact m
  intro i hi
  by_cases b : i = n
  · subst i; simpa
  simpa [show i ≤ n by omega,show i+1 ≤ n by omega] using v i (by omega)

lemma via.join (p : via A L x y) (q : via A L y z) : via A L x z := by
  obtain ⟨n,f,rfl,rfl,m,r⟩ := q
  suffices ∀ j ≤ n, via A L x (f j) from this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => p
  | succ j ih => exact fun l => (ih (by omega)).more (r j l) (m _ l)

lemma via.map {L' : V → V → Prop} (p : via A L x y) (s : A ⊆ B)
    (h : ∀ i ∈ A, ∀ j ∈ A, L i j → L' i j) : via B L' x y := by
  obtain ⟨n,f,rfl,rfl,m,r⟩ := p
  exact ⟨n,f,rfl,rfl,fun j l => s (m j l),fun j l =>
    h _ (m _ l.le) _ (m _ l) (r _ l)⟩

lemma shorten {n : ℕ} {f : ℕ → V} (m : ∀ j ≤ n, f j ∈ A)
    (r : ∀ j < n, L (f j) (f (j+1))) {i j : ℕ} (ij : i+1 < j) (jn : j ≤ n)
    (e : L (f i) (f j)) : ∃ k < n, route A L (f 0) (f n) k := by
  refine ⟨n-j+i+1,by omega,fun a => if a ≤ i then f a else f (a+j-(i+1)),
    by simp,?_,?_,?_⟩
  · dsimp only
    rw [ite_eq_right (by omega),show n-j+i+1+j-(i+1) = n by omega]
  · intro a ha
    dsimp only
    split <;> exact m _ (by omega)
  intro a ha
  by_cases ai : a < i
  · simpa [ai.le,show a+1 ≤ i by omega] using r a (by omega)
  by_cases eq : a = i
  · subst a; simpa using e
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show a+1+j-(i+1)=a+j-(i+1)+1 by omega]
  exact r _ (by omega)

namespace Walk
variable [Fintype V] [DecidableEq V] (w : Walk V) {t h : ℝ} {m : ℕ}

lemma chain_hit {f : ℕ → V} {n : ℕ} (ok : ∀ j ≤ n, f j ∉ R)
    (ht : 0 < t) (r : ∀ j < n, t ≤ w.H R (f (j+1)) (f j)) (i j : ℕ)
    (ij : i ≤ j) (jn : j ≤ n) : t^(j-i) ≤ w.H R (f j) (f i) := by
  induction j,ij using Nat.le_induction with
  | base => simp [w.Hself]
  | succ j ij ih =>
    rw [Nat.succ_sub ij,pow_succ]
    exact (mul_le_mul (ih (by omega)) (r j jn) ht.le (w.Hnn _ _)).trans
      (w.hit_mul (ok j (by omega)) _ _)

def sparse (A R : Finset V) (h : ℝ) (m : ℕ) :=
  ∀ S ⊆ A, S.card = m → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ h ≤ w.H R y x

lemma shorten_hit (off : ∀ x ∈ A, x ∉ R) (thin : w.sparse A R h m)
    (ht : 0 < t) (th : t ≤ h) (hu : h ≤ 1)
    (low : ∀ i ∈ A, w.ret R i < t^(2*m)*t)
    (p : via A (fun i j => t ≤ w.H R j i) x y) : t^(2*m) ≤ w.H R y x := by
  let L := fun i j => t ≤ w.H R j i
  obtain ⟨n,⟨f,hx,hy,a,r⟩,mn⟩ : ∃ n, route A L x y n ∧ ∀ k < n, ¬ route A L x y k :=
    ⟨Nat.find p, Nat.find_spec p, fun _ h => Nat.find_min p h⟩
  subst x y
  change ∀ j < n, t ≤ w.H R (f (j+1)) (f j) at r
  change ∀ j ≤ n, f j ∈ A at a
  have ge (i j : ℕ) (s : i ≤ j) (l : j ≤ n) (k : j ≤ 2*m) :
      t^(2*m) ≤ w.H R (f j) (f i) :=
    (pow_le_pow_of_le_one ht.le (th.trans hu) (show j-i ≤ 2*m by omega)).trans
      (w.chain_hit (fun i l => off _ (a i l)) ht r i j s l)
  by_cases u : n ≤ 2*m
  · exact ge _ _ (Nat.zero_le _) le_rfl u
  have no (i j : ℕ) (ij : i < j) (jm : j < m) : ¬ L (f (2*i)) (f (2*j)) := by
    intro e
    obtain ⟨k,lt,r'⟩ := shorten (L := L) a r (i := 2*i) (j := 2*j) (by omega)
      (by omega) e
    exact mn k lt r'
  have inj : Set.InjOn (fun i => f (2*i)) (range m : Set ℕ) := by
    intro i hi j hj eq
    dsimp only at eq
    have v : L (f (2*i)) (f (2*j)) := by unfold L; rw [eq,w.Hself]; exact th.trans hu
    have b : L (f (2*j)) (f (2*i)) := by unfold L; rw [eq,w.Hself]; exact th.trans hu
    exact le_antisymm (le_of_not_gt (fun e => no j i e (mem_range.mp hi) b))
      (le_of_not_gt (fun e => no i j e (mem_range.mp hj) v))
  have sub : (range m).image (fun i => f (2*i)) ⊆ A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact a _ (by have := mem_range.mp hi; omega)
  obtain ⟨b,hb,c,hc,ne,h⟩ := thin _ sub (by rw [card_image_iff.mpr inj,card_range])
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  rw [mem_range] at hi hj
  rcases le_or_gt j i with s|s
  · have l := ge (2*j) (2*i) (by omega) (by omega) (by omega)
    have v := w.hit_ret (off _ (a (2*j) (by omega))) (off _ (a (2*i) (by omega))) ne.symm
    exact ((low _ (a (2*j) (by omega))).not_ge
      ((mul_le_mul l (th.trans h) ht.le (w.Hnn _ _)).trans v)).elim
  exact (no i j s hj (th.trans h)).elim

/-- A rank may have ties between unrelated vertices. -/
structure Chart (A R : Finset V) (h t b : ℝ) (m : ℕ) where
  rank : V → ℕ
  off : ∀ x ∈ A, x ∉ R
  thin : w.sparse A R h m
  th : t ≤ h
  hu : h ≤ 1
  pos : 0 < t
  back : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → rank y ≤ rank x → w.H R y x < t
  self : ∀ x ∈ A, w.ret R x < t
  inc : ∀ x ∈ A, ∀ y ∈ A, w.edge x y → rank x < rank y
  along : ∀ x y, via A w.edge x y → b ≤ w.H R y x

theorem chart (off : ∀ x ∈ A, x ∉ R) (thin : w.sparse A R h m)
    (ht : 0 < t) (th : t ≤ h) (hu : h ≤ 1/3)
    (low : ∀ i ∈ A, w.ret R i < t^(2*m)*t) :
    Nonempty (w.Chart A R h t (h^(2*m)) m) := by
  let L := fun i j => t ≤ w.H R j i
  let P := fun j => A.filter (fun i => via A L i j)
  let k := fun j => (P j).card
  have low' (i) (hi : i ∈ A) : w.ret R i < t :=
    (low i hi).trans_le (mul_le_of_le_one_left ht.le
      (pow_le_one₀ ht.le (by linarith)))
  have inc (i) (hi : i ∈ A) (j) (hj : j ∈ A) (n : i ≠ j) (v : L i j) : k i < k j := by
    apply card_lt_card
    refine ⟨fun x hx => ?_,fun bad => ?_⟩
    · obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,b.more v hj⟩
    have p := (mem_filter.mp (bad (mem_filter.mpr ⟨hj,here hj L⟩))).2
    have a := w.shorten_hit off thin ht th (by linarith) low p
    exact (low j hj).not_ge
      ((mul_le_mul a v ht.le (w.Hnn _ _)).trans (w.hit_ret (off j hj) (off i hi) n.symm))
  refine ⟨k,off,thin,th,by linarith,ht,fun i hi j hj n r => lt_of_not_ge
    (fun e => r.not_gt (inc i hi j hj n e)),low',?_,?_⟩
  · intro i hi j hj e
    apply inc i hi j hj
    · rintro rfl; linarith [w.ret_loop e R,low' i hi]
    exact th.trans (hu.trans (w.hit_edge e (off _ hi)))
  intro i j p
  apply w.shorten_hit off thin (ht.trans_le th) le_rfl (by linarith)
  · intro z hz
    exact (low z hz).trans_le (mul_le_mul (pow_le_pow_left₀ ht.le th _) th ht.le
      (by have := ht.trans_le th; positivity))
  exact p.map Subset.rfl (fun x hx _ _ e => hu.trans (w.hit_edge e (off _ hx)))

end Walk
end
end Green27.Term
