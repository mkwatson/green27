module
public import Sign.Lost
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {G : Type*} [CommRing G] [DecidableEq G]
  {A W P C E : Finset G} {a : ℕ} {e c d u v x y z t : G}

def omitted (W A : Finset G) := (W+W).filter fun z =>
  z ∉ A ∧ ∃ x ∈ W, ∃ y ∈ W, x+y=z ∧ solo W x y

lemma Frame.omitted_le (H : Frame A W C E a) (inj : Function.Injective (triple : G → G)) :
    (omitted W A).card ≤ 1320*a+2 := by
  let Y := (omitted W A).filter (lost W A)
  have count := H.off_count inj Y (fun _ hz => (mem_filter.mp hz).2)
  have big (z) (hz : z ∈ omitted W A \ Y) : C.card ≤ (reach W C z).card+63*a := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    obtain ⟨_,na,x,hx,y,hy,rfl,un⟩ := mem_filter.mp m
    by_cases d : x=y
    · subst y
      have := H.double inj hx un na
      have := remove C (reach W C (x+x))
      omega
    exact (n (mem_filter.mpr ⟨m,na,x,hx,y,hy,d,rfl,un⟩)).elim
  have few : (omitted W A \ Y).card ≤ 1 := by
    apply atMost
    intro z hz t ht
    by_contra n
    have := H.reach_pair inj n
    have := big _ hz
    have := big _ ht
    have := H.rare
    have := H.ne
    have := H.big
    have := remove W C
    omega
  have := remove (omitted W A) Y
  omega

def translate (W : Finset G) (a : G) := W.image fun x => x-a

lemma pullback (W A : Finset G) (u : G) :
    (missing (translate W u) (translate A (u+u))).card ≤ (omitted W A).card := by
  apply le_trans _ (card_image_le (s := omitted W A) (f := fun z => z-(u+u)))
  apply card_le_card
  intro z hz
  obtain ⟨m,n,k⟩ := mem_filter.mp hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp m
  induction q using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have f : i+j-(u+u) = value s(i-u,j-u) := by
      change i+j-(u+u)=i-u+(j-u)
      abel
    refine mem_image.mpr ⟨i+j, mem_filter.mpr ⟨add_mem_add hi hj,
      fun h => n (mem_image.mpr ⟨_,h,f⟩),i,hi,j,hj,rfl,?_⟩,f⟩
    intro r hr t ht e
    have m : s(r-u,t-u) ∈ (translate W u).sym2 :=
      mk_mem_sym2_iff.mpr ⟨mem_image_of_mem _ hr,mem_image_of_mem _ ht⟩
    have eq := k _ hq _ m rfl (by
      change r-u+(t-u)=i-u+(j-u); linear_combination -e)
    simpa only [Sym2.eq_iff,sub_left_inj] using eq

variable {p : ℕ} [Fact p.Prime]

def Root (W : Finset (ZMod p)) := ∃ r, ∀ x ∈ W, x ≠ r → Good (insert r W) x

lemma Root.full {S : Finset (ZMod p)} (h : Root S) (two : 2 ≤ S.card) :
    ∃ u, cube (translate S u) 3 = univ := by
  obtain ⟨r,moves⟩ := h
  have ne : (S.erase r).Nonempty := by
    by_cases h : r ∈ S
    · rw [← card_pos, card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; exact card_pos.mp (by omega)
  have step : ∀ x ∈ S.erase r, Good (insert r (S.erase r)) x := by
    intro x hx
    obtain ⟨neq,mem⟩ := mem_erase.mp hx
    have e : insert r (S.erase r) = insert r S := by
      by_cases h : r ∈ S
      · rw [insert_erase h, insert_eq_of_mem h]
      rw [erase_eq_of_notMem h]
    rw [e]
    exact moves x mem neq
  obtain ⟨u,full⟩ := translated_cube ne (notMem_erase _ _) step
  have sub : (S.erase r).erase u ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨u,eq_univ_of_forall fun z => ?_⟩
  apply cube_mono (image_mono (fun i => i-u) sub) (by decide)
  rw [full]
  exact mem_univ _

lemma Root.lower {S : Finset (ZMod p)} (h : Root S) (two : 2 ≤ S.card)
    (big : 2^144 ≤ Nat.log 3 p)
    (sz : S.card ≤ Nat.log 3 p + Nat.log 3 p / 2^144) (A : Finset (ZMod p)) :
    T p ^ 2 / 2 + T p / 2 ≤ (A.card : ℝ) + (omitted S A).card := by
  obtain ⟨u,full⟩ := h.full two
  have k := Savings.full_linear full big (card_image_le.trans sz) (translate A (u+u))
  exact k.trans (add_le_add (Nat.cast_le.mpr card_image_le) (Nat.cast_le.mpr (pullback S A u)))

end
end Green27.Sign
