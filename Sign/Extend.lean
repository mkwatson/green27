module
public import Sign.Inside
@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {p a : ℕ} [Fact p.Prime] {A W C E L : Finset (ZMod p)}
  {t i c r : ZMod p} {f : ZMod p → ZMod p}

def Anchor (A W E : Finset (ZMod p)) (r : ZMod p) :=
  r+r ∈ A ∧ (r ∈ W ∧ E=∅ ∨ r ∉ W ∧ r+r ∈ E) ∧
    ∀ x ∈ W, x ≠ r → Good (insert r W) x

lemma halfSum (hp : 3 < p) (x : ZMod p) : x/2+x/2=x := by
  have n : (2:ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  exact (two_mul _).symm.trans (mul_div_cancel₀ _ n)

omit [Fact p.Prime] in
lemma goodUp {X : Finset (ZMod p)} (sub : W ⊆ X) (q : Good W c) : Good X c := by
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := q
  exact ⟨_,sub hx,_,sub hy,_,sub hz,e⟩

namespace Frame
variable (H : Frame A W C E a)
include H

lemma anchor (hp : 3 < p) : ∃ r, Anchor A W E r := by
  rcases E.eq_empty_or_nonempty with e|⟨z,hz⟩
  · obtain ⟨r,m,n,h⟩ := H.inside hp e
    exact ⟨r,n,.inl ⟨m,e⟩,fun _ hx nx => goodUp (subset_insert _ _) (h _ hx nx)⟩
  let r := z/2
  have eq : r+r=z := halfSum hp _
  have inj := triple_inj hp
  obtain ⟨one,g⟩ := H.residual inj
  obtain ⟨za,out⟩ := mem_sdiff.mp (H.err ▸ hz : z ∈ A \ (W+W))
  have nr : r ∉ W := fun h => out (eq ▸ add_mem_add h h)
  have sp : spread W C a z := (g _ hz).trans (by omega)
  refine ⟨r,by rw [eq]; exact za,.inr ⟨nr,by rw [eq];exact hz⟩,?_⟩
  intro x hx nx
  by_cases q : Good W x
  · exact goodUp (subset_insert _ _) q
  have yes : x+x ∈ A := by
    by_contra no
    have d := H.double inj hx (uniqDouble q hx) no
    have n : z ≠ x+x := fun h => out (h.symm ▸ add_mem_add hx hx)
    have := H.reach_pair inj n
    have := remove C (reach W C z)
    have := remove C (reach W C (x+x))
    have := H.rare
    have := H.big
    have := H.ne
    have := remove W C
    unfold spread at sp
    omega
  have cover : Supplies W z x := by
    by_contra bad
    obtain ⟨J,f,k⟩ := H.records hp hx q yes
      (fun y hy => by rw [card_le_one.mp one _ hy _ hz]; exact bad)
    exact bad (H.fixed k sp)
  obtain ⟨v,hv,h⟩ := cover
  exact ⟨_,mem_insert_self _ _,_,mem_insert_self _ _,_,mem_insert_of_mem hv,
    by rw [eq,h],fun b => nx b.1.symm⟩

/-- Two midpoints close the root. When the extra point is present,
the two summands replacing its double both belong to the square. -/
lemma extension (hp : 3 < p) (h : Anchor A W E r) :
    ∃ S, insert r W ⊆ S ∧ Second.IsTernaryBalanced S ∧ S.card ≤ W.card+3 := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨u,hu,v,hv,eq,n⟩ := H.ok _ h1 _ h1
  have nu : u ≠ r+r := fun k => n (.inl ⟨k.symm,by linear_combination eq+k⟩)
  have nv : v ≠ r+r := fun k => n (.inr ⟨k.symm,by linear_combination eq+k⟩)
  have inside (z) (hz : z ∈ A) (nz : z ≠ r+r) : z ∈ W+W := by
    by_contra bad
    have m : z ∈ E := by rw [H.err]; exact mem_sdiff.mpr ⟨hz,bad⟩
    rcases h2 with ⟨_,e⟩|⟨_,hr⟩
    · rw [e] at m; contradiction
    exact nz (card_le_one.mp (H.residual (triple_inj hp)).1 _ m _ hr)
  let S := insert (u/2) (insert (v/2) (insert r W))
  have sub : insert r W ⊆ S := (subset_insert _ _).trans (subset_insert _ _)
  have ws := (subset_insert r W).trans sub
  have rs := sub (mem_insert_self _ _)
  have us : u/2 ∈ S := mem_insert_self _ _
  have vs : v/2 ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have diff (z : ZMod p) (nz : z ≠ r+r) : z/2 ≠ r := by
    intro e; exact nz ((halfSum hp z).symm.trans (by rw [e]))
  have mid (z) (hz : z ∈ A) (nz : z ≠ r+r) (sz : z/2 ∈ S) : Good S (z/2) := by
    by_cases m : z/2 ∈ W
    · exact goodUp sub (h3 _ m (diff _ nz))
    obtain ⟨x,hx,y,hy,e⟩ := mem_add.mp (inside _ hz nz)
    exact ⟨x,ws hx,y,ws hy,_,sz,by rw [halfSum hp,e],fun k => m (k.1 ▸ hx)⟩
  have rg : Good S r := by
    refine ⟨u/2,us,v/2,vs,r,rs,?_,fun h => diff _ nu h.1⟩
    have g := halfSum hp u
    have f := halfSum hp v
    have a2 : (2:ZMod p) ≠ 0 := by
      intro e; exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2<p)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e))
    apply mul_left_cancel₀ a2
    linear_combination eq-g-f
  refine ⟨S,sub,?_,?_⟩
  · intro x hx
    simp only [S,mem_insert] at hx
    rcases hx with rfl|rfl|rfl|m
    · exact mid _ hu nu us
    · exact mid _ hv nv vs
    · exact rg
    by_cases k : x=r
    · exact k.symm ▸ rg
    exact goodUp sub (h3 _ m k)
  unfold S
  have := card_insert_le (u/2) (insert (v/2) (insert r W))
  have := card_insert_le (v/2) (insert r W)
  have := card_insert_le r W
  omega

end Frame

end
end Green27.Sign
