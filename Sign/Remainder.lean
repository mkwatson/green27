module
public import Sign.Extend
import all Beat.SingleRoot

@[expose] public section
namespace Green27.Sign
open Beat Finset Extremal Half Referee Real Filter
open scoped Classical Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}

/-- Keep the surplus from the alphabet size. Only the collision partners
of letters meeting the disjoint supports need to be charged. -/
lemma credit {k : ℕ} (full : cube S 3 = univ)
    (few : ∀ x ∈ S, (partners S x).card ≤ k) (A : Finset (ZMod p)) :
    T p^2/2 + T p/2 + ((S.card:ℝ)-T p)*(T p-240000*k) ≤
      (A.card:ℝ)+(missing S A).card := by
  obtain ⟨M, sub, clear, Q, cov, saved⟩ := match_clashes S ∅ 0
  have pos : 0 < log 3 := log_pos (by norm_num)
  have low := Green27.log_mono cov
  rw [full, card_univ, ZMod.card, mul_zero, zero_smul, add_zero] at low
  have eq : T p * log 3 = log p := div_mul_cancel₀ _ pos.ne'
  have ge : T p ≤ S.card := by
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [eq, low, saved, Nat.cast_nonneg (α := ℝ) M.card]
  have bound : (M.card : ℝ) ≤ 120000*((S.card : ℝ) - T p) := by
    have up := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith only [low, saved, eq, mul_le_mul_of_nonneg_left up (sub_nonneg.mpr ge)]
  have count := Green27.Beat.remaining_pairs clear (fun x hx => few x (sub hx)) A
  have even : 2 ∣ (S.card+1)*S.card := by
    rcases (show 2 ∣ S.card ∨ 2 ∣ S.card+1 by omega) with e|e
    · exact dvd_mul_of_dvd_right e _
    exact dvd_mul_of_dvd_left e _
  have count' : (S.card+1)*S.card ≤
      2*(A.card+(missing S A).card+2*(M.card*k)) := by
    have twice := Nat.mul_le_mul_left 2 count
    rwa [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' even] at twice
  have u := Nat.cast_le (α := ℝ) |>.mpr count'
  push_cast at u
  nlinarith only [u, mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) k),
    sq_nonneg ((S.card : ℝ)-T p), ge]

variable {A C E : Finset (ZMod p)} {a : ℕ}

lemma Frame.partner (H : Frame A S C E a) (u : ZMod p)
    (x : ZMod p) (hx : x ∈ translate S u) :
    (partners (translate S u) x).card ≤ a := by
  apply le_trans _ ((card_image_le (s := S \ C) (f := fun z => z-u)).trans H.rare)
  apply card_le_card
  intro y hy
  obtain ⟨m,q,mq,e,n⟩ := mem_filter.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,?_⟩,rfl⟩
  intro jc
  induction q using Sym2.inductionOn with
  | _ r s =>
    obtain ⟨hr,hs⟩ := mk_mem_sym2_iff.mp mq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
    change v-u+(w-u)=i-u+(j-u) at e
    rcases H.sid jc hi hv hw (by linear_combination -e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact n (Sym2.eq_swap ..)
    exact n rfl

lemma Frame.credit (H : Frame A S C E a) (hp : 3 < p) :
    T p^2/2 + T p/2 + ((S.card:ℝ)-T p)*(T p-240000*a) ≤
      (A.card:ℝ)+1322*a := by
  have sz : 2 ≤ S.card := by have := H.ne; have := H.big; have := card_le_card H.sub; omega
  obtain ⟨u,full⟩ := (H.root hp).full sz
  have low := Sign.credit full (H.partner u) (translate A (u+u))
  have val : (translate S u).card = S.card :=
    card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)
  rw [val] at low
  have b : (missing (translate S u) (translate A (u+u))).card ≤ 1322*a :=
    (pullback S A u).trans ((H.omitted_le (triple_inj hp)).trans (by have := H.ne; omega))
  apply low.trans
  exact add_le_add (Nat.cast_le.mpr card_image_le) (by exact_mod_cast b)

end
end Green27.Sign
