module
public import Sign.Scale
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

lemma move_ok (h : NoUniqueSums A) (t : G) : NoUniqueSums (A.image fun x => x-t) := by
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨i,hi,j,hj,e,ne⟩ := h x hx y hy
  exact ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,by linear_combination e,
    by simpa only [sub_left_inj] using ne⟩

lemma move_close (A X : Finset G) (t : G) :
    distance (A.image fun x => x-t) (X+X) ≤ distance A (Lift.square X t) := by
  have s : (A.image fun x => x-t) \ (X+X) ⊆ (A \ Lift.square X t).image (fun x => x-t) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,?_⟩,rfl⟩
    intro l
    obtain ⟨i,hi,rfl⟩ := mem_image.mp l
    rw [add_sub_cancel_right] at n
    exact n hi
  have r : (X+X) \ (A.image fun x => x-t) ⊆ (Lift.square X t \ A).image (fun x => x-t) := by
    intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    refine mem_image.mpr ⟨z+t,mem_sdiff.mpr ⟨mem_image_of_mem _ m,?_⟩,add_sub_cancel_right _ _⟩
    exact fun h => n (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
  exact Nat.add_le_add ((card_le_card s).trans card_image_le) ((card_le_card r).trans card_image_le)

variable {p n k b : ℕ} {δ : ℝ}

lemma log_sandwich (hp : p.Prime) :
    (Nat.log 3 p:ℝ) ≤ T p ∧ T p < (Nat.log 3 p:ℝ)+1 := by
  refine ⟨Beat.log_le _,?_⟩
  have t := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
  have r := log_lt_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_lt.mpr t)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow,Nat.cast_succ] at r
  exact (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<3))).mpr r

lemma allowance (hp : p.Prime) (eq : n = Nat.log 3 p)
    (large : 8*2^k ≤ n) (be : b = n/2^k)
    (hd : 0 < δ) (acc : 100000*δ*(2:ℝ)^k*2^k ≤ 1) :
    8 ≤ b ∧ 4000*δ*T p ≤ b ∧ 2080*δ*T p^2 ≤ (b:ℝ)*b := by
  have dn : 0 < 2^k := by positivity
  have b8 : 8 ≤ b := be.symm ▸ (Nat.le_div_iff_mul_le dn).mpr large
  obtain ⟨t,up⟩ := log_sandwich hp
  rw [← eq] at t up
  have u : (n:ℝ)+1 ≤ (2:ℝ)^k * (b+1:ℝ) := by
    exact_mod_cast (show n+1 ≤ 2^k*(b+1) by rw [be]; exact Nat.lt_mul_div_succ n dn)
  have b' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h : T p ≤ 2*(2:ℝ)^k*b := by
    nlinarith only [up,u,mul_le_mul_of_nonneg_left b' (show (0:ℝ) ≤ 2^k by positivity)]
  have h2 := pow_le_pow_left₀ (show 0 ≤ T p from (Nat.cast_nonneg _).trans t) h 2
  have z : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have acc' : 100000*δ*(2:ℝ)^k ≤ 1 :=
    le_trans (le_mul_of_one_le_right (by positivity) z) acc
  refine ⟨b8,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right acc' (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left h hd.le,Nat.cast_nonneg (α := ℝ) b]
  nlinarith only [mul_le_mul_of_nonneg_right acc (sq_nonneg (b:ℝ)),
    mul_le_mul_of_nonneg_left h2 hd.le,sq_nonneg (b:ℝ)]

lemma precision (hp : p.Prime) (eq : n = Nat.log 3 p)
    (large : 8*2^k ≤ n) (hd : 0 < δ) (acc : 100000*δ*(2:ℝ)^k*2^k ≤ 1)
    {X F : Finset (ZMod p)} {t : ZMod p}
    (xl : (1 - 520 * δ) * T p ≤ X.card) (xu : (X.card : ℝ) ≤ (1 + 3 * δ) * T p)
    (err : (distance F (Lift.square X t) : ℝ) ≤ 2080 * δ * T p ^ 2)
    (loss : (1 - 527 * δ) * log p ≤ log (cube X 3).card) :
    n ≤ X.card + n/2^k ∧ X.card ≤ n + n/2^k ∧
    distance (F.image fun x => x-t) (X+X) ≤ (n/2^k)*(n/2^k) ∧
    X.card * log 3 - log (cube X 3).card ≤ (n/2^k : ℕ) := by
  let b := n/2^k
  obtain ⟨lo,c,d⟩ := allowance hp eq large (show b=n/2^k from rfl) hd acc
  have bs : (8:ℝ) ≤ b := by exact_mod_cast lo
  obtain ⟨h,g⟩ := log_sandwich hp
  rw [← eq] at h g
  have pos : 0 ≤ T p := (Nat.cast_nonneg _).trans h
  have m : 0 ≤ δ*T p := mul_nonneg hd.le pos
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ X.card+(b:ℝ) by nlinarith only [h,xl,c,m])
  · exact_mod_cast (show (X.card:ℝ) ≤ n+(b:ℝ) by nlinarith only [g,xu,c,bs,m])
  · exact (move_close F X t).trans (by exact_mod_cast err.trans d)
  have l3 : (0:ℝ) < log 3 := log_pos (by norm_num)
  have u3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  have e : T p * log 3 = log p := div_mul_cancel₀ _ l3.ne'
  rw [← e] at loss
  change _ ≤ (b:ℝ)
  nlinarith only [loss,mul_le_mul_of_nonneg_right xu l3.le,
    mul_le_mul_of_nonneg_left u3 m,c,m]

end
end Green27.Sign
