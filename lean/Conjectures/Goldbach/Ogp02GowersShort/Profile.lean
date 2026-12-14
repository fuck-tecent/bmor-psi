import Conjectures.Goldbach.Ogp02GowersShort.Energy

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def jump (N q i j : ℕ) : ZMod N := (q:ZMod N) * (j-i : ZMod N)

omit [NeZero N] in
theorem jump_inj {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ) :
    Set.InjOn (jump N q i) (range H) := by
  intro a ha b hb he
  have h₁ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hq).trans_le hN
  have h₂ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hq).trans_le hN
  unfold jump at he
  rw [mul_sub,mul_sub,sub_left_inj,← Nat.cast_mul,← Nat.cast_mul] at he
  have h₃ := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at h₃
  exact Nat.eq_of_mul_eq_mul_left hq h₃

theorem jump_extend {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ)
    (f : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 j ∈ range H, f (jump N q i j)) ≤ ((N:ℝ)/H) * 𝔼 y, f y := by
  have h : ∑ j ∈ range H, f (jump N q i j) ≤ ∑ y, f y := by
    rw [← sum_image (jump_inj hq hN i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_univ,ZMod.card]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  rw [div_mul_div_comm,mul_comm (N:ℝ) _,mul_div_mul_right _ _ hn.ne']

omit [NeZero N] in
theorem delta_comm (g : ZMod N → ℂ) (a b : ZMod N) :
    delta a (delta b g) = delta b (delta a g) := by
  funext x
  simp only [delta,star_mul',star_star]
  rw [add_right_comm x a b]
  ring

theorem expand_energy (H q : ℕ) (f : ZMod N → ℂ) :
    (energy H q f:ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, 𝔼 x, delta (jump N q i j) f x := by
  rw [energy,Complex.ofReal_expect]
  simp_rw [smooth,expand_sq]
  rw [expect_comm]
  refine expect_congr rfl (fun i _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  refine Fintype.expect_equiv (Equiv.addRight ((q:ZMod N)*i)) _ _ ?_
  intro x
  rw [Equiv.coe_addRight,delta,jump,mul_sub,show x+q*i+(q*j-q*i) = x+q*j by abel]

theorem expansion (s H q : ℕ) (f : ZMod N → ℂ) :
    ((𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) : ℝ) : ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, cube s (delta (jump N q i j) f) := by
  rw [Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine expect_congr rfl (fun _ _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  rw [expect_comm]
  simp only [cube,full_delta,delta]

theorem profile_top {s q H : ℕ} (hs : 1 ≤ s) (hh : 0 < H) (hq : 0 < q)
    (hN : q*H ≤ N) (A : ℕ) (f : ZMod N → ℂ) :
    profile A s H q (fun _ => f) ≤ ((N:ℝ)/H)*‖cube (s+1) f‖ := by
  have hle : profile A s H q (fun _ => f) ≤
      𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_le_expect fun _ _ => meanA_le (energy_nonneg _ _ _) (fun _ _ => le_rfl)
  refine hle.trans ?_
  have hh₀ : 0 ≤ 𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hh₀,expansion,cube_norm_delta hs]
  refine (tri _ _).trans (expect_le (nonempty_range_iff.mpr hh.ne') (fun i _ => ?_))
  exact (tri _ _).trans (jump_extend hq hN i (fun y => ‖cube s (delta y f)‖)
    (fun y => norm_nonneg _))

def row (B a : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 r ∈ range (2*B), star (g (x + a • stepB N B r))

omit [NeZero N] in
theorem row_bound (B a : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (x : ZMod N) :
    ‖row B a g x‖ ≤ 1 := av_one fun _ _ => by rw [norm_star]; exact hg _

omit [NeZero N] in
theorem row_mild {B : ℕ} (hB : 0 < B) (a : ℕ) {g : ZMod N → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) : mild a (1/(B:ℝ)) (row B a g) := by
  intro x
  let F := fun r => star (g (x+a • stepB N B r))
  have hF (r : ℕ) : star (g (x+a + a • stepB N B r)) = F (r+1) := by
    unfold F stepB
    rw [Nat.cast_succ,nsmul_eq_mul,nsmul_eq_mul]
    congr 2
    ring
  simp_rw [row,hF]
  have ht : ∑ r ∈ range (2*B), F (r+1) - ∑ r ∈ range (2*B), F r = F (2*B) - F 0 := by
    have h₁ := sum_range_succ F (2*B)
    have h₂ := sum_range_succ' F (2*B)
    linear_combination (norm := abel) h₁ - h₂
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sub_div,ht,norm_div,Complex.norm_natCast,
    card_range,Nat.cast_mul,Nat.cast_ofNat]
  have hf (t) : ‖F t‖ ≤ 1 := by unfold F; rw [norm_star]; exact hg _
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem energy_expand_avg (B H q a : ℕ) (g : ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g)) ≤
    𝔼 i ∈ range H, 𝔼 j ∈ range H,
      ‖𝔼 x, delta (jump N q i j) g x * row B a (delta (jump N q i j) g) x‖ := by
  have hp : 0 ≤ 𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hp,Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun i _ => ?_)
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun j _ => le_of_eq ?_)
  rw [expect_comm]
  simp_rw [delta_comm g (jump N q i j)]
  simp only [delta,row,mul_expect]

def rowSize (A B : ℕ) (V : ℕ → ZMod N → ℂ) :=
  meanA A (fun a => ‖𝔼 x, V a x * row B a (V a) x‖)

theorem rowSize_bound {A B H l : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H)
    (hd : 16 ≤ D) (hA : D^(4^l) ≤ A)
    (hc : crtLoss l A H (1/(B:ℝ)) < 1 / D^(4^l)) :
    (rowSize A B V)^2 ≤ 8/D^2 + 2 * meanA A (fun a => energy H 1 (V a)) := by
  let w := fun a : ℕ => if mark A a then row B a (V a) else fun _ => (0:ℂ)
  have hD : 0 < D := by linarith
  have hs : boxSupport A w := by
    constructor
    · intro a x
      unfold w
      split
      · exact row_bound _ _ (hV.bound a) _
      · simp
    · intro a ha x
      have hn : ¬mark A a := fun h => by have := h.2; omega
      simp [w,hn]
  have hm (a : ℕ) : mild a (1/(B:ℝ)) (w a) := by
    unfold w
    split
    · exact row_mild hB a (hV.bound a)
    · intro x; simp
  have hp (a : ℕ) (hn : ¬a.Prime) (x : ZMod N) : w a x = 0 := by simp [w,mark,hn]
  have hu := split_high hV (by positivity) hh hs hm hp hd hA hc
  let T := meanA A fun a => ‖𝔼 x, V a x * shortAv H (w a) x‖
  have ht : T^2 ≤ meanA A (fun a => energy H 1 (V a)) :=
    (meanA_sq _ _).trans (meanA_mono fun a _ => energy_shift H (hs.1 a))
  let P := fun a => ‖𝔼 x, V a x * highPart H (w a) x‖
  have hhigh : meanA A P ≤ 1/D := by
    refine le_trans ?_ hu.le
    unfold meanA size
    refine expect_le_expect (fun i _ => ?_)
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hsum : rowSize A B V ≤ 2 * meanA A P + T := by
    unfold rowSize T
    rw [← meanA_mul,← meanA_add]
    refine meanA_mono (fun a ha => ?_)
    have he (x : ZMod N) : V a x * row B a (V a) x =
        2 * (V a x * highPart H (w a) x) + V a x * shortAv H (w a) x := by
      have hw : w a = row B a (V a) := ite_eq_left ha
      rw [← hw,highPart]
      ring
    simp_rw [he]
    rw [expect_add_distrib,← mul_expect]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hl : 0 ≤ rowSize A B V := meanA_nonneg (fun _ => norm_nonneg _)
  have hi : rowSize A B V ≤ 2/D + T := by
    rw [show (2:ℝ)/D = 2*(1/D) by ring]
    linarith
  apply (pow_le_pow_left₀ hl hi 2).trans
  rw [show (8:ℝ)/D^2 = 2*(2/D)^2 by ring]
  nlinarith [sq_nonneg (2/D-T)]

end OGPWindow.High
