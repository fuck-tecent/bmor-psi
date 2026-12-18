import Conjectures.BenGreen.ParityPredecessor.Base53

noncomputable section
open Finset ArithmeticFunction Filter
open scoped Classical ArithmeticFunction.Moebius

namespace BG53
namespace TI

def Thin (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) : Prop :=
  ∀ q a b : ℕ, 1 ≤ q → q ≤ W*W → a ≤ b → q*b < H →
    |∑ m ∈ Ioc a b, if R m then g (q*m) else 0| ≤
      ((b-a:ℕ):ℝ) / Real.log (H:ℝ)^20 + (H:ℝ)^((85:ℝ)/100)

def U (H : ℕ) : ℝ := (H:ℝ)^((85:ℝ)/100)

def L (H : ℕ) : ℝ := Real.log (H:ℝ)

def weight (H q : ℕ) : ℝ :=
  ((H:ℝ)/L H^20) * (q:ℝ)⁻¹ + U H

theorem base {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (ht : Thin H W R g) (hp : 0 < H)
    (q : ℕ) (hq : 1 ≤ q) (hQ : q ≤ W*W)
    (a : ℕ) (ha : a ≤ (H-1)/q) :
    |∑ m ∈ Ioc a ((H-1)/q), if R m then g (q*m) else 0| ≤ weight H q := by
  have h₁ : q*((H-1)/q) < H := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  refine (ht q a _ hq hQ ha h₁).trans ?_
  have hw : weight H q = ((H:ℝ)/q) / Real.log (H:ℝ)^20 + U H := by
    unfold weight L
    ring
  rw [hw,U]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  have hz : 0 < (q:ℝ) := by positivity
  rw [le_div_iff₀ hz]
  exact_mod_cast (show ((H-1)/q-a)*q ≤ H by
    apply le_trans (Nat.mul_le_mul_right q (Nat.sub_le _ _))
    rw [mul_comm]; exact h₁.le)

theorem abel (b : ℕ) (f : ℕ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (h : ∀ a ≤ b, |∑ m ∈ Ioc a b, f m| ≤ B) :
    |∑ m ∈ Ioc 0 b, L m * f m| ≤ L b * B := by
  by_cases hz : b = 0
  · simp [hz,L]
  have hb : 1 ≤ b := by omega
  let Δ : ℕ → ℝ := fun i => L (i+1) - L i
  have hsum (k : ℕ) (hk : 1 ≤ k) : (∑ i ∈ Ico 1 k, Δ i) = L k := by
    have e := sum_Ico_sub L hk
    have h₁ : L 1 = 0 := by simp [L]
    rw [h₁,sub_zero] at e
    exact e
  have ha (m : ℕ) (hm : m ∈ Ioc 0 b) :
      L m * f m = ∑ i ∈ Ico 1 b, Δ i * (if i < m then f m else 0) := by
    obtain ⟨hm,hmb⟩ := mem_Ioc.mp hm
    have h₁ : (Ico 1 b).filter (fun i => i < m) = Ico 1 m := by
      ext i; simp only [mem_filter,mem_Ico]; omega
    rw [← hsum m hm,sum_mul,← h₁,sum_filter]
    simp only [mul_ite,mul_zero]
  have hh (i : ℕ) (_hi : i ∈ Ico 1 b) :
      (∑ m ∈ Ioc 0 b, Δ i * (if i < m then f m else 0)) =
      Δ i * ∑ m ∈ Ioc i b, f m := by
    have h₁ : (Ioc 0 b).filter (fun m => i < m) = Ioc i b := by
      ext m; simp only [mem_filter,mem_Ioc]; omega
    rw [← mul_sum,← sum_filter,h₁]
  rw [sum_congr rfl ha,sum_comm,sum_congr rfl hh]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hsum b hb,sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hil,hih⟩ := mem_Ico.mp hi
  have hp : 0 ≤ Δ i := sub_nonneg.mpr
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i))
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h i hih.le) hp

theorem major (H q : ℕ) : 0 ≤ weight H q := by
  unfold weight U
  positivity

theorem logsum {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (ht : Thin H W R g) (hp : 0 < H)
    (q : ℕ) (hq : 1 ≤ q) (hQ : q ≤ W*W) :
    |∑ m ∈ Ioc 0 ((H-1)/q), if R m then Real.log (m:ℝ) * g (q*m) else 0| ≤
      L H * weight H q := by
  let b := (H-1)/q
  have hb : L b ≤ L H := by
    by_cases hz : b = 0
    · rw [hz,L,L,Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hp)
    exact Real.log_le_log (by positivity) (by
      exact_mod_cast (show b ≤ H from (Nat.div_le_self (H-1) q).trans (Nat.sub_le H 1)))
  have h := abel b (fun m => if R m then g (q*m) else 0) (weight H q) (major H q)
    (base ht hp q hq hQ)
  simp only [L,mul_ite,mul_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (major _ _))

theorem alpha_abs (R : ℕ → Prop) (d : ℕ) : |alpha R d| ≤ 1 := by
  unfold alpha
  split
  · exact_mod_cast (abs_moebius_le_one (n := d))
  · norm_num

def D (W : ℕ) := ∑ d ∈ Icc 1 W, (d:ℝ)⁻¹

theorem harm {W H : ℕ} (hw : 1 ≤ W) (hWH : W ≤ H) (hL : 1 ≤ L H) :
    D W ≤ 2 * L H := by
  have h := harmonic_le_one_add_log W
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have h₁ : Real.log W ≤ L H := Real.log_le_log (by positivity) (by exact_mod_cast hWH)
  unfold D
  linarith only [h,h₁,hL]

theorem mass1 (H W : ℕ) :
    (∑ d ∈ Icc 1 W, weight H d) =
      ((H:ℝ)/L H^20) * D W + W * U H := by
  simp only [weight,sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,D]

theorem mass2 (H W : ℕ) :
    (∑ d ∈ Icc 1 W, ∑ e ∈ Icc 1 W, weight H (d*e)) =
      ((H:ℝ)/L H^20) * D W^2 + (W:ℝ)^2 * U H := by
  simp only [weight,Nat.cast_mul,mul_inv,sum_add_distrib,← mul_sum,sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  rw [← sum_mul]
  unfold D
  ring

theorem small_bound {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (hWH : W ≤ H) (hL : 1 ≤ L H) (hg : ∀ n, |g n| ≤ 1) :
    |small H W R g| ≤ L H * W := by
  unfold small
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : L H * W = ∑ _ ∈ Icc 1 W, L H := by
    simp [Nat.card_Icc,mul_comm]
  rw [hc]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  split
  · rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    have hl : vonMangoldt n ≤ L H :=
      vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        (by exact_mod_cast hn₂.trans hWH))
    exact (mul_le_mul_of_nonneg_left (hg n) vonMangoldt_nonneg).trans (by simpa using hl)
  · rw [abs_zero]
    exact zero_le_one.trans hL

theorem one_bound {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (ht : Thin H W R g) (hp : 0 < H) (hw : 1 ≤ W) :
    |one H W R g| ≤ L H * (((H:ℝ)/L H^20) * D W + W * U H) := by
  unfold one
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← mass1,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hQ : d ≤ W*W := hd₂.trans (Nat.le_mul_of_pos_right _ hw)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (alpha_abs R d) (abs_nonneg _)).trans
    (by rw [one_mul]; exact logsum ht hp d hd₁ hQ)

theorem two_bound {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (ht : Thin H W R g) (hp : 0 < H) (hWH : W ≤ H) :
    |two H W R g| ≤ L H * (((H:ℝ)/L H^20) * D W^2 + (W:ℝ)^2 * U H) := by
  unfold two
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← mass2,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨he₁,he₂⟩ := mem_Icc.mp he
  have hQ := Nat.mul_le_mul hd₂ he₂
  have hq : 1 ≤ d*e := Nat.mul_pos hd₁ he₁
  have h₁ : |alpha R d * (if R e then vonMangoldt e else 0)| ≤ L H := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right (alpha_abs _ _) (abs_nonneg _)).trans ?_
    rw [one_mul]
    have hl : vonMangoldt e ≤ L H :=
      vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
        (by exact_mod_cast he₂.trans hWH))
    split
    · rwa [abs_of_nonneg vonMangoldt_nonneg]
    · rw [abs_zero]
      exact vonMangoldt_nonneg.trans hl
  rw [abs_mul]
  refine mul_le_mul h₁ ?_ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  simpa only [Nat.sub_zero] using base ht hp (d*e) hq hQ 0 (Nat.zero_le _)

theorem budget {H W : ℕ} (hp : 1 ≤ H)
    (hw : (W:ℝ)^2 ≤ (H:ℝ)^((3:ℝ)/50))
    (hlog : L H ≤ (H:ℝ)^((9:ℝ)/200)) :
    (W:ℝ)^2 * U H * (L H)^2 ≤ H := by
  have h : 0 < (H:ℝ) := by positivity
  have hl : 0 ≤ L H := Real.log_nonneg (by exact_mod_cast hp)
  have ht : 0 ≤ U H := by unfold U; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw ht)
    (pow_le_pow_left₀ hl hlog 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [U,sq ((H:ℝ)^((9:ℝ)/200)),← Real.rpow_add h,← Real.rpow_add h,← Real.rpow_add h]
  norm_num

theorem lump (X u l d w : ℝ) (hx : 0 ≤ X) (hu : 1 ≤ u) (hl : 1 ≤ l)
    (hd : 0 ≤ d) (hd' : d ≤ 2*l) (hw : 1 ≤ w) (hb : w^2 * u * l^2 ≤ X) :
    l*w + l*(X/l^20*d+w*u) + l*(X/l^20*d^2+w^2*u) ≤ 9*X/l := by
  have hL : 0 < l := zero_lt_one.trans_le hl
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have ha : 0 ≤ X/l^20 := by positivity
  have h₁ : l^2*(X/l^20)*l^2 ≤ X := by
    rw [show l^2*(X/l^20)*l^2 = l^4*X/l^20 by ring,div_le_iff₀ (by positivity),mul_comm X]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl (by norm_num : 4 ≤ 20)) hx
  have h₂ : d ≤ 2*l^2 := by nlinarith only [hd',hl]
  have h₃ : d^2 ≤ 4*l^2 := by nlinarith only [pow_le_pow_left₀ hd hd' 2]
  have h₄ : w*u ≤ w^2*u :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hw]) hu'.le
  have h₅ : w ≤ w^2*u := le_trans (by nlinarith only [hu,hw']) h₄
  rw [le_div_iff₀ hL]
  linarith only [h₁,hb,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ l^2*(X/l^20) by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ l^2*(X/l^20) by positivity),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg l),mul_le_mul_of_nonneg_left h₅ (sq_nonneg l)]

theorem total {H W : ℕ} {R : ℕ → Prop} {g : ℕ → ℝ}
    (hp : 1 ≤ H) (hw : 1 ≤ W) (hw' : (W:ℝ)^2 ≤ (H:ℝ)^((3:ℝ)/50))
    (hL : 1 ≤ L H) (hlog : L H ≤ (H:ℝ)^((9:ℝ)/200))
    (hg : ∀ n, |g n| ≤ 1) (ht : Thin H W R g) :
    |small H W R g + one H W R g - two H W R g| ≤ 9*H/L H := by
  have hu : 1 ≤ U H := Real.one_le_rpow (by exact_mod_cast hp) (by norm_num)
  have hW : 1 ≤ (W:ℝ) := by exact_mod_cast hw
  have hWH : W ≤ H := by
    have h : (W:ℝ) ≤ H := calc
      (W:ℝ) ≤ (W:ℝ)^2 := by nlinarith only [hW]
      _ ≤ _ := hw'.trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp : 1 ≤ (H:ℝ))
          (by norm_num : (3:ℝ)/50 ≤ 1))
    exact_mod_cast h
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (small_bound hWH hL hg) (one_bound ht hp hw))) (two_bound ht hp hWH)).trans ?_
  exact lump H (U H) (L H) (D W) W (Nat.cast_nonneg _) hu hL
    (by unfold D; positivity) (harm hw hWH hL) hW (budget hp hw' hlog)

end TI

theorem typeI53 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ),
      1 ≤ W → (W:ℝ)^2 ≤ (H:ℝ)^((3:ℝ)/50) → (∀ n, |g n| ≤ 1) →
      (∀ q a b : ℕ, 1 ≤ q → q ≤ W*W → a ≤ b → q*b < H →
        |∑ m ∈ Ioc a b, if R m then g (q*m) else 0| ≤
          ((b-a:ℕ):ℝ) / Real.log (H:ℝ)^20 + (H:ℝ)^((85:ℝ)/100)) →
      |small H W R g + one H W R g - two H W R g| ≤ ε*H := by
  have hL : Tendsto TI.L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : ∀ᶠ H : ℕ in atTop, TI.L H ≤ (H:ℝ)^((9:ℝ)/200) := by
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<9/200)).bound
      (by norm_num : (0:ℝ)<1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with H h
    simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (H:ℝ)^((9:ℝ)/200))] at h
    exact (le_abs_self _).trans h
  filter_upwards [eventually_ge_atTop 1,hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (9/ε)),hd] with H hp hl he' hlog W R g hw hw' hg ht
  refine (TI.total hp hw hw' hl hlog hg ht).trans ?_
  rw [div_le_iff₀ (zero_lt_one.trans_le hl)]
  have h := (div_le_iff₀ he).mp he'
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) H)]

end BG53
end
