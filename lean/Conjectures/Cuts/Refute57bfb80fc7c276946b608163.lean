import Conjectures.Cuts.Refute57bfb80fc7c276946b608163.PrimeGap186.StepInputs
import Conjectures.Cuts.Refute57bfb80fc7c276946b608163.PrimeGap186.StepI

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleRefutationN04b
open Real

theorem short_zeros (rh : RiemannHypothesis) {T : ℝ} (ht : Real.exp 20 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  have hT : 21 ≤ T := by linarith [add_one_le_exp 20]
  have hp : 0 < T := by linarith
  have hlog : 20 ≤ log T := by simpa using log_le_log (exp_pos _) ht
  have hl' : log (T+100) ≤ log T + 5 := by
    have h := log_le_log (by positivity : 0 < T + 100) (show T + 100 ≤ T*6 by linarith)
    rw [log_mul hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hπ : log (2*π) ≤ 3 := by
    have h := log_le_log (show 0 < 2*π by positivity)
      (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 0 < 2*π*exp 1 := by positivity
  have h1 : log T - 4 ≤ log (T/(2*π*exp 1)) := by
    rw [log_div hp.ne' he.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith
  have h2 := log_le_log (div_pos hp he)
    (div_le_div_of_nonneg_right (by linarith : T ≤ T+100) he.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (T+100)/(2*π))
  have h4 := mul_le_mul (show (12:ℝ) ≤ 100/(2*π) from
    (le_div_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])) h1 (by linarith)
    (by positivity)
  rw [add_div,add_mul] at h3
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+100) (by linarith)
  by_contra! h
  have hsub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hpos,hlt,hi,hi',hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hpos,hlt,hi,?_,hz⟩
    have hρ' := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [hρ', Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    by_contra! hle
    exact h ρ.im hle.le hi' (hc.symm ▸ hz)
  have hba : ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [add_div,add_mul] at hb
  linarith only [h3,h4,(abs_le.mp ha).2,(abs_le.mp hb).1,hba,hl',hlog]

end TriangleRefutationN04b

namespace TriangleN04b

theorem sinc_small {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ Real.sinc t ∧ Real.sinc t ≤ 1 ∧ t^2 / 10 ≤ 1 - Real.sinc t := by
  wlog hsign : 0 ≤ t generalizing t
  · simpa only [Real.sinc_neg, neg_sq] using
      this (t := -t) (by simpa only [abs_neg] using ht) (by linarith)
  refine ⟨(Real.sinc_pos (ht.trans_lt (by linarith [Real.pi_gt_three]))).le,
    Real.sinc_le_one t, ?_⟩
  rcases hsign.eq_or_lt with rfl | hpos
  · norm_num
  rw [Real.sinc_of_ne_zero hpos.ne']
  have ht1 : t ≤ 1 := by simpa only [abs_of_pos hpos] using ht
  have herr := (le_abs_self _).trans (Real.sin_bound ht)
  rw [abs_of_pos hpos] at herr
  have hpow : t^5 ≤ t^3 := calc
    t^5 = t^3 * t^2 := by ring
    _ ≤ t^3 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hpos.le ht1) (by positivity)
    _ = t^3 := by ring
  have hsin : Real.sin t ≤ (1 - t^2 / 10) * t := by
    nlinarith [pow_nonneg hpos.le 3]
  have hdiv := (div_le_iff₀ hpos).mpr hsin
  linarith

noncomputable def sinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (t / 2) / (t / 2)

theorem sinc_eq_real (t : ℝ) : sinc t = Real.sinc (t / 2) := by
  simp only [sinc, Real.sinc_apply, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false]

theorem sinc_bounds {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ sinc t ∧ sinc t ≤ 1 ∧ t^2 / 40 ≤ 1 - sinc t := by
  have h : |t / 2| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  obtain ⟨h0, h1, h2⟩ := sinc_small h
  rw [sinc_eq_real]
  exact ⟨h0, h1, by linarith only [h2]⟩

noncomputable def coeff (N x : ℝ) : ℝ :=
  sinc (2 * Real.pi / Real.log (N / 2) * Real.log x - 2 * Real.pi)

private theorem log_bound {N : ℝ} (hN : Real.exp 4 ≤ N) :
    0 < N / 2 ∧ 3 ≤ Real.log (N/2) ∧ Real.log (N/2) ≤ Real.log N := by
  have hn : 0 < N := (Real.exp_pos 4).trans_le hN
  have hlog : 4 ≤ Real.log N := (Real.le_log_iff_exp_le hn).mpr hN
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  exact ⟨by positivity, by rw [Real.log_div hn.ne' (by norm_num)]; linarith,
    by rw [Real.log_div hn.ne' (by norm_num)]; linarith⟩

private theorem coeff_phase_eq {N x : ℝ} (hd : 0 < N / 2) (hx : 0 < x)
    (hL : 0 < Real.log (N/2)) :
    2 * Real.pi / Real.log (N/2) * Real.log x - 2 * Real.pi =
      2 * Real.pi / Real.log (N/2) * Real.log (x / (N/2)) := by
  rw [Real.log_div hx.ne' hd.ne']
  field_simp

private theorem ratio_abs_log {α y : ℝ} (hα : 0 < α) (hα' : α ≤ 1/10000)
    (hy₀ : 1-α ≤ y) (hy₁ : y ≤ 1+α) : |Real.log y| ≤ 2*α := by
  have hy : 0 < y := by linarith
  have hInv : y⁻¹ ≤ 1+2*α := by
    rw [← one_div, div_le_iff₀ hy]
    have hprod := mul_le_mul_of_nonneg_left hy₀
      (show 0 ≤ 1+2*α by positivity)
    nlinarith only [hprod, mul_nonneg hα.le (show 0 ≤ 1-2*α by linarith)]
  have hlow := Real.one_sub_inv_le_log_of_pos hy
  have hhigh := Real.log_le_sub_one_of_pos hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem phase_abs_le {α N x : ℝ} (hα : 0 < α) (hα' : α ≤ 1/10000)
    (hN : Real.exp 4 ≤ N) (hx₁ : (1-α)*(N/2) ≤ x) (hx₂ : x ≤ (1+α)*(N/2)) :
    |2*Real.pi / Real.log (N/2) * Real.log x - 2*Real.pi| ≤ 1 := by
  obtain ⟨hd, hL, _⟩ := log_bound hN
  have hl : 0 < Real.log (N/2) := by linarith
  have hx : 0 < x := (mul_pos (by linarith : 0 < 1-α) hd).trans_le hx₁
  have hc : 0 ≤ 2*Real.pi / Real.log (N/2) := by positivity
  have hc3 : 2*Real.pi / Real.log (N/2) ≤ 3 :=
    (div_le_iff₀ hl).mpr (by linarith [Real.pi_lt_four])
  have hy₀ := (le_div_iff₀ hd).mpr hx₁
  have hy₁ := (div_le_iff₀ hd).mpr hx₂
  rw [coeff_phase_eq hd hx hl, abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ 3 * (2*α) :=
      mul_le_mul hc3 (ratio_abs_log hα hα' hy₀ hy₁) (abs_nonneg _) (by norm_num)
    _ ≤ 1 := by linarith

theorem coeff_bounds {α N x : ℝ} (hα : 0 < α) (hα' : α ≤ 1/10000)
    (hN : Real.exp 4 ≤ N) (hx₁ : (1-α)*(N/2) ≤ x) (hx₂ : x ≤ (1+α)*(N/2)) :
    0 ≤ coeff N x ∧ coeff N x ≤ 1 := by
  obtain ⟨h0, h1, _⟩ := sinc_bounds (phase_abs_le hα hα' hN hx₁ hx₂)
  exact ⟨h0, h1⟩

theorem coeff_deficit {α N x : ℝ} (hα : 0 < α) (hα' : α ≤ 1/10000)
    (hN : Real.exp 4 ≤ N) (hx₁ : (1-α)*(N/2) ≤ x) (hx₂ : x ≤ (1+α)*(N/2))
    (hx₃ : x ≤ (1-α/2)*(N/2)) :
    α^2 / (40 * (Real.log N)^2) ≤ 1 - coeff N x := by
  obtain ⟨hd, hL, hLn⟩ := log_bound hN
  have hl : 0 < Real.log (N/2) := by linarith
  have hln : 0 < Real.log N := hl.trans_le hLn
  have hx : 0 < x := (mul_pos (by linarith : 0 < 1-α) hd).trans_le hx₁
  let t := 2*Real.pi / Real.log (N/2) * Real.log x - 2*Real.pi
  have ht : |t| ≤ 1 := phase_abs_le hα hα' hN hx₁ hx₂
  have htlog : t * Real.log (N/2) = 2*Real.pi * Real.log (x/(N/2)) := by
    dsimp only [t]
    rw [coeff_phase_eq hd hx hl]
    field_simp
  have hylog : Real.log (x / (N/2)) ≤ -α/2 := by
    have hy := (div_le_iff₀ hd).mpr hx₃
    linarith [Real.log_le_sub_one_of_pos (div_pos hx hd)]
  have htln : t * Real.log (N/2) ≤ -(Real.pi*α) := by
    rw [htlog]
    have h := mul_le_mul_of_nonneg_left hylog (by positivity : 0 ≤ 2*Real.pi)
    linarith
  have habs : α ≤ |t| * Real.log N := by
    have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs t) hl.le
    have h₂ := mul_le_mul_of_nonneg_left hLn (abs_nonneg t)
    have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) hα.le
    nlinarith only [htln, h₁, h₂, h₃]
  have hdiv := (div_le_iff₀ hln).mpr habs
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ α / Real.log N) hdiv 2
  have hfrac : α^2 / (40 * (Real.log N)^2) ≤ t^2/40 := by
    rw [mul_comm (40 : ℝ), ← div_div, ← div_pow, ← sq_abs t]
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  exact hfrac.trans (sinc_bounds ht).2.2

end TriangleN04b

namespace TriangleN04b
open Real

theorem scale_data (N : ℝ) (hN : Real.exp 1000 ≤ N) :
    let α := Real.rpow N (-1 / 10 : ℝ)
    0 < α ∧ α ≤ 1 / 10000 ∧ Real.exp 4 ≤ N ∧ 16 ≤ N ∧ 16 ≤ α * N ∧
    N * (Real.log N)^3 ≤ (α*N/8)^2 * ((α^2/(40*(Real.log N)^2))/512) := by
  intro α
  have hp := (exp_pos _).trans_le hN
  have hl : 1000 ≤ log N := by simpa using log_le_log (exp_pos _) hN
  have hlp : 0 < log N := by linarith
  let s := exp (log N / 10)
  have hs : 0 < s := exp_pos _
  have hs' : 131072000000 ≤ s := by
    calc
      (131072000000:ℝ) ≤ 2^(40:ℕ) := by norm_num
      _ ≤ (exp 1)^40 := by gcongr; linarith [exp_one_gt_d9]
      _ = exp (40:ℝ) := by rw [← exp_nat_mul]; norm_num
      _ ≤ s := exp_le_exp.mpr (by linarith)
  have hlog : log N ≤ 10 * s := by
    unfold s
    linarith [add_one_le_exp (log N/10)]
  have he : α = 1 / s := by
    change N ^ (-1/10:ℝ) = 1 / exp (log N / 10)
    rw [rpow_def_of_pos hp, show log N * (-1/10) = -(log N / 10) by ring, exp_neg, one_div]
  have hx : N = s^10 := by
    unfold s
    rw [← exp_nat_mul, show ((10:ℕ):ℝ) * (log N / 10) = log N by push_cast; ring, exp_log hp]
  rw [he]
  refine ⟨by positivity, (div_le_iff₀ hs).mpr (by linarith),
    (exp_le_exp.mpr (by norm_num : (4:ℝ) ≤ 1000)).trans hN,
    by linarith [add_one_le_exp 1000], ?_, ?_⟩
  · rw [hx]
    have h : 16 ≤ s^9 := by
      have hle := pow_le_pow_right₀ (by linarith : 1 ≤ s) (by decide : 1 ≤ (9:ℕ))
      rw [pow_one] at hle
      linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hs.le]
  · have h1 : (log N)^5 * 1310720 ≤ N / s^4 := by
      calc
        _ ≤ (10*s)^5 * 1310720 := by gcongr
        _ = 131072000000 * s^5 := by ring
        _ ≤ s * s^5 := mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = N / s^4 := by rw [hx]; field_simp
    field_simp at h1 ⊢
    linarith

end TriangleN04b

namespace TriangleN04b

open Finset

noncomputable section

def zone (N α : ℝ) (k : ℕ) :=
  (Icc 1 (⌊N⌋₊-k)).filter (fun a : ℕ => (N/2)*(1-α) ≤ (a:ℝ))

def square (N α : ℝ) :=
  Icc ⌈(1-α)*(N/2)⌉₊ ⌊(1-α/2)*(N/2)⌋₊

def goodIndex (N α : ℝ) (a : ℕ) :=
  a ∈ Icc 1 ⌊N⌋₊ ∧ (1-α)*(N/2) ≤ (a:ℝ) ∧ (a:ℝ) ≤ (1+α)*(N/2)

theorem square_card {N α : ℝ} (hN : 16 ≤ N) (hα : α ≤ 1/10000)
    (hw : 16 ≤ α*N) : α*N/8 ≤ ((square N α).card : ℝ) := by
  let u := (1-α)*(N/2)
  let v := (1-α/2)*(N/2)
  have hu : 0 ≤ u := mul_nonneg (by linarith) (by linarith)
  have h₁ := Nat.ceil_lt_add_one hu
  have h₂ := Nat.lt_floor_add_one v
  have h₃ : ⌈u⌉₊ ≤ ⌊v⌋₊ + 1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_one]
    change (⌈u⌉₊ : ℝ) ≤ (⌊v⌋₊:ℝ) + 1
    have hv : v - u = α*N/4 := by unfold v u; ring
    linarith
  rw [square, Nat.card_Icc, Nat.cast_sub h₃, Nat.cast_add, Nat.cast_one]
  change _ ≤ (⌊v⌋₊:ℝ) + 1 - (⌈u⌉₊:ℝ)
  have hv : v - u = α*N/4 := by unfold v u; ring
  linarith

theorem square_mem {N α : ℝ} (hN : 16 ≤ N) (hα : 0 < α) (hα' : α ≤ 1/10000)
    {a : ℕ} (ha : a ∈ square N α) :
    a ∈ zone N α 0 ∧ (a:ℝ) ≤ (1-α/2)*(N/2) ∧ (a:ℝ) ≤ N/2 := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp ha
  have hL := Nat.ceil_le.mp h₁
  have hU := (Nat.cast_le.mpr h₂).trans (Nat.floor_le
    (mul_nonneg (by linarith) (by linarith)))
  have hhalf : (a:ℝ) ≤ N/2 := hU.trans
    (mul_le_of_le_one_left (by linarith) (by linarith))
  have hp : (0:ℝ) < a := (mul_pos (by linarith : 0 < 1-α)
    (by linarith : 0 < N/2)).trans_le hL
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hU, hhalf⟩
  · exact Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  · rw [Nat.sub_zero]
    exact Nat.le_floor (by linarith)
  · rwa [mul_comm]

theorem square_pair {N α : ℝ} (hN : 16 ≤ N) (hα : 0 < α) (hα' : α ≤ 1/10000)
    {a b : ℕ} (ha : a ∈ square N α) (hb : b ∈ square N α) : b ∈ zone N α a := by
  obtain ⟨_, _, ha'⟩ := square_mem hN hα hα' ha
  obtain ⟨h, _, hb'⟩ := square_mem hN hα hα' hb
  have hsum : b+a ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; linarith)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,
      Nat.le_sub_of_add_le hsum⟩, (mem_filter.mp h).2⟩

theorem zone_pair {N α : ℝ} (hN : 16 ≤ N)
    {a b : ℕ} (ha : a ∈ zone N α 0) (hb : b ∈ zone N α a) :
    goodIndex N α a ∧ goodIndex N α b := by
  obtain ⟨haI, haL⟩ := mem_filter.mp ha
  obtain ⟨hbI, hbL⟩ := mem_filter.mp hb
  obtain ⟨_, haU⟩ := mem_Icc.mp haI
  obtain ⟨hb0, hbU⟩ := mem_Icc.mp hbI
  rw [Nat.sub_zero] at haU haI
  have hsum : a+b ≤ ⌊N⌋₊ := by omega
  have hcast := (Nat.cast_le.mpr hsum).trans (Nat.floor_le (by linarith : 0 ≤ N))
  rw [Nat.cast_add] at hcast
  refine ⟨⟨haI, by linarith, by linarith⟩, ⟨mem_Icc.mpr ⟨hb0, by omega⟩, by linarith, by linarith⟩⟩

theorem square_lower {N α D : ℝ} (hN : 16 ≤ N) (hα : 0 < α)
    (hα' : α ≤ 1/10000) (hw : 16 ≤ α*N) (hD : 0 ≤ D) (u : ℕ → ℕ → ℝ)
    (hnn : ∀ a ∈ zone N α 0, ∀ b ∈ zone N α a, 0 ≤ u a b)
    (hlo : ∀ a ∈ square N α, ∀ b ∈ square N α, D ≤ u a b) :
    (α*N/8)^2 * D ≤ ∑ a ∈ zone N α 0, ∑ b ∈ zone N α a, u a b := by
  have hsub : square N α ⊆ zone N α 0 :=
    fun _ ha => (square_mem hN hα hα' ha).1
  calc
    _ ≤ ((square N α).card : ℝ)^2 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
        (square_card hN hα' hw) 2) hD
    _ = ∑ _a ∈ square N α, ∑ _b ∈ square N α, D := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ a ∈ square N α, ∑ b ∈ zone N α a, u a b := by
      refine sum_le_sum (fun a ha => ?_)
      refine (sum_le_sum (hlo a ha)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (fun _ hb => square_pair hN hα hα' ha hb)
        (fun _ hb _ => hnn a (hsub ha) _ hb)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ ha _ => sum_nonneg (hnn _ ha))

end
end TriangleN04b

namespace TriangleN04b

open Filter

noncomputable section

def wave (t u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))

theorem wave_norm (t u : ℝ) : ‖wave t u‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_dist (t s u : ℝ) : ‖wave (t-s) u - 1‖ = dist (wave t u) (wave s u) := by
  rw [dist_eq_norm]
  have h : wave (t-s) u * wave s u = wave t u := by
    unfold wave
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = ‖(wave (t-s) u - 1) * wave s u‖ := by rw [norm_mul, wave_norm, mul_one]
    _ = _ := by rw [sub_mul, h, one_mul]

/-- A simultaneous return to the identity of a finite torus, after any prescribed time. -/
theorem recur {ι : Type} [Fintype ι] (u : ι → ℝ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ T : ℝ, D ≤ T ∧ ∀ i, ‖wave T (u i) - 1‖ ≤ 1/8 := by
  let seq := fun n : ℕ => fun i : ι => wave ((n:ℝ)*D) (u i)
  have hb (n : ℕ) : seq n ∈ Metric.closedBall (0 : ι → ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (wave_norm _ _).le)
  obtain ⟨y, _, φ, hmono, ht⟩ :=
    (isCompact_closedBall (0 : ι → ℂ) 1).tendsto_subseq hb
  obtain ⟨n, hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1/16) (by norm_num))
  refine ⟨(φ (n+1) : ℝ)*D - (φ n : ℝ)*D, ?_, ?_⟩
  · have ha : (φ n:ℝ) + 1 ≤ φ (n+1) := by exact_mod_cast hmono (Nat.lt_succ_self n)
    linarith [mul_le_mul_of_nonneg_right ha hD]
  intro i
  rw [wave_dist]
  have hd : dist (seq (φ (n+1))) (seq (φ n)) ≤ 1/8 := by
    have h1 : dist (seq (φ (n+1))) y < 1/16 := hn _ (by omega)
    have h2 : dist (seq (φ n)) y < 1/16 := hn n le_rfl
    refine le_trans (dist_triangle _ y _) ?_
    rw [dist_comm y]
    linarith
  exact le_trans (dist_le_pi_dist (seq (φ (n+1))) (seq (φ n)) i) hd

theorem move_wave {t s u : ℝ} (hs : s ≤ t) (ht : t ≤ s+100)
    (hu : |u| ≤ 1/5000) (hw : ‖wave s u - 1‖ ≤ 1/8) :
    ‖wave t u - 1‖ ≤ 1/4 := by
  have hd : ‖Complex.I * ((t-s:ℝ):ℂ) * (u:ℂ)‖ ≤ 1/16 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
    have h := mul_le_mul (show t-s ≤ 100 by linarith) hu (abs_nonneg _) (by norm_num)
    linarith
  have hd' : ‖wave (t-s) u - 1‖ ≤ 1/8 :=
    (Complex.norm_exp_sub_one_le (hd.trans (by norm_num))).trans (by linarith)
  rw [wave_dist, dist_eq_norm] at hd'
  calc
    _ ≤ ‖wave t u - wave s u‖ + ‖wave s u - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

theorem product_re {u v : ℂ} (h1 : ‖u‖ = 1) (hu : ‖u-1‖ ≤ 1/4)
    (hv : ‖v-1‖ ≤ 1/4) : 1/2 ≤ (u*v).re := by
  have h : ‖1 - u*v‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    refine le_trans (norm_sub_le_norm_sub_add_norm_sub (u*v) u 1) ?_
    rw [show u*v-u = u*(v-1) by ring, norm_mul, h1, one_mul]
    linarith
  have h' := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re, Complex.one_re] at h'
  linarith

theorem small_log {α N a : ℝ} (hα : α ≤ 1/10000) (hN : 0 < N)
    (hlo : (1-α)*(N/2) ≤ a) (hhi : a ≤ (1+α)*(N/2)) :
    |Real.log (2*a/N)| ≤ 1/5000 := by
  have hl : 1 - 1/10000 ≤ 2*a/N := (le_div_iff₀ hN).mpr (by
    linarith [mul_le_mul_of_nonneg_right hα hN.le])
  have hu : 2*a/N ≤ 1 + 1/10000 := (div_le_iff₀ hN).mpr (by
    linarith [mul_le_mul_of_nonneg_right hα hN.le])
  have hp : 0 < 2*a/N := by linarith
  have hin : (2*a/N)⁻¹ ≤ 1 + 1/5000 :=
    (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have hs := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hs
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp]⟩

def aligned (N α t : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 ⌊N⌋₊, (1-α)*(N/2) ≤ (a:ℝ) → (a:ℝ) ≤ (1+α)*(N/2) →
    ‖wave t (Real.log (2*(a:ℝ)/N)) - 1‖ ≤ 1/4

theorem exists_aligned
    (hz : ∀ {T : ℝ}, Real.exp 20 ≤ T → ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0)
    (N α : ℝ) (hN : 0 < N) (hα : α ≤ 1/10000) :
    ∃ t : ℝ, Real.rpow N (1/4) < t ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 ∧ aligned N α t := by
  let D := Real.exp 20 + Real.rpow N (1/4) + 1
  have hnn := Real.rpow_nonneg hN.le (1/4:ℝ)
  obtain ⟨T, hD, hw⟩ := recur
    (fun i : ↥(Finset.Icc 1 ⌊N⌋₊) => Real.log (2*(i.val:ℝ)/N)) D
    (by unfold D; rw [Real.rpow_eq_pow]; positivity)
  have hT : Real.exp 20 ≤ T := by
    unfold D at hD
    rw [Real.rpow_eq_pow] at hD
    linarith
  obtain ⟨t, ht, ht', hzero⟩ := hz hT
  refine ⟨t, ?_, hzero, ?_⟩
  · unfold D at hD
    linarith [Real.exp_pos 20]
  intro i hi hlo hhi
  exact move_wave ht ht' (small_log hα hN hlo hhi) (hw ⟨i, hi⟩)

end
end TriangleN04b

namespace TriangleN04b

open Finset

noncomputable section

def weight (N : ℝ) := Real.sqrt N / 16

def amplitude (N : ℝ) (a : ℕ) := weight N / Real.sqrt (a:ℝ)

def signal (N t : ℝ) (a : ℕ) := wave t (Real.log (2*(a:ℝ) / N))

def term (N t : ℝ) (a : ℕ) : ℂ :=
  -(1 / (Real.sqrt (a:ℝ):ℂ)) * (coeff N (a:ℝ):ℂ) *
    ((weight N:ℂ) * signal N t a)

def plain (N t : ℝ) (a : ℕ) : ℂ :=
  -(1 / (Real.sqrt (a:ℝ):ℂ)) * ((weight N:ℂ) * signal N t a)

def delta (N t : ℝ) (a b : ℕ) : ℂ :=
  term N t a * term N t b - plain N t a * plain N t b

def net (N α t : ℝ) : ℂ :=
  ∑ a ∈ zone N α 0, ∑ b ∈ zone N α a, delta N t a b

theorem delta_re (N t : ℝ) (a b : ℕ) :
    -(delta N t a b).re = (signal N t a * signal N t b).re *
      (amplitude N a * amplitude N b * (1 - coeff N a * coeff N b)) := by
  rw [← Complex.neg_re, ← Complex.re_mul_ofReal]
  congr 1
  unfold delta term plain amplitude
  push_cast
  ring

theorem weight_bound {N α : ℝ} (hα' : α ≤ 1/10000) (hN : 16 ≤ N) :
    weight N ≤ Real.sqrt (N/2 * (1-α)) / 4 := by
  have hN' : 0 < N := by linarith
  have he : N/2 * (1-α) ≥ N/16 := by
    linarith [mul_le_mul_of_nonneg_right hα' hN'.le]
  unfold weight
  have hs := Real.sqrt_le_sqrt he
  have h4 : Real.sqrt (16:ℝ) = 4 := by norm_num
  rw [Real.sqrt_div hN'.le, h4] at hs
  linarith

theorem amplitude_lb {N α : ℝ} (hN : 16 ≤ N) {a : ℕ} (ha : goodIndex N α a) :
    1 / 16 ≤ amplitude N a := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha.1
  have hlo : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hup := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by linarith : 0 ≤ N))
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hlo)).mpr
  unfold weight
  linarith [Real.sqrt_le_sqrt hup]

theorem basic_loss {N α t : ℝ} (hN : 16 ≤ N) (ht : aligned N α t)
    {a b : ℕ} (ha : goodIndex N α a) (hb : goodIndex N α b) :
    1 / 512 ≤ (signal N t a * signal N t b).re * (amplitude N a * amplitude N b) := by
  have hsig : 1 / 2 ≤ (signal N t a * signal N t b).re :=
    product_re (wave_norm _ _) (ht a ha.1 ha.2.1 ha.2.2) (ht b hb.1 hb.2.1 hb.2.2)
  have ha' := amplitude_lb hN ha
  have hb' := amplitude_lb hN hb
  calc
    _ = (1/2:ℝ) * (1/16 * (1/16)) := by norm_num
    _ ≤ _ := by gcongr

theorem delta_lower {N α t : ℝ} (hN : 16 ≤ N) (hN' : Real.exp 4 ≤ N)
    (hα : 0 < α) (hα' : α ≤ 1/10000) (ht : aligned N α t)
    {a b : ℕ} (ha : goodIndex N α a) (hb : goodIndex N α b) :
    (1-coeff N a) / 512 ≤ -(delta N t a b).re := by
  obtain ⟨ha₀,ha₁⟩ := coeff_bounds hα hα' hN' ha.2.1 ha.2.2
  obtain ⟨_,hb₁⟩ := coeff_bounds hα hα' hN' hb.2.1 hb.2.2
  have hde : 1-coeff N a ≤ 1-coeff N a*coeff N b := by
    linarith [mul_le_of_le_one_right ha₀ hb₁]
  rw [delta_re, ← mul_assoc]
  have hmain := basic_loss hN ht ha hb
  exact le_trans (le_of_eq (show (1-coeff N a)/512 = (1/512)*(1-coeff N a) by ring))
    (mul_le_mul hmain hde (by linarith) (by linarith))

theorem net_lower {N α t : ℝ} (hN : 16 ≤ N) (hN' : Real.exp 4 ≤ N)
    (hα : 0 < α) (hα' : α ≤ 1/10000) (hw : 16 ≤ α*N) (ht : aligned N α t) :
    (α*N/8)^2 * (α^2 / (40*(Real.log N)^2) / 512) ≤ ‖net N α t‖ := by
  refine le_trans ?_ (le_trans (Complex.re_le_norm (-net N α t)) (norm_neg _).le)
  rw [Complex.neg_re, net, Complex.re_sum, ← sum_neg_distrib]
  simp_rw [Complex.re_sum, ← sum_neg_distrib]
  refine square_lower hN hα hα' hw (by positivity) (fun a b => -(delta N t a b).re) ?_ ?_
  · intro a ha b hb
    obtain ⟨ha',hb'⟩ := zone_pair hN ha hb
    have hc := (coeff_bounds hα hα' hN' ha'.2.1 ha'.2.2).2
    exact le_trans (div_nonneg (sub_nonneg.mpr hc) (by norm_num))
      (delta_lower hN hN' hα hα' ht ha' hb')
  · intro a ha b hb
    obtain ⟨ha0,haU,_⟩ := square_mem hN hα hα' ha
    obtain ⟨ha',hb'⟩ := zone_pair hN ha0 (square_pair hN hα hα' ha hb)
    exact le_trans (div_le_div_of_nonneg_right
      (coeff_deficit hα hα' hN' ha'.2.1 ha'.2.2 haU) (by norm_num))
      (delta_lower hN hN' hα hα' ht ha' hb')

end
end TriangleN04b

namespace TriangleRefutationN04b
open TriangleN04b Filter

theorem n04b (rh : RiemannHypothesis) : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℝ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := (Nseq j / 2) * (1 - Real.rpow (Nseq j) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let comp : ℕ → ℂ := fun j =>
      let N : ℝ := Nseq j
      let x0 : ℝ := (N / 2) * (1 - Real.rpow N (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (N / 2)
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let aM1 : ℝ → ℝ := fun a =>
        let θ : ℝ := δgrid * Real.log a
        if θ - 2 * Real.pi = 0 then 1
        else Real.sin ((θ - 2 * Real.pi) / 2) / ((θ - 2 * Real.pi) / 2)
      let φ : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * (aM1 (a : ℝ) : ℂ) * Z (2 * (a : ℝ) / N)
      let φ0 : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * Z (2 * (a : ℝ) / N)
      ∑ a ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (⌊N⌋₊ - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          (φ a * φ b - φ0 a * φ0 b)
    Filter.Tendsto (fun j : ℕ => ‖comp j‖ / (Nseq j * (Real.log (Nseq j)) ^ 3)) Filter.atTop (nhds 0)) := by
  intro h
  let N := fun j : ℕ => (j:ℝ) + Real.exp 1000
  let α := fun j : ℕ => Real.rpow (N j) (-1/10:ℝ)
  have hmax (j : ℕ) : Real.exp 1000 ≤ N j := le_add_of_nonneg_left (by positivity)
  have hp (j : ℕ) : 0 < N j := (Real.exp_pos _).trans_le (hmax j)
  have hd (j : ℕ) := scale_data _ (hmax j)
  have hs (j : ℕ) : 16 ≤ N j := (hd j).2.2.2.1
  have hlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (Real.exp_pos 1000).le)
      tendsto_natCast_atTop_atTop
  choose t ht hz hal using fun j => exists_aligned (short_zeros rh)
    (N j) (α j) (hp j) (hd j).2.1
  have hall := h rh N (fun _ => 1) (fun j _ => t j) (fun j _ => weight (N j)) hlim hs
    (fun j _ => ⟨by unfold weight; positivity, ht j, hz j⟩)
    (fun j => by
      rw [Fin.sum_univ_one]
      exact weight_bound (hd j).2.1 (hs j))
  obtain ⟨j,hj⟩ := (hall.eventually_lt_const (by norm_num : (0:ℝ) < 1)).exists
  have hnet : ‖net (N j) (α j) (t j)‖ / (N j * (Real.log (N j))^3) < 1 := by
    simp only [Fin.sum_univ_one] at hj
    exact hj
  have hlog := Real.log_pos (show 1 < N j by linarith [hs j])
  have hlt := (div_lt_one (mul_pos (hp j) (pow_pos hlog 3))).mp hnet
  obtain ⟨ha,ha',hN',hN,hw,hscale⟩ := hd j
  exact (not_lt_of_ge (hscale.trans (net_lower hN hN' ha ha' hw (hal j)))) hlt

end TriangleRefutationN04b

theorem Conjectures.Cuts.Refute57bfb80fc7c276946b608163 : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℝ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := (Nseq j / 2) * (1 - Real.rpow (Nseq j) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let comp : ℕ → ℂ := fun j =>
      let N : ℝ := Nseq j
      let x0 : ℝ := (N / 2) * (1 - Real.rpow N (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (N / 2)
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let aM1 : ℝ → ℝ := fun a =>
        let θ : ℝ := δgrid * Real.log a
        if θ - 2 * Real.pi = 0 then 1
        else Real.sin ((θ - 2 * Real.pi) / 2) / ((θ - 2 * Real.pi) / 2)
      let φ : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * (aM1 (a : ℝ) : ℂ) * Z (2 * (a : ℝ) / N)
      let φ0 : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * Z (2 * (a : ℝ) / N)
      ∑ a ∈ (Finset.Icc 1 ⌊N⌋₊).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (⌊N⌋₊ - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          (φ a * φ b - φ0 a * φ0 b)
    Filter.Tendsto (fun j : ℕ => ‖comp j‖ / (Nseq j * (Real.log (Nseq j)) ^ 3)) Filter.atTop (nhds 0)) := by
  exact TriangleRefutationN04b.n04b riemannHypothesis
