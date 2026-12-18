import Conjectures.Cuts.Refuteda87b96c2a4b6186e7ad8d2a.PrimeGap186.StepDot1

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace TriangleZeroN05b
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

end TriangleZeroN05b

namespace TriangleSupportN05b
noncomputable section
def start (N : ℕ) : ℝ := ((N:ℝ)/2) * (1 - Real.rpow (N:ℝ) (-1 / 10 : ℝ))

def window (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a : ℕ => start N ≤ (a : ℝ))

end
end TriangleSupportN05b

namespace TriangleSupportN05b
theorem start_strong {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 < start N ∧ start N ≤ (N:ℝ)/2 := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hsmall : Real.rpow (N:ℝ) (-1/10 : ℝ) < 1/3 := by
    change (N:ℝ) ^ (-1/10 : ℝ) < 1/3
    rw [Real.rpow_def_of_pos hn, ← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)]
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨by exact_mod_cast (show (16:ℝ) ≤ N by linarith [Real.add_one_le_exp 1000]), ?_, ?_⟩
  · unfold start
    nlinarith
  · unfold start
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 - Real.rpow (N:ℝ) (-1/10 : ℝ) ≤ 1 from sub_le_self _ (Real.rpow_nonneg hn.le _))
      (show 0 ≤ (N:ℝ)/2 by positivity)

theorem start_bounds {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 ≤ start N ∧ start N ≤ (N:ℝ)/2 :=
  ⟨(start_strong hN).1,(start_strong hN).2.1.le,(start_strong hN).2.2⟩

theorem win_range {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    {a : ℕ} (ha : a ∈ window N) : (N:ℝ)/3 ≤ a ∧ (a:ℝ) ≤ N := by
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp ha
  exact ⟨(start_bounds hN).2.1.trans hs, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩

end TriangleSupportN05b

namespace TriangleRefuteN05b

open TriangleSupportN05b

noncomputable section

def δ (N : ℕ) : ℝ := 2 * Real.pi / Real.log ((N:ℝ)/2)

def saw (y : ℝ) : ℝ := y - (⌊y + 1/2⌋ : ℝ)

def cexpR (x t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))

def character (c : ℝ) : ℂ := Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))

def lin (N : ℕ) (t : ℝ) (a : ℕ) (c : ℝ) : ℝ :=
  (cexpR a (t - δ N * saw (t / δ N - c)) - cexpR a t).re

def B (N : ℕ) (t : ℝ) (a : ℕ) (c : ℝ) : ℝ :=
  1 - Real.cos ((-δ N * saw (t / δ N - c)) * Real.log a)

def delta (N : ℕ) (t m : ℝ) (c : ℝ) (a : ℕ) : ℝ :=
  if (a:ℝ) < start N then 0 else
    (-2 / Real.sqrt a) * (m * lin N t a c) + (2 / (a:ℝ)) * (m ^ 2 * B N t a c)

def aM1 (N : ℕ) (a : ℕ) : ℝ :=
  let θ := δ N * Real.log a
  if θ - 2 * Real.pi = 0 then 1
  else Real.sin ((θ - 2 * Real.pi) / 2) / ((θ - 2 * Real.pi) / 2)

def phi (N : ℕ) (t m : ℝ) (a : ℕ) : ℂ :=
  -(1 / (Real.sqrt a : ℂ)) * (aM1 N a : ℂ) * ((m:ℂ) * cexpR (2*(a:ℝ)/N) t)

def coeff (N : ℕ) (t : ℝ) (a b : ℕ) : ℂ :=
  ∫ c in (0:ℝ)..1, (B N t a c:ℂ)*(B N t b c:ℂ)* character c

def Q (N : ℕ) (t m : ℝ) : ℂ :=
  ∑ a ∈ window N,
    ∑ b ∈ (Finset.Icc 1 (N - a)).filter (fun b : ℕ => start N ≤ (b : ℝ)),
      (ArithmeticFunction.vonMangoldt a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) *
        ((∫ c in (0:ℝ)..1, (delta N t m c a:ℂ)*(delta N t m c b:ℂ)*character c) -
         phi N t m a * phi N t m b)

end

end TriangleRefuteN05b

namespace TriangleRefuteN05b
open MeasureTheory

private theorem saw_meas : Measurable saw := by
  unfold saw
  fun_prop

private theorem delta_meas (N : ℕ) (t m : ℝ) (a : ℕ) :
    Measurable (fun c => delta N t m c a) := by
  unfold delta
  split
  · fun_prop
  · unfold lin cexpR B
    have := saw_meas
    fun_prop

private theorem cexpR_norm (x t : ℝ) : ‖cexpR x t‖ = 1 := by
  rw [cexpR,mul_assoc,←Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]

private theorem char_norm (c : ℝ) : ‖character c‖ = 1 := by
  simp [character,Complex.norm_exp]

theorem B_abs (N : ℕ) (t : ℝ) (a : ℕ) (c : ℝ) : |B N t a c| ≤ 2 := by
  unfold B
  refine (abs_sub _ _).trans ?_
  rw [abs_one]
  linarith [Real.abs_cos_le_one ((-δ N * saw (t / δ N - c)) * Real.log a)]

private theorem delta_abs (N : ℕ) (t m : ℝ) (a : ℕ) (c : ℝ) :
    |delta N t m c a| ≤ |(-2 / Real.sqrt a) * m| * 2 + |(2 / (a:ℝ)) * m^2| * 2 := by
  unfold delta
  split
  · rw [abs_zero]
    positivity
  · have hl : |lin N t a c| ≤ 2 := by
      unfold lin
      exact (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans
        (by rw [cexpR_norm,cexpR_norm];norm_num))
    rw [←mul_assoc,←mul_assoc (2/(a:ℝ))]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul ((2/(a:ℝ))*m^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (B_abs N t a c) (abs_nonneg _))

theorem integrable_delta (N : ℕ) (t m : ℝ) (a b : ℕ) :
    IntervalIntegrable (fun c => (delta N t m c a:ℂ)*(delta N t m c b:ℂ)*character c)
      volume 0 1 := by
  let H (a : ℕ) := |(-2 / Real.sqrt a) * m| * 2 + |(2 / (a:ℝ)) * m^2| * 2
  have hc : IntervalIntegrable (fun _ => H a * H b) volume (0:ℝ) 1 := intervalIntegrable_const
  apply hc.mono_fun'
  · apply Measurable.aestronglyMeasurable
    have ha := delta_meas N t m a
    have hb := delta_meas N t m b
    unfold character
    fun_prop
  · filter_upwards [] with c
    rw [norm_mul,norm_mul,char_norm,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (delta_abs N t m a c) (delta_abs N t m b c) (abs_nonneg _)
      ((abs_nonneg _).trans (delta_abs N t m a c))

theorem integrable_B (N : ℕ) (t : ℝ) (a b : ℕ) :
    IntervalIntegrable (fun c => (B N t a c:ℂ)*(B N t b c:ℂ)*character c)
      volume 0 1 := by
  have hc : IntervalIntegrable (fun _ => (2:ℝ)*2) volume (0:ℝ) 1 := intervalIntegrable_const
  apply hc.mono_fun'
  · apply Measurable.aestronglyMeasurable
    have := saw_meas
    unfold B character
    fun_prop
  · filter_upwards [] with c
    rw [norm_mul,norm_mul,char_norm,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (B_abs N t a c) (B_abs N t b c) (abs_nonneg _) (by norm_num)

end TriangleRefuteN05b

namespace TriangleRefuteN05b
open MeasureTheory Real

private theorem int_cos_wave (u : ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ c in (0:ℝ)..1, Real.cos (k * (2*π*(u-c)))) = 0 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < (k:ℝ)*(2*π) := by positivity
  have hs : Real.sin ((k:ℝ)*(2*π)*u - k*(2*π)) = Real.sin (k*(2*π)*u) := by
    simpa only [Int.cast_natCast] using sin_sub_int_mul_two_pi (k*(2*π)*u) (k:ℤ)
  simp_rw [show ∀ c:ℝ, (k:ℝ) * (2*π*(u-c)) = (k:ℝ)*(2*π)*u - k*(2*π)*c by
    intro c; ring]
  rw [intervalIntegral.integral_comp_sub_mul _ ht.ne',integral_cos,mul_zero,sub_zero,
    mul_one,hs,sub_self,smul_zero]

private theorem identity (x : ℝ) :
    (1-Real.cos x)^2 * Real.cos (2*x) =
    (1/4 + (-1) * Real.cos x) + (3/2)*Real.cos (2*x) +
      (-1)*Real.cos (3*x) + (1/4)*Real.cos (4*x) := by
  rw [show 4*x=2*(2*x) by ring, Real.cos_two_mul (2*x),Real.cos_two_mul x,Real.cos_three_mul]
  ring

theorem exact_harmonic (u : ℝ) :
    (∫ c in (0:ℝ)..1, (1-Real.cos (2*π*(u-c)))^2 * Real.cos (2*(2*π*(u-c)))) = 1/4 := by
  let g (k : ℝ) (c : ℝ) := Real.cos (k * (2*π*(u-c)))
  have hc (k r : ℝ) : IntervalIntegrable (fun c => r * g k c) volume 0 1 :=
    (show Continuous (fun c => r * g k c) by unfold g; fun_prop).intervalIntegrable _ _
  have ht : IntervalIntegrable (fun _ => (1/4:ℝ)) volume (0:ℝ) 1 := intervalIntegrable_const
  have h₁ := hc 1 (-1)
  have h₂ := hc 2 (3/2)
  have h₃ := hc 3 (-1)
  have h₄ := hc 4 (1/4)
  have hz1 : (∫ c in (0:ℝ)..1, g 1 c) = 0 := by simpa only [g,Nat.cast_one] using int_cos_wave u 1 (by decide)
  have hz2 : (∫ c in (0:ℝ)..1, g 2 c) = 0 := by simpa only [g,Nat.cast_ofNat] using int_cos_wave u 2 (by decide)
  have hz3 : (∫ c in (0:ℝ)..1, g 3 c) = 0 := by simpa only [g,Nat.cast_ofNat] using int_cos_wave u 3 (by decide)
  have hz4 : (∫ c in (0:ℝ)..1, g 4 c) = 0 := by simpa only [g,Nat.cast_ofNat] using int_cos_wave u 4 (by decide)
  simp_rw [identity]
  have hx (c : ℝ) : Real.cos (2*π*(u-c)) = g 1 c := by simp [g]
  simp_rw [hx]
  change (∫ c in (0:ℝ)..1, (1/4 + (-1) * g 1 c) + (3/2)*g 2 c + (-1)*g 3 c +
    (1/4)*g 4 c) = 1/4
  rw [intervalIntegral.integral_add (((ht.add h₁).add h₂).add h₃) h₄,
    intervalIntegral.integral_add ((ht.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (ht.add h₁) h₂,intervalIntegral.integral_add ht h₁]
  simp only [intervalIntegral.integral_const_mul,hz1,hz2,hz3,hz4,intervalIntegral.integral_const]
  norm_num

end TriangleRefuteN05b

namespace TriangleRefuteN05b

open TriangleSupportN05b Real MeasureTheory

private theorem angle_approx {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    |δ N * Real.log a - 2*π| ≤ 1/100 := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos _).trans_le hN
  have hn2 : 0 < (N:ℝ)/2 := by positivity
  obtain ⟨ha₁,ha₂⟩ := win_range hN ha
  have hap : 0 < (a:ℝ) := by linarith
  have hl : 999 ≤ Real.log ((N:ℝ)/2) := by
    rw [Real.log_div hn.ne' (by norm_num)]
    linarith [(Real.le_log_iff_exp_le hn).mpr hN,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlog : 0 < Real.log ((N:ℝ)/2) := by linarith
  have h₁ : (a:ℝ)/((N:ℝ)/2) ≤ 2 := (div_le_iff₀ hn2).mpr (by linarith)
  have h₂ : ((N:ℝ)/2)/(a:ℝ) ≤ 2 := (div_le_iff₀ hap).mpr (by linarith)
  have hdiff : |Real.log (a:ℝ) - Real.log ((N:ℝ)/2)| ≤ 1 := by
    have i := Real.log_le_sub_one_of_pos (div_pos hap hn2)
    have j := Real.log_le_sub_one_of_pos (div_pos hn2 hap)
    rw [Real.log_div hap.ne' hn2.ne'] at i
    rw [Real.log_div hn2.ne' hap.ne'] at j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd : 0 < δ N := div_pos (by positivity) hlog
  have hsmall : δ N ≤ 1/100 := (div_le_iff₀ hlog).mpr (by linarith [Real.pi_lt_four])
  have hδ : δ N * Real.log ((N:ℝ)/2) = 2*π := div_mul_cancel₀ _ hlog.ne'
  rw [show δ N * Real.log a - 2*π = δ N * (Real.log a - Real.log ((N:ℝ)/2))
    by rw [mul_sub,hδ], abs_mul,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left hdiff hd.le).trans (by simpa using hsmall)

private theorem saw_abs (x : ℝ) : |saw x| ≤ 1 := by
  unfold saw
  have h₁ := Int.floor_le (x+1/2)
  have h₂ := Int.lt_floor_add_one (x+1/2)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem B_near {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N)
    (t c : ℝ) :
    |B N t a c - (1-Real.cos (2*π*(t / δ N - c)))| ≤ 1/100 := by
  let y := t/δ N - c
  have hf : Real.cos (2*π*saw y) = Real.cos (2*π*y) := by
    rw [saw,show 2*π*(y-(⌊y+1/2⌋:ℝ))=2*π*y-(⌊y+1/2⌋:ℝ)*(2*π) by ring,
      Real.cos_sub_int_mul_two_pi]
  change |1-Real.cos ((-δ N * saw y) * Real.log a) - (1-Real.cos (2*π*y))| ≤ _
  rw [←hf,show (-δ N * saw y) * Real.log a = -(δ N*Real.log a*saw y) by ring,
    Real.cos_neg,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [←sub_mul,abs_mul]
  exact (mul_le_mul (angle_approx hN ha) (saw_abs y) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

private theorem approx_pair {N a b : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (ha : a ∈ window N) (hb : b ∈ window N) (t c : ℝ) :
    let x := 2*π*(t / δ N - c)
    (1-Real.cos x)^2 * Real.cos (2*x) - 1/8 ≤
      B N t a c * B N t b c * Real.cos (2*x) := by
  intro x
  let w := 1-Real.cos x
  have hw : |w| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one];linarith [Real.abs_cos_le_one x])
  have ha' : |B N t a c - w| ≤ 1/100 := B_near hN ha t c
  have hb' : |B N t b c - w| ≤ 1/100 := B_near hN hb t c
  have hd : |B N t a c * B N t b c - w^2| ≤ 1/8 := by
    rw [show B N t a c * B N t b c - w^2 =
      (B N t a c-w) * B N t b c + w * (B N t b c-w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul ha' (B_abs N t b c) (abs_nonneg _) (by norm_num),
      mul_le_mul hw hb' (abs_nonneg _) (by norm_num)]
  have h := mul_le_mul hd (Real.abs_cos_le_one (2*x)) (abs_nonneg _) (by norm_num)
  rw [←abs_mul,sub_mul,mul_one] at h
  linarith only [(abs_le.mp h).1]

private theorem ideal (u : ℝ) :
    (∫ c in (0:ℝ)..1, ((1-Real.cos (2*π*(u-c)))^2 * Real.cos (2*(2*π*(u-c))) - 1/8)) =
      1/8 := by
  rw [intervalIntegral.integral_sub _ intervalIntegrable_const,exact_harmonic,
    intervalIntegral.integral_const]
  · norm_num
  · exact (show Continuous (fun c : ℝ =>
      (1-Real.cos (2*π*(u-c)))^2 * Real.cos (2*(2*π*(u-c)))) by fun_prop).intervalIntegrable _ _

private noncomputable def rotation (u : ℝ) : ℂ := Complex.exp (4*π*Complex.I*(u:ℂ))

private theorem eval_rot (u c A B : ℝ) :
    (rotation u * ((A:ℂ)*(B:ℂ)*character c)).re = A*B*Real.cos (2*(2*π*(u-c))) := by
  have hr : rotation u * character c =
      Complex.exp (((2*(2*π*(u-c)):ℝ):ℂ)*Complex.I) := by
    rw [rotation,character,←Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [show rotation u * ((A:ℂ)*(B:ℂ)*character c) =
    ((A*B:ℝ):ℂ) * (rotation u * character c) by push_cast;ring,hr,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem lower {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (t : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ a ∈ window N, ∀ b ∈ window N, a+b ≤ N → 1/8 ≤ (z*coeff N t a b).re := by
  let u := t / δ N
  refine ⟨rotation u,by simp [rotation,Complex.norm_exp],?_⟩
  intro a ha b hb _
  have hi := (integrable_B N t a b).const_mul (rotation u)
  let f (c : ℝ) := rotation u * ((B N t a c:ℂ)*(B N t b c:ℂ)*character c)
  have heq : (rotation u * coeff N t a b).re = ∫ c in (0:ℝ)..1, (f c).re := by
    rw [coeff,←intervalIntegral.integral_const_mul]
    exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [heq,←ideal u]
  have hh : IntervalIntegrable (fun c => (f c).re) volume 0 1 := by
    exact ⟨hi.1.re,hi.2.re⟩
  apply intervalIntegral.integral_mono_on (by norm_num) _ hh
  · intro c _
    unfold f
    rw [eval_rot]
    exact approx_pair hN ha hb t c
  · exact (show Continuous (fun c : ℝ =>
      (1-Real.cos (2*π*(u-c)))^2 * Real.cos (2*(2*π*(u-c))) - 1/8)
      by fun_prop).intervalIntegrable _ _

end TriangleRefuteN05b

namespace TriangleRefuteN05b
open TriangleSupportN05b Finset

private theorem block_sum (f : ℕ → ℝ) (B : ℕ) {l u : ℕ} (h : l ≤ u) :
    (∑ j ∈ Ico l u, ∑ a ∈ Ioc (j*B) ((j+1)*B), f a) =
      ∑ a ∈ Ioc (l*B) (u*B), f a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction r with
  | zero => rw [Nat.add_zero,Finset.Ico_self,Finset.Ioc_self,Finset.sum_empty,Finset.sum_empty]
  | succ r ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega : l ≤ l+r),ih]
      exact Finset.sum_Ioc_consecutive f
        (Nat.mul_le_mul_right B (by omega)) (Nat.mul_le_mul_right B (by omega))

private theorem wide_mass {X : ℕ} (hX : 1 ≤ X) :
    18*(X:ℝ) ≤ ∑ a ∈ Ioc (2*X) (64*X), ArithmeticFunction.vonMangoldt a := by
  have hl : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at hh ⊢
    linarith
  have hu : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have hh := Chebyshev.psi_ge_of_seven_le (show 7 ≤ 64*X by omega)
  have he := Chebyshev.psi_le_const_mul_self (x:=((2*X:ℕ):ℝ)) (by positivity)
  unfold Chebyshev.psi at hh he
  rw [Nat.floor_natCast] at hh he
  have hsplit := Finset.sum_Ioc_consecutive ArithmeticFunction.vonMangoldt
    (Nat.zero_le (2*X)) (show 2*X ≤ 64*X by omega)
  have h1 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (X:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hu (show 0 ≤ (X:ℝ) by positivity)
  push_cast at hh he
  linarith only [hh,he,hsplit,h1,h2]

private theorem short_width {N : ℕ} (hp : 0 < (N:ℝ)) :
    (N:ℝ)/2 - start N = (N:ℝ)^(9/10:ℝ)/2 := by
  change (N:ℝ)/2 - (N:ℝ)/2*(1-(N:ℝ)^(-1/10:ℝ)) = _
  rw [show (9/10:ℝ) = 1+(-1/10) by norm_num, Real.rpow_add hp,Real.rpow_one]
  ring

theorem short_mass (L : ℕ) : ∃ (N : ℕ) (S : Finset ℕ),
    L ≤ N ∧ Real.exp 1000 ≤ (N:ℝ) ∧ (∀ a ∈ S, a ∈ window N ∧ 2*a ≤ N) ∧
      (N:ℝ)^(9/10:ℝ) / 10^8 ≤ ∑ a ∈ S, ArithmeticFunction.vonMangoldt a := by
  let t := max (max L 1) ⌈Real.exp 1000⌉₊
  let B := t^9
  let X := t^10
  have ht : 1 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hB : 0 < B := pow_pos (by omega) _
  have htX : t ≤ X := Nat.le_self_pow (by decide) _
  have hX : 1 ≤ X := ht.trans htX
  have hBX : t*B = X := by simp [X,B,pow_succ']
  have hBXr : (t:ℝ)*(B:ℝ) = (X:ℝ) := by exact_mod_cast hBX
  have hXP : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hwide : 18*(X:ℝ) ≤
      ∑ j ∈ Ico (2*t) (64*t), ∑ a ∈ Ioc (j*B) ((j+1)*B), ArithmeticFunction.vonMangoldt a := by
    rw [block_sum _ _ (by omega),Nat.mul_assoc,Nat.mul_assoc,hBX]
    exact wide_mass hX
  have hblock : ∃ j ∈ Ico (2*t) (64*t), (B:ℝ)/4 ≤
      ∑ a ∈ Ioc (j*B) ((j+1)*B), ArithmeticFunction.vonMangoldt a := by
    by_contra! h
    have hs := Finset.sum_le_sum fun j hj => (h j hj).le
    rw [sum_const,Nat.card_Ico,show 64*t-2*t=62*t by omega,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hs
    linarith only [hwide,hs,hBXr,hXP]
  obtain ⟨j,hj,hmass⟩ := hblock
  obtain ⟨hjlo,hjhi⟩ := Finset.mem_Ico.mp hj
  let N := 2*((j+1)*B)
  have hNmin : 4*X ≤ N := by
    have h := Nat.mul_le_mul_right B (show 2*t ≤ j+1 by omega)
    rw [Nat.mul_assoc,hBX] at h
    change 4*X ≤ 2*((j+1)*B)
    omega
  have hNmax : N ≤ 128*X := by
    have h := Nat.mul_le_mul_right B (show j+1 ≤64*t by omega)
    rw [Nat.mul_assoc,hBX] at h
    change 2*((j+1)*B) ≤ 128*X
    omega
  have hXN : X ≤ N := by omega
  have hNe : Real.exp 1000 ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right (max L 1) ⌈Real.exp 1000⌉₊).trans (htX.trans hXN))
  have hNp : 0 < (N:ℝ) := (Real.exp_pos _).trans_le hNe
  have hL : L ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (htX.trans hXN))
  have hR : (X:ℝ)^(9/10:ℝ) = (B:ℝ) := by
    simp only [X,B,Nat.cast_pow]
    rw [← Real.rpow_natCast_mul (by positivity) 10 (9/10:ℝ)]
    rw [show ((10:ℕ):ℝ)*(9/10:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast]
  have hNpowlo : 2*(B:ℝ) ≤ (N:ℝ)^(9/10:ℝ) := calc
    _ ≤ (4*(X:ℝ))^(9/10:ℝ) := by
      rw [Real.mul_rpow (by norm_num) hXP.le,hR]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        (2:ℝ) = (4:ℝ)^(1/2:ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
        _ ≤ (4:ℝ)^(9/10:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNmin) (by norm_num)
  have hNpowhi : (N:ℝ)^(9/10:ℝ) ≤ 128*(B:ℝ) := calc
    _ ≤ (128*(X:ℝ))^(9/10:ℝ) :=
      Real.rpow_le_rpow hNp.le (by exact_mod_cast hNmax) (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hXP.le,hR]
      have he : (128:ℝ)^(9/10:ℝ) ≤ 128 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (show (1:ℝ) ≤ 128 by norm_num) (show (9/10:ℝ) ≤ 1 by norm_num)
      exact mul_le_mul_of_nonneg_right he (by positivity)
  let S := Ioc (j*B) ((j+1)*B)
  refine ⟨N,S,hL,hNe,?_,?_⟩
  · intro a ha
    obtain ⟨hal,hau⟩ := Finset.mem_Ioc.mp ha
    have ht2 : 2*a ≤ N := Nat.mul_le_mul_left 2 hau
    have hstart : start N ≤ (a:ℝ) := by
      have haL : (j:ℝ)*(B:ℝ) < (a:ℝ) := by exact_mod_cast hal
      have he := short_width hNp
      change ((2*((j+1)*B):ℕ):ℝ)/2-start N = _ at he
      push_cast at he
      linarith only [he,haL,hNpowlo]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hstart⟩,ht2⟩
  · exact (show (N:ℝ)^(9/10:ℝ)/10^8 ≤ (B:ℝ)/4 by
      linarith [show 0 ≤ (B:ℝ) by positivity]).trans hmass

end TriangleRefuteN05b

namespace TriangleRefuteN05b

theorem growth {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    (N:ℝ)*(Real.log (N:ℝ))^3 ≤ ((N:ℝ)^(9/10:ℝ)/10^15)^2 := by
  let x : ℝ := N
  let s := Real.log x
  have hx : 0 < x := (Real.exp_pos _).trans_le hN
  have hs : 1000 ≤ s := (Real.le_log_iff_exp_le hx).mpr hN
  have hs0 : 0 < s := by linarith
  have h10 : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  have hlog : Real.log s ≤ s/10+8 := by
    have he := Real.log_le_sub_one_of_pos (show 0 < s/10 by positivity)
    rw [Real.log_div hs0.ne' (by norm_num)] at he
    linarith
  have hpow : x * s^3 * 10^30 ≤ x^(9/5:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).mp
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul hx.ne' (by positivity),
      Real.log_pow,Real.log_pow,Real.log_rpow hx]
    change s + (3:ℕ)*Real.log s + (30:ℕ)*Real.log 10 ≤ (9/5:ℝ)*s
    norm_num
    linarith only [hlog,h10,hs]
  have hexp : (x^(9/10:ℝ))^2 = x^(9/5:ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le (9/10:ℝ) 2]
    norm_num
  change x * s^3 ≤ (x^(9/10:ℝ)/10^15)^2
  rw [div_pow,hexp,← pow_mul]
  exact (le_div_iff₀ (by norm_num)).mpr hpow

end TriangleRefuteN05b

namespace TriangleRefuteN05b

open TriangleSupportN05b Finset ArithmeticFunction

noncomputable section

private def slice (N : ℕ) (t m : ℝ) (a b : ℕ) : ℂ :=
  (∫ c in (0:ℝ)..1, (delta N t m c a:ℂ)*(delta N t m c b:ℂ)*character c) -
    phi N t m a * phi N t m b

private def gain (m : ℝ) (a b : ℕ) : ℝ :=
  36 * m^4 * (2/(a:ℝ)) * (2/(b:ℝ))

private theorem quartic {N a b : ℕ} (t m : ℝ)
    (ha : start N ≤ (a:ℝ)) (hb : start N ≤ (b:ℝ))
    (hint : ∀ (r : ℝ) (a b : ℕ), IntervalIntegrable
      (fun c => (delta N t r c a:ℂ)*(delta N t r c b:ℂ)*character c)
      MeasureTheory.volume 0 1) :
    18 * slice N t m a b - 9 * slice N t (2*m) a b + 2 * slice N t (3*m) a b =
      (gain m a b:ℂ) * coeff N t a b := by
  let D (r c : ℝ) := (delta N t r c a:ℂ)*(delta N t r c b:ℂ)*character c
  have hi : (18:ℂ) * (∫ c in (0:ℝ)..1, D m c) -
      9 * (∫ c in (0:ℝ)..1, D (2*m) c) + 2 * (∫ c in (0:ℝ)..1, D (3*m) c) =
      (gain m a b:ℂ) * coeff N t a b := by
    have i1 := (hint m a b).const_mul (18:ℂ)
    have i2 := (hint (2*m) a b).const_mul (9:ℂ)
    have i3 := (hint (3*m) a b).const_mul (2:ℂ)
    unfold coeff
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3]
    apply intervalIntegral.integral_congr
    intro c _
    simp only [delta, ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb), gain]
    push_cast
    ring
  have hj : (18:ℂ) * (phi N t m a * phi N t m b) -
      9 * (phi N t (2*m) a * phi N t (2*m) b) +
      2 * (phi N t (3*m) a * phi N t (3*m) b) = 0 := by
    unfold phi
    push_cast
    ring
  unfold slice
  rw [← hi]
  unfold D
  linear_combination -hj

private theorem gain_lower {N a b : ℕ} (ha : a ∈ window N) (hb : b ∈ window N)
    {x : ℝ} (hx : 1/8 ≤ x) :
    1/10^6 ≤ gain (Real.sqrt (N:ℝ) / 32) a b * x := by
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp (mem_filter.mp ha).1
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp (mem_filter.mp hb).1
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha₁
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb₁
  have haa : 1 ≤ (N:ℝ) / a := (one_le_div ha0).mpr (by exact_mod_cast ha₂)
  have hbb : 1 ≤ (N:ℝ) / b := (one_le_div hb0).mpr (by exact_mod_cast hb₂)
  have hp := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le haa hbb)
    (show 0 ≤ x by linarith)
  unfold gain
  rw [div_pow, show Real.sqrt (N:ℝ) ^ 4 = (N:ℝ)^2 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hx, hp]

private def region (N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (window N).sigma fun a => (Icc 1 (N - a)).filter (fun b : ℕ => start N ≤ (b:ℝ))

private theorem region_mem {N : ℕ} {i : Σ _ : ℕ, ℕ} (hi : i ∈ region N) :
    i.1 ∈ window N ∧ i.2 ∈ window N ∧ i.1 + i.2 ≤ N := by
  obtain ⟨ha, hb⟩ := mem_sigma.mp hi
  have haU := (mem_Icc.mp (mem_filter.mp ha).1).2
  obtain ⟨hbI,hbL⟩ := mem_filter.mp hb
  obtain ⟨hb',hbU⟩ := mem_Icc.mp hbI
  exact ⟨ha, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb', by omega⟩, hbL⟩, by omega⟩

private theorem total_quartic (N : ℕ) (t m : ℝ)
    (hint : ∀ (m : ℝ) (a b : ℕ), IntervalIntegrable
      (fun c => (delta N t m c a:ℂ)*(delta N t m c b:ℂ)*character c)
      MeasureTheory.volume 0 1) :
    18 * Q N t m - 9 * Q N t (2*m) + 2 * Q N t (3*m) =
      ∑ i ∈ region N, ((vonMangoldt i.1 * vonMangoldt i.2 * gain m i.1 i.2 : ℝ):ℂ) *
        coeff N t i.1 i.2 := by
  unfold region Q
  rw [sum_sigma]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have h := quartic (a:=a) (b:=b) t m (mem_filter.mp ha).2 (mem_filter.mp hb).2 hint
  unfold slice at h
  push_cast
  linear_combination (vonMangoldt a:ℂ) * (vonMangoldt b:ℂ) * h

theorem combine {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (t : ℝ) (S : Finset ℕ)
    (hs : ∀ a ∈ S, a ∈ TriangleSupportN05b.window N ∧ 2*a ≤ N)
    (hc : (N:ℝ)^(9/10:ℝ)/10^8 ≤ ∑ a ∈ S, ArithmeticFunction.vonMangoldt a)
    (z : ℂ) (hz : ‖z‖=1)
    (hl : ∀ a ∈ TriangleSupportN05b.window N, ∀ b ∈ TriangleSupportN05b.window N, a+b ≤ N → 1/8 ≤ (z*coeff N t a b).re)
    (hint : ∀ (m : ℝ) (a b : ℕ), IntervalIntegrable
      (fun c => (delta N t m c a:ℂ)*(delta N t m c b:ℂ)*character c)
      MeasureTheory.volume 0 1) :
    ∃ m:ℝ, 0 ≤ m ∧ m ≤ Real.sqrt (N:ℝ)/8 ∧
      ((N:ℝ)^(9/10:ℝ)/10^15)^2 ≤ ‖Q N t m‖ := by
  let m := Real.sqrt (N:ℝ) / 32
  let U : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun _ => S)
  let f (i : Σ _ : ℕ, ℕ) := vonMangoldt i.1 * vonMangoldt i.2
  have hsub : U ⊆ region N := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sigma.mp hi
    obtain ⟨ha', haU⟩ := hs _ ha
    obtain ⟨hb', hbU⟩ := hs _ hb
    exact mem_sigma.mpr ⟨ha', mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hb').1).1, by omega⟩, (mem_filter.mp hb').2⟩⟩
  have hfn : ∀ i, 0 ≤ f i := fun i => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hmain : (∑ a ∈ S, vonMangoldt a)^2 * (1/10^6:ℝ) ≤
      ‖18 * Q N t m - 9 * Q N t (2*m) + 2 * Q N t (3*m)‖ := by
    rw [total_quartic N t m hint]
    conv_rhs => rw [← one_mul ‖_‖, ← hz, ← norm_mul]
    apply le_trans _ (Complex.re_le_norm _)
    rw [mul_sum, Complex.re_sum]
    calc
      _ = (∑ i ∈ U, f i) * (1/10^6:ℝ) := by
        unfold U f
        rw [sq, sum_mul_sum, sum_sigma]
      _ ≤ (∑ i ∈ region N, f i) * (1/10^6:ℝ) :=
        mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hfn i)) (by positivity)
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        obtain ⟨ha,hb,hab⟩ := region_mem hi
        rw [mul_left_comm z, Complex.re_ofReal_mul, mul_assoc _ (gain m _ _)]
        exact mul_le_mul_of_nonneg_left (gain_lower ha hb (hl _ ha _ hb hab)) (hfn i)
  have hN0 := (Real.exp_pos _).trans_le hN
  have hm : 0 < m := by unfold m; positivity
  by_contra! h
  have h1 := h m hm.le (by unfold m; linarith [Real.sqrt_nonneg (N:ℝ)])
  have h2 := h (2*m) (by positivity) (by unfold m; linarith [Real.sqrt_nonneg (N:ℝ)])
  have h3 := h (3*m) (by positivity) (by unfold m; linarith [Real.sqrt_nonneg (N:ℝ)])
  have hu := (norm_add_le (18 * Q N t m - 9 * Q N t (2*m)) (2 * Q N t (3*m))).trans
    (add_le_add_left (norm_sub_le (18 * Q N t m) (9 * Q N t (2*m))) _)
  simp only [norm_mul, Complex.norm_ofNat] at hu
  have hsq := pow_le_pow_left₀ (by positivity) hc 2
  linarith only [hmain, hu, hsq, h1, h2, h3, sq_nonneg ((N:ℝ)^(9/10:ℝ))]

end

end TriangleRefuteN05b

namespace TriangleRefuteN05b
open Filter TriangleSupportN05b

theorem witness (rh : RiemannHypothesis) (j : ℕ) :
    ∃ (N : ℕ) (t m : ℝ), j ≤ N ∧ Real.exp 1000 ≤ (N:ℝ) ∧
    (N:ℝ)^(1/4:ℝ) < t ∧ riemannZeta ((1/2:ℂ)+Complex.I*(t:ℂ))=0 ∧
    0 ≤ m ∧ m ≤ Real.sqrt (start N)/4 ∧ (N:ℝ)*(Real.log (N:ℝ))^3 ≤ ‖Q N t m‖ := by
  obtain ⟨N,S,hj,hN,hs,hc⟩ := short_mass j
  obtain ⟨t,ht,_,hz⟩ := TriangleZeroN05b.short_zeros rh
    (le_max_left (Real.exp 20) ((N:ℝ)^(1/4:ℝ)+1))
  obtain ⟨z,hz',hl⟩ := lower hN t
  obtain ⟨m,hm,hu,hq⟩ := combine hN t S hs hc z hz' hl (integrable_delta N t)
  have hle : (N:ℝ) ≤ 4 * start N := by
    linarith [(start_bounds hN).2.1,Nat.cast_nonneg (α:=ℝ) N]
  have h := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at h
  exact ⟨N,t,m,hj,hN,(lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans ht),
    hz,hm,by linarith,(growth hN).trans hq⟩

theorem refute_single (rh : RiemannHypothesis)
    (hlim : ∀ N : ℕ → ℕ, ∀ t m : ℕ → ℝ,
      Tendsto N atTop atTop → (∀ j, 16 ≤ N j) →
      (∀ j, 0 ≤ m j ∧ (N j:ℝ)^(1/4:ℝ) < t j ∧
        riemannZeta ((1/2:ℂ)+Complex.I*(t j:ℂ))=0) →
      (∀ j, m j ≤ Real.sqrt (start (N j))/4) →
      Tendsto (fun j => ‖Q (N j) (t j) (m j)‖ / ((N j:ℝ)*(Real.log (N j:ℝ))^3)) atTop (nhds 0)) :
    False := by
  choose N t m hj hN ht hz hm hu hq using witness rh
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun j =>
    (eventually_ge_atTop j).mono fun k hk => hk.trans (hj k)
  have h := hlim N t m hNt (fun j => (start_bounds (hN j)).1)
    (fun j => ⟨hm j,ht j,hz j⟩) hu
  obtain ⟨j,hj⟩ := ((tendsto_order.1 h).2 1 zero_lt_one).exists
  have hn : 0 < (N j:ℝ) := (Real.exp_pos _).trans_le (hN j)
  have hl : 0 < Real.log (N j:ℝ) :=
    (show (0:ℝ) < 1000 by norm_num).trans_le ((Real.le_log_iff_exp_le hn).mpr (hN j))
  have hd : 0 < (N j:ℝ)*(Real.log (N j:ℝ))^3 := by positivity
  exact (hq j).not_gt (by simpa only [one_mul] using (div_lt_iff₀ hd).mp hj)

end TriangleRefuteN05b

theorem Conjectures.Cuts.Refuteda87b96c2a4b6186e7ad8d2a : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℕ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j : ℝ) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := ((Nseq j : ℝ) / 2) * (1 - Real.rpow (Nseq j : ℝ) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let diffQ : ℕ → ℂ := fun j =>
      let N : ℕ := Nseq j
      let Nr : ℝ := (N : ℝ)
      let x0 : ℝ := (Nr / 2) * (1 - Real.rpow Nr (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (Nr / 2)
      let saw : ℝ → ℝ := fun y => y - (⌊y + 1 / 2⌋ : ℝ)
      let cexpR : ℝ → ℝ → ℂ := fun x t => Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))
      let delta : ℝ → ℕ → ℝ := fun c a =>
        let ar : ℝ := (a : ℝ)
        if ar < x0 then 0 else
          (-2 / Real.sqrt ar) * (∑ idx : Fin (nseq j),
            mseq j idx * (cexpR ar (γseq j idx - δgrid * saw (γseq j idx / δgrid - c)) -
                          cexpR ar (γseq j idx)).re) +
          (2 / ar) * (∑ idx : Fin (nseq j),
            (mseq j idx) ^ 2 * (1 - Real.cos ((-δgrid * saw (γseq j idx / δgrid - c)) * Real.log ar)))
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) * cexpR y (γseq j idx)
      let aM1 : ℝ → ℝ := fun a =>
        let θ : ℝ := δgrid * Real.log a
        if θ - 2 * Real.pi = 0 then 1
        else Real.sin ((θ - 2 * Real.pi) / 2) / ((θ - 2 * Real.pi) / 2)
      let φ : ℕ → ℂ := fun a => -(1 / (Real.sqrt (a : ℝ) : ℂ)) * (aM1 (a : ℝ) : ℂ) * Z (2 * (a : ℝ) / Nr)
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        ∑ b ∈ (Finset.Icc 1 (N - a)).filter (fun b : ℕ => x0 ≤ (b : ℝ)),
          (ArithmeticFunction.vonMangoldt a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) *
            ((∫ c in (0 : ℝ)..1,
                (delta c a : ℂ) * (delta c b : ℂ) *
                  Complex.exp (-4 * Real.pi * Complex.I * (c : ℂ))) -
             φ a * φ b)
    Filter.Tendsto
      (fun j : ℕ => ‖diffQ j‖ / ((Nseq j : ℝ) * (Real.log (Nseq j : ℝ)) ^ 3))
      Filter.atTop (nhds 0)) := by
  intro h
  apply TriangleRefuteN05b.refute_single riemannHypothesis
  intro N t m hN h16 hz hm
  have h₀ := h riemannHypothesis N (fun _ => 1) (fun j _ => t j) (fun j _ => m j)
    hN h16 (fun j _ => hz j) (fun j => by simpa only [Fin.sum_univ_one,TriangleSupportN05b.start] using hm j)
  simp only [TriangleRefuteN05b.Q,TriangleRefuteN05b.delta,TriangleRefuteN05b.phi,TriangleRefuteN05b.aM1,TriangleRefuteN05b.cexpR,TriangleRefuteN05b.character,TriangleRefuteN05b.lin,
    TriangleRefuteN05b.B,TriangleRefuteN05b.saw,TriangleRefuteN05b.δ,TriangleSupportN05b.window,TriangleSupportN05b.start,Fin.sum_univ_one] at h₀ ⊢
  exact h₀
