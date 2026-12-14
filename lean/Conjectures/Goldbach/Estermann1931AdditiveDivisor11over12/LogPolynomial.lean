import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open Finset intervalIntegral MeasureTheory
namespace Estermann
noncomputable section

private theorem sum_shift_endpoints (g : ℝ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    g 1 + ∑ n ∈ Ico 1 M, g (↑(n+1)) = ∑ n ∈ Icc 1 M, g (n:ℝ) := by
  rw [Icc_eq_cons_Ioc hM, sum_cons]
  congr 1
  rw [sum_Ico_add' (fun n : ℕ => g (n:ℝ)) 1 M 1, Ico_add_one_add_one_eq_Ioc]

private theorem sum_integral_error {g : ℝ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hmono : MonotoneOn g (Set.Icc 1 (M:ℝ))) (h0 : g 1 = 0) :
    |∑ n ∈ Icc 1 M, g n - ∫ x in (1:ℝ)..M, g x| ≤ g M := by
  have hlo := MonotoneOn.sum_le_integral_Ico (f:=g) hM (by simpa using hmono)
  have hhi := MonotoneOn.integral_le_sum_Ico (f:=g) hM (by simpa using hmono)
  rw [Nat.cast_one] at hlo hhi
  have hleft := sum_shift_endpoints g hM
  rw [h0,zero_add] at hleft
  rw [hleft] at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr hhi), Icc_eq_cons_Ico hM, sum_cons]
  linarith

theorem sum_neg_quarter {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Icc 1 M, (n:ℝ)^(-(1/4):ℝ) ≤ 2*(M:ℝ)^(3/4:ℝ) := by
  let g : ℝ → ℝ := fun x => x^(-(1/4):ℝ)
  have hanti : AntitoneOn g (Set.Icc (↑(1:ℕ):ℝ) M) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by norm_num)
  have h := AntitoneOn.sum_le_integral_Ico (f:=g) hM hanti
  have hsum := sum_shift_endpoints g hM
  dsimp [g] at h hsum
  rw [integral_rpow (Or.inl (by norm_num)), Nat.cast_one,
      show -(1/4:ℝ)+1 = 3/4 by norm_num, Real.one_rpow] at h
  rw [Real.one_rpow] at hsum
  linarith [Real.rpow_nonneg (Nat.cast_nonneg M) (3/4:ℝ)]

private theorem integral_log_sq {M : ℝ} (hM : 1 ≤ M) :
    (∫ x in (1:ℝ)..M, (Real.log x)^2) =
        M*((Real.log M)^2-2*Real.log M+2)-2 := by
  let F : ℝ → ℝ := fun x => x*((Real.log x)^2-2*Real.log x+2)
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (1:ℝ) M) :
      HasDerivAt F ((Real.log x)^2) x := by
    rw [Set.uIcc_of_le hM] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx.1).ne'
    have hd := Real.hasDerivAt_log hx0
    have h := (hasDerivAt_id x).mul (((hd.pow 2).sub (hd.const_mul 2)).add_const 2)
    convert h using 1
    · dsimp [F]; rfl
    · simp only [id_eq,Pi.sub_apply,Pi.pow_apply]
      field_simp
      ring
  have hc : ContinuousOn (fun x : ℝ => (Real.log x)^2) (Set.uIcc 1 M) := by
    rw [Set.uIcc_of_le hM]
    apply ContinuousOn.pow
    exact Real.continuousOn_log.mono (fun x hx => by simp; linarith [hx.1])
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc.intervalIntegrable
  simpa only [F,Real.log_one,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_add,one_mul]
    using hi

/-- Summing a quadratic polynomial in log n preserves its leading coefficient. -/
theorem sum_log_polynomial (a b c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |(∑ n ∈ Icc 1 M, (a*(Real.log n)^2+b*Real.log n+c)) -
       (M:ℝ)*(a*(Real.log M)^2+(b-2*a)*Real.log M+(c-b+2*a))| ≤
          C*(M:ℝ)^(3/4:ℝ) := by
  refine ⟨18*|a|+5*|b|+1, by positivity, ?_⟩
  intro M hM
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hmp : 0 < (M:ℝ) := lt_of_lt_of_le zero_lt_one hm
  have hmono : MonotoneOn Real.log (Set.Icc 1 (M:ℝ)) := by
    intro x hx y _ hxy
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one hx.1) hxy
  have hsqmono : MonotoneOn (fun x : ℝ => (Real.log x)^2) (Set.Icc 1 (M:ℝ)) := by
    intro x hx y hy hxy
    have hl := hmono hx hy hxy
    have h0 := Real.log_nonneg hx.1
    dsimp
    gcongr
  have he1 := sum_integral_error hM hmono Real.log_one
  have he2 := sum_integral_error hM hsqmono (by simp)
  rw [integral_log,Real.log_one,one_mul,sub_zero] at he1
  rw [integral_log_sq hm] at he2
  let E1 := (∑ n ∈ Icc 1 M, Real.log n) - (M:ℝ)*(Real.log M-1)
  let E2 := (∑ n ∈ Icc 1 M, (Real.log n)^2) - (M:ℝ)*((Real.log M)^2-2*Real.log M+2)
  have h1 : |E1| ≤ Real.log M + 1 := by
    dsimp [E1]
    apply abs_le.mpr
    obtain ⟨L,U⟩ := abs_le.mp he1
    constructor <;> linarith
  have h2 : |E2| ≤ (Real.log M)^2+2 := by
    dsimp [E2]
    apply abs_le.mpr
    obtain ⟨L,U⟩ := abs_le.mp he2
    constructor <;> linarith
  have hlog := Real.log_le_rpow_div hmp.le (by norm_num : (0:ℝ)<1/4)
  have hpow := Real.one_le_rpow hm (by norm_num : (0:ℝ)≤3/4)
  have h14 := Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/4:ℝ) ≤ 3/4)
  have h12 := Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (1/2:ℝ) ≤ 3/4)
  have hlg : Real.log M ≤ 4*(M:ℝ)^(1/4:ℝ) := by linarith
  have hlgs : (Real.log M)^2 ≤ 16*(M:ℝ)^(1/2:ℝ) := calc
    _ ≤ (4*(M:ℝ)^(1/4:ℝ))^2 := by have hp := Real.log_nonneg hm; gcongr
    _ = _ := by rw [mul_pow,← Real.rpow_mul_natCast hmp.le]; norm_num
  have he1' : |E1| ≤ 5*(M:ℝ)^(3/4:ℝ) := by linarith only [h1,hlg,h14,hpow]
  have he2' : |E2| ≤ 18*(M:ℝ)^(3/4:ℝ) := by linarith only [h2,hlgs,h12,hpow]
  have hs : (∑ n ∈ Icc 1 M, (a*(Real.log n)^2+b*Real.log n+c)) -
        (M:ℝ)*(a*(Real.log M)^2+(b-2*a)*Real.log M+(c-b+2*a)) = a*E2+b*E1 := by
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc]
    simp [E1,E2]; ring
  rw [hs]
  calc
    _ ≤ |a*E2|+|b*E1| := abs_add_le .. 
    _ ≤ |a| *(18*(M:ℝ)^(3/4:ℝ))+|b| *(5*(M:ℝ)^(3/4:ℝ)) := by
      rw [abs_mul,abs_mul]
      gcongr
    _ ≤ _ := by nlinarith only [hpow]

end
end Estermann
