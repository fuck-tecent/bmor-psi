import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MainAnalytic
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerCrude
import Conjectures.Goldbach.GouSquareTwistedReciprocalRatios.Zeta.RiemannZetaPoleAndBounds
open scoped Topology
open Complex Set
open GouMainAnalytic
namespace GouZetaCrude
noncomputable section

theorem zeta_large_bound : ∃ C:ℝ, 0<C ∧ ∀ z:ℂ, 1/2≤z.re → z.re≤3/2 → 2≤|z.im| →
    ‖riemannZeta z‖≤C*(|z.im|+2)^2 := by
  obtain ⟨C0,hC0,h0⟩ := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_critical_strip_le (ε:=1) (by norm_num)
  obtain ⟨C1,hC1,h1⟩ := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_re_ge_one_le
  refine ⟨max C0 C1, lt_max_of_lt_left hC0,?_⟩
  intro z hz0 hz1 hy
  by_cases hz:z.re≤1
  · have hh:=h0 ⟨by linarith,hz⟩ (by linarith : 1≤|z.im|)
    rw [Complex.re_add_im] at hh
    calc
      _ ≤ C0*(|z.im|+2)^((1-z.re)/2+1) := hh
      _ ≤ max C0 C1*(|z.im|+2)^(2:ℝ) := by
        apply mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := by rw [Real.rpow_two]
  · have hh:=h1 (le_of_not_ge hz) hy
    rw [Complex.re_add_im] at hh
    have hlog : Real.log (|z.im|+2)≤(|z.im|+2)^2 := by
      have hh:=Real.log_le_sub_one_of_pos (by positivity : 0 < |z.im|+2)
      nlinarith [abs_nonneg z.im]
    exact hh.trans (mul_le_mul (le_max_right _ _) hlog (Real.log_nonneg (by linarith)) (by positivity))

theorem zetaReg_large_bound : ∃ C:ℝ, 0<C ∧ ∀ z:ℂ, 1/2≤z.re → z.re≤3/2 → 2≤|z.im| →
    ‖zetaReg z‖≤C*(1+|z.im|)^3 := by
  obtain ⟨C,hC,hZ⟩ := zeta_large_bound
  refine ⟨4*C,by positivity,?_⟩
  intro z hz0 hz1 hy
  have hz0' : z≠0 := by intro he; norm_num [he] at hz0
  have hz1' : z≠1 := by intro he; norm_num [he] at hy
  have he : zetaReg z=(z-1)*riemannZeta z := by
    simpa [R,Z,GouReciprocalKernel.finiteEuler] using R_eq 1 hz0' hz1'
  have hn : ‖z-1‖≤1+|z.im| := by
    have hh:=Complex.norm_le_abs_re_add_abs_im (z-1)
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at hh
    have ha : |z.re-1|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  rw [he,norm_mul]
  calc
    _ ≤ (1+|z.im|)*(C*(|z.im|+2)^2) := mul_le_mul hn (hZ z hz0 hz1 hy) (norm_nonneg _) (by positivity)
    _ ≤ (1+|z.im|)*(C*(2*(1+|z.im|))^2) := by
      gcongr
      have hh:=abs_nonneg z.im
      linarith
    _ = _ := by ring

theorem zetaReg_bound : ∃ C:ℝ, 0<C ∧ ∀ z:ℂ, 1/2≤z.re → z.re≤3/2 →
    ‖zetaReg z‖≤C*(1+|z.im|)^3 := by
  obtain ⟨L,hL,hlarge⟩ := zetaReg_large_bound
  let S : Set ℂ := Icc (1/2:ℝ) (3/2) ×ℂ Icc (-2:ℝ) 2
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn zetaReg S := by
    intro z hz
    have hn : z≠0 := by intro he; have hh:=hz.1.1; norm_num [he] at hh
    exact (zetaReg_analytic hn).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hc
  let K : ℝ := max 1 (max M L)
  have hK1 : 1≤K := le_max_left _ _
  have hKM : M≤K := (le_max_left M L).trans (le_max_right _ _)
  have hKL : L≤K := (le_max_right M L).trans (le_max_right _ _)
  refine ⟨K,by linarith,?_⟩
  intro z hz0 hz1
  by_cases hy:2≤|z.im|
  · exact (hlarge z hz0 hz1 hy).trans (mul_le_mul_of_nonneg_right hKL (by positivity))
  · have hys : |z.im|≤2 := (lt_of_not_ge hy).le
    have hzS : z∈S := ⟨⟨hz0,hz1⟩,abs_le.mp hys⟩
    calc
      _ ≤ M := hM z hzS
      _ ≤ K := hKM
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith [abs_nonneg z.im]))

end
end GouZetaCrude
