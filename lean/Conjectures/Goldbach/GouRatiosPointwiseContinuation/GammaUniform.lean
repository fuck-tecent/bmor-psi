import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GammaCrude
open scoped Topology
open Complex Set
namespace GouGammaUniform
noncomputable section

theorem gamma_continuousAt {z:ℂ} (hz:0<z.re) : ContinuousAt Complex.Gamma z := by
  have hd : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    have hh:=congrArg Complex.re hn
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    have hnn : (0:ℝ)≤n := Nat.cast_nonneg n
    linarith
  exact hd.continuousAt

theorem gamma_weighted_bounds : ∃ K:ℝ, 0<K ∧ ∀ z:ℂ,
    1/8≤z.re → z.re≤7/8 →
    ‖Complex.Gamma z‖*Real.exp (Real.pi/2*|z.im|)≤K*(1+|z.im|) ∧
    ‖(Complex.Gamma z)⁻¹‖*Real.exp (-(Real.pi/2)*|z.im|)≤K*(1+|z.im|) := by
  obtain ⟨c,C,hc,hcC,hG⟩ := GouGammaCrude.gamma_strip_bounds
  have hC : 0<C := hc.trans_le hcC
  let S : Set ℂ := Icc (1/8:ℝ) (7/8) ×ℂ Icc (-1:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hgc : ContinuousOn Complex.Gamma S := by
    intro z hz
    exact (gamma_continuousAt (by linarith [hz.1.1])).continuousWithinAt
  have hgic : ContinuousOn (fun z:ℂ=>(Complex.Gamma z)⁻¹) S := by
    intro z hz
    exact ((gamma_continuousAt (by linarith [hz.1.1])).inv₀
      (Complex.Gamma_ne_zero_of_re_pos (by linarith [hz.1.1]))).continuousWithinAt
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn hgc
  obtain ⟨L,hL⟩ := hS.exists_bound_of_continuousOn hgic
  let K := max 1 (max C (max c⁻¹ (max (|M| *Real.exp (Real.pi/2)) |L|)))
  have hK1 : 1≤K := le_max_left _ _
  have hKC : C≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKc : c⁻¹≤K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKM : |M| *Real.exp (Real.pi/2)≤K := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKL : |L|≤K := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨K,by linarith,?_⟩
  intro z hz0 hz1
  have hpos : 0<‖Complex.Gamma z‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  by_cases hy : 1≤|z.im|
  · have hh:=hG z hz0 hz1 hy
    have he : Real.exp (-(Real.pi/2)*|z.im|)*Real.exp (Real.pi/2*|z.im|)=1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2 <;> ring
    constructor
    · calc
        _ ≤ (C*Real.exp (-(Real.pi/2)*|z.im|)*|z.im|)*Real.exp (Real.pi/2*|z.im|) := mul_le_mul_of_nonneg_right hh.2 (Real.exp_pos _).le
        _ = C*|z.im| := by
          calc
            _ = C*|z.im| *(Real.exp (-(Real.pi/2)*|z.im|)*Real.exp (Real.pi/2*|z.im|)) := by ring
            _ = _ := by rw [he,mul_one]
        _ ≤ K*|z.im| := mul_le_mul_of_nonneg_right hKC (abs_nonneg _)
        _ ≤ _ := by nlinarith
    · have hlow : c*Real.exp (-(Real.pi/2)*|z.im|)≤‖Complex.Gamma z‖*|z.im| := (div_le_iff₀ (by linarith : 0 < |z.im|)).mp hh.1
      rw [norm_inv]
      have hi : ‖Complex.Gamma z‖⁻¹*Real.exp (-(Real.pi/2)*|z.im|)≤c⁻¹*|z.im| := by
        rw [inv_mul_eq_div,inv_mul_eq_div]
        apply (div_le_div_iff₀ hpos hc).mpr
        nlinarith
      exact hi.trans ((mul_le_mul_of_nonneg_right hKc (abs_nonneg _)).trans (by nlinarith))
  · have hzS : z∈S := ⟨⟨hz0,hz1⟩,abs_le.mp (lt_of_not_ge hy).le⟩
    constructor
    · calc
        _ ≤ |M| *Real.exp (Real.pi/2) := mul_le_mul ((hM z hzS).trans (le_abs_self M))
          (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos,lt_of_not_ge hy])) (by positivity) (abs_nonneg _)
        _ ≤ K := hKM
        _ ≤ _ := by nlinarith [abs_nonneg z.im]
    · calc
        _ ≤ |L| *1 := mul_le_mul ((hL z hzS).trans (le_abs_self L))
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos,abs_nonneg z.im])) (by positivity) (abs_nonneg _)
        _ ≤ K := by simpa using hKL
        _ ≤ _ := by nlinarith [abs_nonneg z.im]

theorem gamma_near_ratio_bound : ∃ K:ℝ, 0<K ∧ ∀ s a:ℂ,
    1/8≤ s.re → s.re≤7/8 → 1/8≤a.re → a.re≤7/8 → |s.im-a.im|≤1 →
    ‖Complex.Gamma s/Complex.Gamma a‖≤K*(1+|s.im|)^2 := by
  obtain ⟨K,hK,hG⟩ := gamma_weighted_bounds
  refine ⟨2*K^2*Real.exp (Real.pi/2),by positivity,?_⟩
  intro s a hs0 hs1 ha0 ha1 him
  have hs:=hG s hs0 hs1
  have ha:=hG a ha0 ha1
  have hd : |a.im|≤|s.im|+1 := by
    have hh:=abs_add_le s.im (a.im-s.im)
    rw [abs_sub_comm] at hh
    have he : s.im+(a.im-s.im)=a.im := by ring
    rw [he] at hh
    linarith
  have hexp : Real.exp (Real.pi/2*|s.im|)*Real.exp (-(Real.pi/2)*|a.im|)*
      Real.exp (Real.pi/2*(|a.im|-|s.im|))=1 := by
    rw [← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 2 <;> ring
  have he : Real.exp (Real.pi/2*(|a.im|-|s.im|))≤Real.exp (Real.pi/2) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  rw [div_eq_mul_inv,norm_mul]
  calc
    _ = (‖Complex.Gamma s‖*Real.exp (Real.pi/2*|s.im|))*
        (‖(Complex.Gamma a)⁻¹‖*Real.exp (-(Real.pi/2)*|a.im|))*
        Real.exp (Real.pi/2*(|a.im|-|s.im|)) := by
      calc
        _ = (‖Complex.Gamma s‖*‖(Complex.Gamma a)⁻¹‖)*1 := by ring
        _ = _ := by rw [← hexp]; ring
    _ ≤ (K*(1+|s.im|))*(K*(1+|a.im|))*Real.exp (Real.pi/2) := by
      apply mul_le_mul ?_ he (by positivity) (by positivity)
      exact mul_le_mul hs.1 ha.2 (by positivity) (by positivity)
    _ ≤ (K*(1+|s.im|))*(K*(2*(1+|s.im|)))*Real.exp (Real.pi/2) := by gcongr; linarith [abs_nonneg s.im]
    _ = _ := by ring


theorem gamma_norm_bound : ∃ K:ℝ, 0<K ∧ ∀ z:ℂ,
    1/8≤z.re → z.re≤7/8 →
    ‖Complex.Gamma z‖≤K*(1+|z.im|)*Real.exp (-(Real.pi/2)*|z.im|) := by
  obtain ⟨K,hK,hG⟩ := gamma_weighted_bounds
  refine ⟨K,hK,?_⟩
  intro z hz0 hz1
  have hh:=mul_le_mul_of_nonneg_right (hG z hz0 hz1).1 (Real.exp_pos (-(Real.pi/2)*|z.im|)).le
  have he : Real.exp (Real.pi/2*|z.im|)*Real.exp (-(Real.pi/2)*|z.im|)=1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2 <;> ring
  rw [mul_assoc,he,mul_one] at hh
  exact hh

end
end GouGammaUniform
