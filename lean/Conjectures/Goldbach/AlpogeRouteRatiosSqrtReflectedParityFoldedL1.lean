import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityFoldedL1.BetaBound
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityFoldedL1.Ray
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityFoldedL1.Zeta
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityBetaCollapse
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic
open Complex MeasureTheory Set
set_option maxHeartbeats 1600000 in


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityFoldedL1 : (by
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let line := fun (d x : ℝ) => (((1+d)/2 : ℝ) : ℂ)+(x : ℂ)*Complex.I
    let G := fun s t : ℂ =>
      let z := s+t-1
      let R := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/
        (Complex.Gamma s*Complex.Gamma t*(s+t))
      (Real.pi : ℂ) * R * (riemannZeta z*riemannZeta (1+z)/z) *
        ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹) *
        mellin w (s+t+1)
    let A := fun y : ℝ =>
      (∫ x : ℝ, G (line (1/96) x) (line (1/96) (y-x)))/((2*Real.pi : ℝ) : ℂ)
    MeasureTheory.Integrable A ∧
      (∫ y : ℝ, ‖A y‖)/(2*Real.pi) ≤ 53000000) := by
  intro sinc w line G A
  let d : ℝ := 1/96
  let z (y : ℝ) : ℂ := (d:ℂ)+(y:ℂ)*I
  let H (y : ℝ) : ℂ := 1+z y
  let Z (y : ℝ) := riemannZeta (z y)*riemannZeta (1+z y)/z y
  let M (y : ℝ) := mellin w (H y + 1)
  let W (y : ℝ) := Real.exp (-(1/2)*|y|)*‖Z y‖
  have hf : Integrable (fun p : ℝ × ℝ => G (line d p.1) (line d p.2)) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityAnalytic.1
  have hA : Integrable A := by
    have hp := (measurePreserving_prod_sub_swap (volume : Measure ℝ) volume).integrable_comp_of_integrable hf
    exact hp.integral_prod_left.div_const _
  refine ⟨hA, ?_⟩
  have hz := FoldedZeta.zeta_pair_integral_bound (1/2) d (by norm_num) (by norm_num [d]) (by norm_num [d])
  change Integrable W ∧ _ at hz
  have hpoint (y : ℝ) : ‖A y‖ ≤ (7/8*370000)*W y := by
    let h := H y
    have hre : h.re = 1+d := by simp [h,H,z,Complex.mul_re]
    have hlow : 1 < h.re := by rw [hre]; norm_num [d]
    have hup : h.re ≤ 9/8 := by rw [hre]; norm_num [d]
    let s (x : ℝ) := line d x
    let t (x : ℝ) := h - s x
    let F (x : ℝ) := Gamma (s x+1/2)*Gamma (t x+1/2)/h *
      (Gamma (1-s x)/Gamma (t x)+Gamma (1-t x)/Gamma (s x))
    have hc := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityBetaCollapse h hlow hup).2.2
    rw [hre] at hc
    change (∫ x, F x)/((2*Real.pi:ℝ):ℂ) = ∫ u in Ioo 0 1, FoldedIntegral.g h u at hc
    have ht (x : ℝ) : t x = line d (y-x) := by
      dsimp [t,s,line,h,H,z]; push_cast; ring
    have he (x : ℝ) : G (line d x) (line d (y-x)) = F x * (Z y * M y) := by
      rw [← ht]; change G (s x) (t x) = _
      have heq : s x+t x=h := by dsimp [t]; ring
      have heq' : h-1=z y := by dsimp [h,H]; ring
      have hgs : Gamma (s x) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp [s,line,Complex.mul_re,d]; norm_num)
      have hgt : Gamma (t x) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [ht]; simp [line,Complex.mul_re,d]; norm_num)
      dsimp only [G]; rw [heq,heq']
      change _ = (Gamma (s x+1/2)*Gamma (t x+1/2)/h *
        (Gamma (1-s x)/Gamma (t x)+Gamma (1-t x)/Gamma (s x))) * (Z y * M y)
      have hr (v : ℂ) : (Real.pi:ℂ)*(Complex.sin ((Real.pi:ℂ)*v))⁻¹ = Gamma v*Gamma (1-v) := by
        rw [Gamma_mul_Gamma_one_sub,div_eq_mul_inv]
      change (Real.pi:ℂ) * _ * Z y * _ * M y = _
      simp only [div_eq_mul_inv, mul_inv_rev]
      linear_combination (norm := ring_nf)
        (Gamma (s x+1/2)*Gamma (t x+1/2)*h⁻¹*(Gamma (s x))⁻¹*(Gamma (t x))⁻¹*Z y*M y) *
          (hr (s x) + hr (t x))
        + (Gamma (s x+1/2)*Gamma (t x+1/2)*h⁻¹*(Gamma (t x))⁻¹*Gamma (1-s x)*Z y*M y) *
          (inv_mul_cancel₀ hgs)
        + (Gamma (s x+1/2)*Gamma (t x+1/2)*h⁻¹*(Gamma (s x))⁻¹*Gamma (1-t x)*Z y*M y) *
          (inv_mul_cancel₀ hgt)
    have ha : A y = (∫ u in Ioo 0 1, FoldedIntegral.g h u) * (Z y*M y) := by
      change (∫ x : ℝ, G (line d x) (line d (y-x)))/_ = _
      simp_rw [he]; rw [integral_mul_const,← hc]; ring
    have hm : ‖M y‖ ≤ 370000*Real.exp (-(1/2)*|y|) := by
      have hm' := FoldedRay.mellin_bound 20 (1/2) (2+d) y (by norm_num) (by norm_num)
        (by norm_num [d]) (lt_of_lt_of_le (by norm_num) FoldedRay.fourteen_le_radial_rate)
      have heq : H y + 1 = ((2+d:ℝ):ℂ)+(y:ℂ)*I := by dsimp [H,z]; push_cast; ring
      unfold M; rw [heq]; apply hm'.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      convert FoldedRay.mellin_const_le using 1 <;> norm_num [d]
    rw [ha,norm_mul,norm_mul]
    calc
      _ ≤ (7/8)*(‖Z y‖*(370000*Real.exp (-(1/2)*|y|))) :=
        mul_le_mul (FoldedIntegral.beta_integral_bound _ hlow.le)
          (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) (by positivity) (by norm_num)
      _ = _ := by dsimp [W]; ring
  have hi := integral_mono hA.norm (hz.1.const_mul (7/8*370000)) hpoint
  rw [integral_const_mul] at hi
  apply (div_le_iff₀ (by positivity)).mpr
  have hW : (∫ y, W y) ≤ 1020 := hz.2.trans FoldedRay.zeta_const_le
  linarith [Real.pi_gt_d2]
