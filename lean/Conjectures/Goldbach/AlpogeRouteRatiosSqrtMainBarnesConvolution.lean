import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution.Vertical
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution.Transform
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.MellinPairing

/- Community beta integral and Mellin pairing: GouBetaIoi.beta_integrable,
GouBetaIoi.beta_eq_gamma and GouMellinPairing.pairing, from
GouRatiosPointwiseContinuation/{BetaIoi,MellinPairing}.lean at ca836ea2d268954b0af1fd9d3669466f6a5edf3d. -/
open Complex SqrtBarnes MeasureTheory

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution : (by
  classical
  exact
    ∀ z : ℂ, 0 < z.re → z.re ≤ 1/8 →
      let σ := (1+z.re)/2
      let s := fun y : ℝ => (σ : ℂ)+(y : ℂ)*Complex.I
      let t := fun y : ℝ => 1+z-s y
      let f := fun y : ℝ => Complex.Gamma (s y+1/2)*Complex.Gamma (t y+1/2)*
        Complex.Gamma (1-s y)*Complex.Gamma (1-t y)/
        (Complex.Gamma (z+2)*Complex.Gamma (1-z))
      MeasureTheory.Integrable f ∧
        (∫ y : ℝ, f y)/((2*Real.pi : ℝ) : ℂ) = ((Real.pi/8 : ℝ) : ℂ)) := by
  intro z hz hz' σ s t f
  let v := σ+1/2
  have hv : 1 ≤ v := by dsimp only [v,σ]; linarith
  have hv0 : 0 < v := by linarith
  have hv' : v < 3/2 := by dsimp only [v,σ]; linarith
  have hc (y : ℝ) : (((1-v:ℝ):ℂ)+(y:ℂ)*I)+(z+1) = line v (y+z.im) := by
    apply Complex.ext <;> simp [line,v,σ] <;> ring
  have hvshift : (((1-v:ℝ):ℂ)+(z+1)).re = v := by
    simp [v,σ]
    ring
  have hG : VerticalIntegrable (mellin (twist z)) (1-v) := by
    have hi := ((pair_integrable hv hv').comp_add_right z.im).div_const (Gamma (3/2))
    apply hi.congr
    exact Filter.Eventually.of_forall fun y => by
      change pair (line v (y+z.im)) = mellin (twist z) (((1-v:ℝ):ℂ)+(y:ℂ)*I)
      rw [(transformed_twist (z:=z) (by rw [hc,line_re]; exact hv0)
        (by rw [hc,line_re]; exact hv')).2,hc]
  have hm := GouMellinPairing.pairing v base (twist z)
    (transformed (a:=(v:ℂ)) (by simpa using hv0) (by simpa using hv')).1
    (transformed_twist (z:=z) (a:=((1-v:ℝ):ℂ)) (by rw [hvshift]; exact hv0)
      (by rw [hvshift]; exact hv')).1 hG (fun x hx => twist_cont z hx)
  let D := Gamma (z+2)*Gamma (1-z)
  have hD1 : Gamma (z+2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hD2 : Gamma (1-z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hD : D ≠ 0 := mul_ne_zero hD1 hD2
  have hk : Gamma (3/2:ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid (y : ℝ) : mellin base (line v y)*mellin (twist z) (1-line v y) =
      f y*(D/(Gamma (3/2))^2) := by
    have es : line v y = s y+1/2 := by
      dsimp only [line,v,s]; push_cast; ring
    have et : 1-line v y+(z+1) = t y+1/2 := by rw [es]; dsimp only [t]; ring
    have hr : (1-line v y+(z+1)).re = v := by simp [line,v,σ]; ring
    rw [(transformed (a:=line v y) (by simpa using hv0) (by simpa using hv')).2,
      (transformed_twist (z:=z) (a:=1-line v y) (by rw [hr]; exact hv0) (by rw [hr]; exact hv')).2,et,es]
    dsimp only [pair,f,D]
    rw [show (3/2:ℂ)-(s y+1/2)=1-s y by ring,show (3/2:ℂ)-(t y+1/2)=1-t y by ring]
    field_simp [hD1,hD2,hk] <;> ring
  change ((1/(2*Real.pi):ℝ):ℂ)*(∫ y : ℝ, mellin base (line v y)*mellin (twist z) (1-line v y)) = _ at hm
  simp_rw [hid] at hm
  rw [integral_mul_const,beta_product z hz hz',gamma_factor] at hm
  let J := ∫ y : ℝ, f y
  have heq : J/(2*(Real.pi:ℂ))*(D/((Real.pi:ℂ)/4))=D/2 := by
    push_cast at hm
    change 1/(2*(Real.pi:ℂ))*(J*(D/((Real.pi:ℂ)/4))) = D/2 at hm
    convert hm using 1 <;> ring
  have hmain : (∫ y : ℝ, f y)/((2*Real.pi:ℝ):ℂ) = ((Real.pi/8:ℝ):ℂ) := by
    push_cast
    change J/(2*(Real.pi:ℂ)) = (Real.pi:ℂ)/8
    calc
      _ = (J/(2*(Real.pi:ℂ))*(D/((Real.pi:ℂ)/4)))/(D/((Real.pi:ℂ)/4)) :=
        (mul_div_cancel_right₀ _ (div_ne_zero hD (div_ne_zero hp (by norm_num)))).symm
      _ = _ := by rw [heq]; field_simp [hp,hD] <;> ring
  refine ⟨?_,hmain⟩
  by_contra h
  rw [integral_undef h,zero_div] at hmain
  exact (show ((Real.pi/8:ℝ):ℂ) ≠ 0 by exact_mod_cast (ne_of_gt (show 0 < Real.pi/8 by positivity))) hmain.symm

