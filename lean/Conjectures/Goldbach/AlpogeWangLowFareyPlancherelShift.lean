import Mathlib
open MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace
theorem Conjectures.Goldbach.AlpogeWangLowFareyPlancherelShift : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let FT (ψ : ℝ → ℂ) : ℝ → ℂ := FourierTransform.fourier ψ
    ∀ (ψ : ℝ → ℂ), ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
      ∀ (X : ℝ), 0 < X → ∀ f : ℤ,
        (∫ β : ℝ, e ((f : ℝ) * β) * (((X^2 * ‖FT ψ (-X * β)‖^2 : ℝ)) : ℂ)) =
          (X : ℂ) * (∫ y : ℝ, ψ y * star (ψ (y + (f : ℝ) / X)))) := by
  classical
  intro e FT ψ hψ hc X hX f
  let s := (f:ℝ)/X
  let G := hc.toSchwartzMap (hψ.of_le le_top)
  have hc' : HasCompactSupport (fun y => ψ (y+s)) := hc.comp_homeomorph (Homeomorph.addRight s)
  have hs' : ContDiff ℝ ⊤ (fun y => ψ (y+s)) := by fun_prop
  let V := hc'.toSchwartzMap (hs'.of_le le_top)
  let g := fun u:ℝ => e (-(s*u)) * ((‖FT ψ u‖^2:ℝ):ℂ)
  have shift (u:ℝ) : 𝓕 V u = e (s*u) • FT ψ u := by
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) ψ s) u
    change 𝓕 (ψ ∘ fun v:ℝ => v+s) u = (Real.fourierChar (inner ℝ s u) : Circle) • FT ψ u at h
    change 𝓕 (ψ ∘ fun v:ℝ => v+s) u = _
    convert h using 1
    change e (s*u) * _ = ((Real.fourierChar (inner ℝ s u)):ℂ) * _
    rw [Real.inner_apply]
    rfl
  have ch (r:ℝ) : starRingEnd ℂ (e r) = e (-r) := by
    dsimp only [e]
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring_nf
  have hp : (∫ u:ℝ, g u) = ∫ y:ℝ, ψ y * star (ψ (y+s)) := by
    convert SchwartzMap.integral_inner_fourier_fourier V G using 1
    apply integral_congr_ae
    filter_upwards with u
    rw [shift,inner_smul_left,show 𝓕 G u = FT ψ u from rfl,inner_self_eq_norm_sq_to_K,ch]
    simp only [g,Complex.ofReal_pow]
    rfl
    simp only [RCLike.inner_apply]
    rfl
  calc
    _ = ∫ β:ℝ, (X:ℂ)^2 * g (-X*β) := by
      apply integral_congr_ae
      filter_upwards with β
      dsimp only [g]
      rw [show -(s*(-X*β)) = (f:ℝ)*β by dsimp only [s]; field_simp <;> ring]
      push_cast
      ring
    _ = (X:ℂ)^2 * (|(-X)⁻¹| • ∫ u:ℝ,g u) := by rw [integral_const_mul,Measure.integral_comp_mul_left]
    _ = _ := by
      rw [hp,abs_inv,abs_neg,abs_of_pos hX,Complex.real_smul,Complex.ofReal_inv]
      change (X:ℂ)^2 * ((X:ℂ)⁻¹ * _) = (X:ℂ) * _
      have hx : (X:ℂ) ≠ 0 := by exact_mod_cast hX.ne'
      rw [←mul_assoc,pow_two,mul_assoc _ _ (X:ℂ)⁻¹,mul_inv_cancel₀ hx,mul_one]