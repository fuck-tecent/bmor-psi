import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonCoreFI

/-!
# Type II Dispersion S2 2D Poisson: Polar Integral Sandwich and Smoothing Gap
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 3: Exact 2D Jacobian + Polar Integral Sandwich and Smoothing Gap -/

private lemma angCinfLo_eq_zero_of_sin_le {η δ_ang c s : ℝ} (hη : 0 < η) (hs : s ≤ δ_ang) :
    angCinfLo η δ_ang c s = 0 := by
  unfold angCinfLo
  have h2 : stepInf ((s - δ_ang) / η) = 0 :=
    stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  rw [h2, mul_zero]

private lemma wMap_injOn_quadrant {k : ℕ} {z₁ z₂ : GaussianInt} (hΔ : gCross z₁ z₂ ≠ 0) :
    Set.InjOn (wMap k z₁ z₂) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  intro p hp q hq heq
  have h1p := wMap_im_mul_z1 (k := k) hΔ p
  have h1q := wMap_im_mul_z1 (k := k) hΔ q
  have h2p := wMap_im_mul_z2 (k := k) hΔ p
  have h2q := wMap_im_mul_z2 (k := k) hΔ q
  rw [heq] at h1p h2p
  have h4pos : (0 : ℝ) < (4 ^ k : ℝ) := by positivity
  have hp1sq : p.1 ^ 2 = q.1 ^ 2 := mul_left_cancel₀ h4pos.ne' (h1p.symm.trans h1q)
  have hp2sq : p.2 ^ 2 = q.2 ^ 2 := mul_left_cancel₀ h4pos.ne' (h2p.symm.trans h2q)
  have h1 : p.1 = q.1 := by
    have := (sq_eq_sq₀ hp.1.le hq.1.le).mp hp1sq; exact this
  have h2 : p.2 = q.2 := by
    have := (sq_eq_sq₀ hp.2.le hq.2.le).mp hp2sq; exact this
  exact Prod.ext h1 h2

private lemma wMap_hasFDerivAt_and_det {k : ℕ} {z₁ z₂ : GaussianInt} (p : ℝ × ℝ) :
    ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (wMap k z₁ z₂) L p ∧
      L.det = -(4 * (4 ^ k : ℝ) ^ 2 * p.1 * p.2 / (gCross z₁ z₂ : ℝ)) := by
  set c : ℝ := (4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)
  set a11 : ℝ := -2 * c * p.1 * (z₂.re : ℝ)
  set a12 : ℝ := 2 * c * p.2 * (z₁.re : ℝ)
  set a21 : ℝ := 2 * c * p.1 * (z₂.im : ℝ)
  set a22 : ℝ := -2 * c * p.2 * (z₁.im : ℝ)
  let L1 : (ℝ × ℝ) →L[ℝ] ℝ := a11 • ContinuousLinearMap.fst ℝ ℝ ℝ + a12 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L2 : (ℝ × ℝ) →L[ℝ] ℝ := a21 • ContinuousLinearMap.fst ℝ ℝ ℝ + a22 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L1.prod L2
  refine ⟨L, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun q : ℝ × ℝ => c * (q.2 ^ 2 * (z₁.re : ℝ) - q.1 ^ 2 * (z₂.re : ℝ))) L1 p := by
      have hp1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using
          (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hp2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using
          (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hsub := ((hp2.mul_const (z₁.re : ℝ)).sub (hp1.mul_const (z₂.re : ℝ))).const_mul c
      convert hsub using 1
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [L1, a11, a12]; ring
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => c * (q.1 ^ 2 * (z₂.im : ℝ) - q.2 ^ 2 * (z₁.im : ℝ))) L2 p := by
      have hp1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using
          (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hp2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2) ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa [Function.comp_def, Nat.cast_ofNat, pow_one] using
          (hasDerivAt_pow 2 p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have hsub := ((hp1.mul_const (z₂.im : ℝ)).sub (hp2.mul_const (z₁.im : ℝ))).const_mul c
      convert hsub using 1
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [L2, a21, a22]; ring
    exact h1.prodMk h2
  · -- Compute `L.det` via the standard basis `finTwoArrowEquiv`
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b L.toLinearMap 0 0 = a11 := by
      simp [b, LinearMap.toMatrix_apply, L, L1, L2]
    have h01 : LinearMap.toMatrix b b L.toLinearMap 0 1 = a12 := by
      simp [b, LinearMap.toMatrix_apply, L, L1, L2]
    have h10 : LinearMap.toMatrix b b L.toLinearMap 1 0 = a21 := by
      simp [b, LinearMap.toMatrix_apply, L, L1, L2]
    have h11 : LinearMap.toMatrix b b L.toLinearMap 1 1 = a22 := by
      simp [b, LinearMap.toMatrix_apply, L, L1, L2]
    rw [h00, h01, h10, h11]
    by_cases hΔ0 : (gCross z₁ z₂ : ℝ) = 0
    · dsimp only [a11, a12, a21, a22, c]; rw [hΔ0]; simp
    · dsimp only [a11, a12, a21, a22, c]
      have hcr : (z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ) = (gCross z₁ z₂ : ℝ) := by
        unfold gCross; push_cast; rfl
      have hfac : (-2 * ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * p.1 * (z₂.re : ℝ)) *
          (-2 * ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * p.2 * (z₁.im : ℝ)) -
          (2 * ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * p.2 * (z₁.re : ℝ)) *
          (2 * ((4 ^ k : ℝ) / (gCross z₁ z₂ : ℝ)) * p.1 * (z₂.im : ℝ)) =
          -(4 * (4 ^ k : ℝ) ^ 2 * p.1 * p.2 * ((z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ)) /
            (gCross z₁ z₂ : ℝ) ^ 2) := by ring
      rw [hfac, hcr]; field_simp [hΔ0]

/-- Polar-coordinate factorization of `∫ p : ℝ × ℝ, s2Phi(p)` for both `s2PhiLo` (`isHi = false`)
and `s2PhiHi` (`isHi = true`). -/
private lemma s2Phi_integral_polar_eq (isHi : Bool) {k M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm) (hΔ : gCross z₁ z₂ ≠ 0) :
    let radF : ℝ → ℝ := fun r => if isHi then radCinfHi (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2) else radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)
    let angF : ℝ → ℝ := fun θ =>
      let w := if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)
      if 0 < Real.sin θ then w / Real.sqrt (Real.sin θ) else 0
    (∫ p : ℝ × ℝ, (if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂) p) =
      (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) *
        (∫ r in (0 : ℝ)..(Real.sqrt (3 * (M₁ : ℝ))), radF r) *
        ((∫ φ in (0 : ℝ)..(2 * Real.pi),
            angF (φ + Complex.arg (gToComplex z₁)) * angF (φ + Complex.arg (gToComplex z₂))) /
          Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) := by
  intro radF angF
  have hη8 : η ≤ 1 / 8 := by linarith
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hM₀₁R : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hM₁2R : (M₁ : ℝ) ≤ 2 * (M₀ : ℝ) := by exact_mod_cast hM₁2
  have hz₁R : (0 : ℝ) < (z₁.norm : ℝ) := by exact_mod_cast hz₁
  have hz₂R : (0 : ℝ) < (z₂.norm : ℝ) := by exact_mod_cast hz₂
  have hΔR : (gCross z₁ z₂ : ℝ) ≠ 0 := by exact_mod_cast hΔ
  set Φ := if isHi then s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ else s2PhiLo k M₀ M₁ δ_ang η z₁ z₂
  set Q : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)
  -- Step 1: `Φ` vanishes outside `Q`
  have hΦ_zero_out : ∀ p : ℝ × ℝ, p ∉ Q → Φ p = 0 := by
    intro p hp
    have hor : p.1 ≤ 0 ∨ p.2 ≤ 0 := by
      simp only [Q, Set.mem_prod, Set.mem_Ioi, not_and_or, not_lt] at hp; exact hp
    dsimp only [Φ]; cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold s2PhiLo; dsimp only
      rcases hor with h1 | h2
      · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg h1 (by positivity))]; simp
      · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg h2 (by positivity))]; simp
    · simp only [↓reduceIte]; unfold s2PhiHi; dsimp only
      rcases hor with h1 | h2
      · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg h1 (by positivity))]; simp
      · rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg h2 (by positivity))]; simp
  have hΦ_Q : (∫ p : ℝ × ℝ, Φ p) = ∫ p in Q, Φ p := by
    rw [← MeasureTheory.setIntegral_univ]
    exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      MeasurableSet.univ.nullMeasurableSet (Set.subset_univ Q)
      (Filter.Eventually.of_forall fun p hp => hΦ_zero_out p hp.2)
  -- Step 2: Define the pushforward function `G : ℝ × ℝ → ℝ` in `w`-space
  set G : ℝ × ℝ → ℝ := fun w =>
    let wn := w.1 ^ 2 + w.2 ^ 2
    let invR := safeInvSqrt (wn / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)
    let c₁ := (w.1 * (z₁.re : ℝ) - w.2 * (z₁.im : ℝ)) * invR / Real.sqrt (z₁.norm : ℝ)
    let im₁ := w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ)
    let s₁ := im₁ * invR / Real.sqrt (z₁.norm : ℝ)
    let c₂ := (w.1 * (z₂.re : ℝ) - w.2 * (z₂.im : ℝ)) * invR / Real.sqrt (z₂.norm : ℝ)
    let im₂ := w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ)
    let s₂ := im₂ * invR / Real.sqrt (z₂.norm : ℝ)
    let rf := if isHi then radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn else radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn
    let a1 := if isHi then angCinfHi η δ_ang c₁ s₁ else angCinfLo η δ_ang c₁ s₁
    let a2 := if isHi then angCinfHi η δ_ang c₂ s₂ else angCinfLo η δ_ang c₂ s₂
    if 0 < im₁ ∧ 0 < im₂ then
      (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ) * Real.sqrt (im₁ * im₂))) * (rf * a1 * a2)
    else 0
  -- Verify `|det (D wMap p)| * G (wMap p) = Φ p` for all `p ∈ Q`!
  have hjac_pt : ∀ p ∈ Q, |(wMap_hasFDerivAt_and_det (k := k) (z₁ := z₁) (z₂ := z₂) p).choose.det| •
      G (wMap k z₁ z₂ p) = Φ p := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    have hdet := (wMap_hasFDerivAt_and_det (k := k) (z₁ := z₁) (z₂ := z₂) p).choose_spec.2
    rw [smul_eq_mul, hdet, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < 4 * (4 ^ k : ℝ) ^ 2 * p.1 * p.2)]
    have him1 := wMap_im_mul_z1 (k := k) hΔ p
    have him2 := wMap_im_mul_z2 (k := k) hΔ p
    have him1_pos : 0 < (4 ^ k : ℝ) * p.1 ^ 2 := by positivity
    have him2_pos : 0 < (4 ^ k : ℝ) * p.2 ^ 2 := by positivity
    dsimp only [G]
    rw [him1, him2, if_pos ⟨him1_pos, him2_pos⟩]
    have hsq_im : Real.sqrt (((4 ^ k : ℝ) * p.1 ^ 2) * ((4 ^ k : ℝ) * p.2 ^ 2)) = (4 ^ k : ℝ) * p.1 * p.2 := by
      have hrew : ((4 ^ k : ℝ) * p.1 ^ 2) * ((4 ^ k : ℝ) * p.2 ^ 2) = ((4 ^ k : ℝ) * p.1 * p.2) ^ 2 := by ring
      rw [hrew, Real.sqrt_sq (by positivity)]
    rw [hsq_im]
    have hcancel : (4 * (4 ^ k : ℝ) ^ 2 * p.1 * p.2 / |(gCross z₁ z₂ : ℝ)|) *
        (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ) * ((4 ^ k : ℝ) * p.1 * p.2))) = 1 := by
      have hne1 : |(gCross z₁ z₂ : ℝ)| ≠ 0 := abs_ne_zero.mpr hΔR
      have hne2 : (4 ^ k : ℝ) ≠ 0 := by positivity
      have hne3 : p.1 ≠ 0 := hp1.ne'
      have hne4 : p.2 ≠ 0 := hp2.ne'
      field_simp [hne1, hne2, hne3, hne4]
    rw [← mul_assoc, hcancel, one_mul]
    -- Now check that on support of `rf * a1 * a2`, `stepInf (p.j / B_min_j) = 1`!
    set wn := (wMap k z₁ z₂ p).1 ^ 2 + (wMap k z₁ z₂ p).2 ^ 2
    set invR := safeInvSqrt (wn / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ)
    set c₁ := ((wMap k z₁ z₂ p).1 * (z₁.re : ℝ) - (wMap k z₁ z₂ p).2 * (z₁.im : ℝ)) * invR / Real.sqrt (z₁.norm : ℝ)
    set s₁ := (4 ^ k : ℝ) * p.1 ^ 2 * invR / Real.sqrt (z₁.norm : ℝ)
    set c₂ := ((wMap k z₁ z₂ p).1 * (z₂.re : ℝ) - (wMap k z₁ z₂ p).2 * (z₂.im : ℝ)) * invR / Real.sqrt (z₂.norm : ℝ)
    set s₂ := (4 ^ k : ℝ) * p.2 ^ 2 * invR / Real.sqrt (z₂.norm : ℝ)
    by_cases h0 : (if isHi then radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn else radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn) *
        (if isHi then angCinfHi η δ_ang c₁ s₁ else angCinfLo η δ_ang c₁ s₁) *
        (if isHi then angCinfHi η δ_ang c₂ s₂ else angCinfLo η δ_ang c₂ s₂) = 0
    · rw [h0]
      dsimp only [Φ]; cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        unfold s2PhiLo; dsimp only
        dsimp only [wn, invR, c₁, s₁, c₂, s₂] at h0
        rw [h0]; simp
      · simp only [↓reduceIte] at h0 ⊢
        unfold s2PhiHi; dsimp only
        dsimp only [wn, invR, c₁, s₁, c₂, s₂] at h0
        rw [h0]; simp
    · -- All three factors are nonzero, so `wn > (1 - η) M₀ / 2 ≥ M₁ / 8` and `s₁, s₂ > δ_ang / 2`!
      have hrad_ne : radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn ≠ 0 := by
        intro hrad0; apply h0
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hle : radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn ≤ radCinfHi (M₀ : ℝ) (M₁ : ℝ) η wn :=
            (radCinfLo_le_radBump hM₀R (by exact_mod_cast hM₀₁) hη hη8).trans
              (radBump_le_radCinfHi hM₀R (by exact_mod_cast hM₀₁) hη hη8)
          have hnn : 0 ≤ radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn := by
            unfold radCinfLo; exact mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)
          rw [show radCinfLo (M₀ : ℝ) (M₁ : ℝ) η wn = 0 by linarith]; simp
        · simp only [↓reduceIte, hrad0, zero_mul]
      have hwn_gt : (1 - η) * ((M₀ : ℝ) / 2) < wn := by
        by_contra hle; push Not at hle; exact hrad_ne (radCinfHi_eq_zero_of_le hM₀R hη hle)
      have hwn_ge : (M₁ : ℝ) / 8 ≤ wn := by
        have h78 : (7 / 8 : ℝ) * ((M₀ : ℝ) / 2) ≤ (1 - η) * ((M₀ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hwn_pos : 0 < wn := by linarith
      have hinvR_eq : invR = (Real.sqrt wn)⁻¹ := by
        dsimp only [invR]
        rw [safeInvSqrt_eq_of_ge ((le_div_iff₀ hM₁R).mpr (by linarith)), Real.sqrt_div hwn_pos.le]
        have h1 : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
        have h2 : Real.sqrt wn ≠ 0 := (Real.sqrt_pos.mpr hwn_pos).ne'
        field_simp [h1, h2]
      have hsin_gt : ∀ (c s : ℝ), (if isHi then angCinfHi η δ_ang c s else angCinfLo η δ_ang c s) ≠ 0 →
          δ_ang - η < s := by
        intro c s hne
        by_contra hle; push Not at hle
        apply hne
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact angCinfLo_eq_zero_of_sin_le hη (by linarith)
        · simp only [↓reduceIte]
          exact angCinfHi_eq_zero_of_sin_le hη hle
      have hs1_gt : δ_ang - η < s₁ := hsin_gt c₁ s₁ (by intro hs0; apply h0; rw [hs0]; simp)
      have hs2_gt : δ_ang - η < s₂ := hsin_gt c₂ s₂ (by intro hs0; apply h0; rw [hs0]; simp)
      have hstep_one : ∀ (b : ℝ) (z : GaussianInt), 0 < b → 0 < z.norm →
          δ_ang - η < (4 ^ k : ℝ) * b ^ 2 * invR / Real.sqrt (z.norm : ℝ) →
          stepInf (b / (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ))) = 1 := by
        intro b z hb hz hsgt
        have hzR : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hz
        rw [hinvR_eq] at hsgt
        have hs_ge : δ_ang / 2 ≤ (4 ^ k : ℝ) * b ^ 2 / (Real.sqrt wn * Real.sqrt (z.norm : ℝ)) := by
          have : (4 ^ k : ℝ) * b ^ 2 * (Real.sqrt wn)⁻¹ / Real.sqrt (z.norm : ℝ) =
              (4 ^ k : ℝ) * b ^ 2 / (Real.sqrt wn * Real.sqrt (z.norm : ℝ)) := by ring
          linarith
        have h4b : (δ_ang / 2) * (Real.sqrt wn * Real.sqrt (z.norm : ℝ)) ≤ (4 ^ k : ℝ) * b ^ 2 :=
          (le_div_iff₀ (by positivity)).mp hs_ge
        have hsq : (Real.sqrt (δ_ang / 16) * (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) / (2 ^ k : ℝ)) ^ 2 ≤ b ^ 2 := by
          have h4eq : ((2 ^ k : ℝ) ^ 2) = (4 ^ k : ℝ) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hrp : (((M₀ : ℝ) * (z.norm : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt ((M₀ : ℝ) * (z.norm : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), hrp, h4eq, div_le_iff₀ (by positivity)]
          have hsqrt_le : Real.sqrt ((M₀ : ℝ) * (z.norm : ℝ)) ≤ 4 * (Real.sqrt wn * Real.sqrt (z.norm : ℝ)) := by
            rw [Real.sqrt_mul hM₀R.le]
            have hM_le : (M₀ : ℝ) ≤ 16 * wn := by
              have : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
              linarith
            have hsr : Real.sqrt (M₀ : ℝ) ≤ 4 * Real.sqrt wn := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]
              exact Real.sqrt_le_sqrt (by linarith)
            exact (mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _)
          have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ δ_ang / 16)
          have hnn : 0 ≤ δ_ang * (Real.sqrt wn * Real.sqrt (z.norm : ℝ)) := by positivity
          linarith
        have hge := (sq_le_sq₀ (by positivity) hb.le).mp hsq
        exact stepInf_eq_one_of_ge ((one_le_div (by positivity)).mpr hge)
      have hq1 := hstep_one p.1 z₁ hp1 hz₁ hs1_gt
      have hq2 := hstep_one p.2 z₂ hp2 hz₂ hs2_gt
      dsimp only [Φ]; cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold s2PhiLo; dsimp only; rw [hq1, hq2, mul_one, mul_one]
      · simp only [↓reduceIte]
        unfold s2PhiHi; dsimp only; rw [hq1, hq2, mul_one, mul_one]
  -- Step 3: Apply `integral_image_eq_integral_abs_det_fderiv_smul`!
  have himg_eq : (∫ w in (wMap k z₁ z₂) '' Q, G w) = ∫ p in Q, Φ p := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      MeasureTheory.volume (measurableSet_Ioi.prod measurableSet_Ioi)
      (fun p _ => (wMap_hasFDerivAt_and_det (k := k) (z₁ := z₁) (z₂ := z₂) p).choose_spec.1.hasFDerivWithinAt)
      (wMap_injOn_quadrant hΔ) G
    rw [hch]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hjac_pt
  -- Step 4: `G` vanishes outside `(wMap k z₁ z₂) '' Q`!
  have hG_eq_univ : (∫ w : ℝ × ℝ, G w) = ∫ w in (wMap k z₁ z₂) '' Q, G w := by
    rw [← MeasureTheory.setIntegral_univ]
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      MeasurableSet.univ.nullMeasurableSet (Set.subset_univ _)
      (Filter.Eventually.of_forall fun w ⟨_, hnot⟩ => ?_)
    dsimp only [G]
    by_cases him : 0 < w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ) ∧ 0 < w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ)
    · exfalso; apply hnot
      set b₁ := Real.sqrt ((w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ)) / (4 ^ k : ℝ))
      set b₂ := Real.sqrt ((w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ)) / (4 ^ k : ℝ))
      refine ⟨(b₁, b₂), ⟨Real.sqrt_pos.mpr (div_pos him.1 (by positivity)),
                         Real.sqrt_pos.mpr (div_pos him.2 (by positivity))⟩, ?_⟩
      have hb1_sq : (4 ^ k : ℝ) * b₁ ^ 2 = w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ) := by
        dsimp only [b₁]; rw [Real.sq_sqrt (div_nonneg him.1.le (by positivity))]
        field_simp [(by positivity : (4 ^ k : ℝ) ≠ 0)]
      have hb2_sq : (4 ^ k : ℝ) * b₂ ^ 2 = w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ) := by
        dsimp only [b₂]; rw [Real.sq_sqrt (div_nonneg him.2.le (by positivity))]
        field_simp [(by positivity : (4 ^ k : ℝ) ≠ 0)]
      have hcr : (z₁.re : ℝ) * (z₂.im : ℝ) - (z₁.im : ℝ) * (z₂.re : ℝ) = (gCross z₁ z₂ : ℝ) := by
        unfold gCross; push_cast; rfl
      ext
      · dsimp only [wMap]
        have h1 : (4 ^ k : ℝ) * (b₂ ^ 2 * (z₁.re : ℝ) - b₁ ^ 2 * (z₂.re : ℝ)) =
            ((4 ^ k : ℝ) * b₂ ^ 2) * (z₁.re : ℝ) - ((4 ^ k : ℝ) * b₁ ^ 2) * (z₂.re : ℝ) := by ring
        rw [div_mul_eq_mul_div, h1, hb1_sq, hb2_sq]
        have hnum : (w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ)) * (z₁.re : ℝ) -
            (w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ)) * (z₂.re : ℝ) = w.1 * (gCross z₁ z₂ : ℝ) := by
          rw [← hcr]; ring
        rw [hnum, mul_div_cancel_right₀ _ hΔR]
      · dsimp only [wMap]
        have h2 : (4 ^ k : ℝ) * (b₁ ^ 2 * (z₂.im : ℝ) - b₂ ^ 2 * (z₁.im : ℝ)) =
            ((4 ^ k : ℝ) * b₁ ^ 2) * (z₂.im : ℝ) - ((4 ^ k : ℝ) * b₂ ^ 2) * (z₁.im : ℝ) := by ring
        rw [div_mul_eq_mul_div, h2, hb1_sq, hb2_sq]
        have hnum : (w.1 * (z₁.im : ℝ) + w.2 * (z₁.re : ℝ)) * (z₂.im : ℝ) -
            (w.1 * (z₂.im : ℝ) + w.2 * (z₂.re : ℝ)) * (z₁.im : ℝ) = w.2 * (gCross z₁ z₂ : ℝ) := by
          rw [← hcr]; ring
        rw [hnum, mul_div_cancel_right₀ _ hΔR]
    · simp only [him, ↓reduceIte]
  -- Step 5: Compute `∫ w : ℝ × ℝ, G w` in polar coordinates via `integral_comp_polarCoord_symm`!
  rw [hΦ_Q, ← himg_eq, ← hG_eq_univ, ← integral_comp_polarCoord_symm G, polarCoord_target]
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  have hrot : ∀ (r φ : ℝ), 0 < r → ∀ z : GaussianInt, 0 < z.norm →
      let θ := Complex.arg (gToComplex z)
      let nz := Real.sqrt (z.norm : ℝ)
      ((r * Real.cos φ) * (z.re : ℝ) - (r * Real.sin φ) * (z.im : ℝ)) / (r * nz) = Real.cos (φ + θ) ∧
      ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) / (r * nz) = Real.sin (φ + θ) ∧
      ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) = r * nz * Real.sin (φ + θ) := by
    intro r φ hr z hz θ nz
    have hnz_pos : 0 < nz := Real.sqrt_pos.mpr (by exact_mod_cast hz)
    have hne : gToComplex z ≠ 0 := by
      intro h0
      have hre0 : (z.re : ℝ) = 0 := congrArg Complex.re h0
      have him0 : (z.im : ℝ) = 0 := congrArg Complex.im h0
      have hzn0 : (z.norm : ℝ) = 0 := by rw [gnorm_eq]; push_cast; rw [hre0, him0]; ring
      have : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast hz
      linarith
    have hnc : ‖gToComplex z‖ = nz := by
      dsimp only [nz]
      rw [Complex.norm_def, Complex.normSq_apply, gnorm_eq]
      change Real.sqrt ((z.re : ℝ) * (z.re : ℝ) + (z.im : ℝ) * (z.im : ℝ)) =
        Real.sqrt (((z.re ^ 2 + z.im ^ 2 : ℤ) : ℝ))
      push_cast; congr 1; ring
    have hcos_z : (z.re : ℝ) / nz = Real.cos θ := by
      have h1 : (z.re : ℝ) = (gToComplex z).re := rfl
      rw [h1, ← hnc, ← Complex.cos_arg hne]
    have hsin_z : (z.im : ℝ) / nz = Real.sin θ := by
      have h1 : (z.im : ℝ) = (gToComplex z).im := rfl
      rw [h1, ← hnc, ← Complex.sin_arg]
    have h1 : ((r * Real.cos φ) * (z.re : ℝ) - (r * Real.sin φ) * (z.im : ℝ)) / (r * nz) = Real.cos (φ + θ) := by
      rw [Real.cos_add, ← hcos_z, ← hsin_z]; field_simp [hr.ne', hnz_pos.ne']
    have h2 : ((r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ)) / (r * nz) = Real.sin (φ + θ) := by
      rw [Real.sin_add, ← hcos_z, ← hsin_z]; field_simp [hr.ne', hnz_pos.ne']; ring
    have h3 : (r * Real.cos φ) * (z.im : ℝ) + (r * Real.sin φ) * (z.re : ℝ) = r * nz * Real.sin (φ + θ) := by
      rw [← h2]; field_simp [hr.ne', hnz_pos.ne']
    exact ⟨h1, h2, h3⟩
  have hpolar_pt : ∀ (r φ : ℝ), 0 < r →
      r * G (r * Real.cos φ, r * Real.sin φ) =
        (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radF r *
          (angF (φ + θ₁) * angF (φ + θ₂) / Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) := by
    intro r φ hr
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    by_cases hr2 : r ^ 2 ≤ (1 - η) * ((M₀ : ℝ) / 2)
    · have hrad0 : radF r = 0 := by
        dsimp only [radF]
        cases isHi
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hle := (radCinfLo_le_radBump hM₀R hM₀₁R hη hη8 (t := r ^ 2)).trans
            (radBump_le_radCinfHi hM₀R hM₀₁R hη hη8 (t := r ^ 2))
          have hhi0 := radCinfHi_eq_zero_of_le (M₁ := (M₁ : ℝ)) hM₀R hη hr2
          have hnn : 0 ≤ radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2) := by
            unfold radCinfLo; exact mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)
          linarith
        · simp only [↓reduceIte]; exact radCinfHi_eq_zero_of_le hM₀R hη hr2
      rw [hrad0, mul_zero, zero_mul]
      dsimp only [G]; rw [hsq]
      dsimp only [radF] at hrad0
      rw [hrad0]; simp
    · push Not at hr2
      have hr2_ge : (M₁ : ℝ) / 8 ≤ r ^ 2 := by nlinarith
      have hinvR : safeInvSqrt (r ^ 2 / (M₁ : ℝ)) / Real.sqrt (M₁ : ℝ) = r⁻¹ := by
        rw [safeInvSqrt_eq_of_ge ((le_div_iff₀ hM₁R).mpr (by linarith)), Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
        have h1 : Real.sqrt (M₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM₁R).ne'
        field_simp [h1, hr.ne']
      obtain ⟨hc1, hs1, him1⟩ := hrot r φ hr z₁ hz₁
      obtain ⟨hc2, hs2, him2⟩ := hrot r φ hr z₂ hz₂
      dsimp only [G, radF, angF, θ₁, θ₂]
      rw [hsq, hinvR]
      have hc1' : ((r * Real.cos φ) * (z₁.re : ℝ) - (r * Real.sin φ) * (z₁.im : ℝ)) * r⁻¹ / Real.sqrt (z₁.norm : ℝ) =
          Real.cos (φ + Complex.arg (gToComplex z₁)) := by
        rw [← hc1]; ring
      have hc2' : ((r * Real.cos φ) * (z₂.re : ℝ) - (r * Real.sin φ) * (z₂.im : ℝ)) * r⁻¹ / Real.sqrt (z₂.norm : ℝ) =
          Real.cos (φ + Complex.arg (gToComplex z₂)) := by
        rw [← hc2]; ring
      have hs1' : ((r * Real.cos φ) * (z₁.im : ℝ) + (r * Real.sin φ) * (z₁.re : ℝ)) * r⁻¹ / Real.sqrt (z₁.norm : ℝ) =
          Real.sin (φ + Complex.arg (gToComplex z₁)) := by
        rw [← hs1]; ring
      have hs2' : ((r * Real.cos φ) * (z₂.im : ℝ) + (r * Real.sin φ) * (z₂.re : ℝ)) * r⁻¹ / Real.sqrt (z₂.norm : ℝ) =
          Real.sin (φ + Complex.arg (gToComplex z₂)) := by
        rw [← hs2]; ring
      rw [hc1', hc2', hs1', hs2', him1, him2]
      have hpos1_iff : 0 < r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) ↔
          0 < Real.sin (φ + Complex.arg (gToComplex z₁)) :=
        mul_pos_iff_of_pos_left (mul_pos hr (Real.sqrt_pos.mpr hz₁R))
      have hpos2_iff : 0 < r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂)) ↔
          0 < Real.sin (φ + Complex.arg (gToComplex z₂)) :=
        mul_pos_iff_of_pos_left (mul_pos hr (Real.sqrt_pos.mpr hz₂R))
      simp only [hpos1_iff, hpos2_iff]
      by_cases hs : 0 < Real.sin (φ + Complex.arg (gToComplex z₁)) ∧ 0 < Real.sin (φ + Complex.arg (gToComplex z₂))
      · rw [if_pos hs, if_pos hs.1, if_pos hs.2]
        have hden : Real.sqrt (r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) *
            (r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂)))) =
            r * Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) *
              Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₁))) * Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₂))) := by
          have hrew : r * Real.sqrt (z₁.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₁)) *
              (r * Real.sqrt (z₂.norm : ℝ) * Real.sin (φ + Complex.arg (gToComplex z₂))) =
              r ^ 2 * (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) *
              (Real.sin (φ + Complex.arg (gToComplex z₁)) * Real.sin (φ + Complex.arg (gToComplex z₂))) := by ring
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq hr.le, Real.sqrt_mul hs.1.le]; ring
        rw [hden]
        have hne_s1 : Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₁))) ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
        have hne_s2 : Real.sqrt (Real.sin (φ + Complex.arg (gToComplex z₂))) ≠ 0 := (Real.sqrt_pos.mpr hs.2).ne'
        have hne_zz : Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (Real.sqrt_pos.mpr hz₁R) (Real.sqrt_pos.mpr hz₂R))).ne'
        field_simp [hr.ne', hne_s1, hne_s2, hne_zz]
      · rw [if_neg hs]
        rw [not_and_or] at hs
        rcases hs with h1 | h2
        · rw [if_neg h1]; ring
        · rw [if_neg h2]; ring
  -- Step 6: Restrict `Ioi 0` to `Ioc 0 √(3 M₁)`, apply Fubini, and shift `[-π, π]` to `[0, 2π]`
  set R3 := Real.sqrt (3 * (M₁ : ℝ))
  have hR3_pos : 0 < R3 := Real.sqrt_pos.mpr (by positivity)
  have hrad_zero_hi : ∀ r : ℝ, R3 < r → radF r = 0 := by
    intro r hr
    have hr2 : (2 + η) * (M₁ : ℝ) ≤ r ^ 2 := by
      have h1 : 3 * (M₁ : ℝ) < r ^ 2 := by
        have := pow_lt_pow_left₀ hr hR3_pos.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at this
      nlinarith
    dsimp only [radF]
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle := (radCinfLo_le_radBump hM₀R hM₀₁R hη hη8 (t := r ^ 2)).trans
        (radBump_le_radCinfHi hM₀R hM₀₁R hη hη8 (t := r ^ 2))
      have hhi0 := radCinfHi_eq_zero_of_ge (M₀ := (M₀ : ℝ)) hM₁R hη hr2
      have hnn : 0 ≤ radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2) := by
        unfold radCinfLo; exact mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)
      linarith
    · simp only [↓reduceIte]; exact radCinfHi_eq_zero_of_ge hM₁R hη hr2
  have hrestrict : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • G (polarCoord.symm p)) =
      ∫ p in Set.Ioc (0 : ℝ) R3 ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • G (polarCoord.symm p) := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo).nullMeasurableSet
      (Set.prod_mono (fun r hr => hr.1) (fun _ h => h))
      (Filter.Eventually.of_forall fun p ⟨⟨hp1, hp2⟩, hnot⟩ => ?_)
    have hgt : R3 < p.1 := by by_contra hle; push Not at hle; exact hnot ⟨⟨hp1, hle⟩, hp2⟩
    rw [polarCoord_symm_apply, smul_eq_mul, hpolar_pt p.1 p.2 hp1, hrad_zero_hi p.1 hgt]; simp
  -- Show `angF` is continuous everywhere (since `w = 0` for `sin θ ≤ δ_ang / 2`!)
  have hangF_cont : Continuous angF := by
    have hrew : angF = fun θ =>
        (if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) /
          Real.sqrt (max (δ_ang / 2) (Real.sin θ)) := by
      ext θ; dsimp only [angF]
      by_cases hsin : δ_ang / 2 ≤ Real.sin θ
      · rw [if_pos (by linarith), max_eq_right hsin]
      · push Not at hsin
        have hw0 : (if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) = 0 := by
          cases isHi
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact angCinfLo_eq_zero_of_sin_le hη (by linarith)
          · simp only [↓reduceIte]; exact angCinfHi_eq_zero_of_sin_le hη (by linarith)
        rw [hw0, zero_div]; split_ifs <;> simp
    rw [hrew]
    have hnum : Continuous (fun θ => if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) := by
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold angCinfLo
        exact ((stepInf_contDiff 0).continuous.comp (Real.continuous_cos.div_const η)).mul
          ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η))
      · simp only [↓reduceIte]; unfold angCinfHi
        exact ((stepInf_contDiff 0).continuous.comp ((Real.continuous_cos.add continuous_const).div_const η)).mul
          ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η))
    refine hnum.div (Real.continuous_sqrt.comp (continuous_const.max Real.continuous_sin)) (fun θ => ?_)
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne'
  have hradF_cont : Continuous radF := by
    dsimp only [radF]
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold radCinfLo
      exact ((stepCinfLo_contDiff 0 η).continuous.comp (((continuous_pow 2).sub continuous_const).div_const _)).mul
        ((stepCinfLo_contDiff 0 η).continuous.comp ((continuous_const.sub (continuous_pow 2)).div_const _))
    · simp only [↓reduceIte]; unfold radCinfHi
      exact ((stepCinfHi_contDiff 0 η).continuous.comp (((continuous_pow 2).sub continuous_const).div_const _)).mul
        ((stepCinfHi_contDiff 0 η).continuous.comp ((continuous_const.sub (continuous_pow 2)).div_const _))
  have hpol_int : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => p.1 • G (polarCoord.symm p))
      (Set.Ioc (0 : ℝ) R3 ×ˢ Set.Ioo (-Real.pi) Real.pi) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radF p.1 *
          (angF (p.2 + θ₁) * angF (p.2 + θ₂) / Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)))) :=
      (continuous_const.mul (hradF_cont.comp continuous_fst)).mul
        (((hangF_cont.comp (continuous_snd.add continuous_const)).mul
          (hangF_cont.comp (continuous_snd.add continuous_const))).div_const _)
    have hint := (hcont.continuousOn.integrableOn_compact
      (μ := MeasureTheory.volume.prod MeasureTheory.volume)
      ((isCompact_Icc (a := (0 : ℝ)) (b := R3)).prod (isCompact_Icc (a := -Real.pi) (b := Real.pi)))).mono_set
      (Set.prod_mono (fun (r : ℝ) (hr : r ∈ Set.Ioc 0 R3) => ⟨hr.1.le, hr.2⟩)
        (fun (φ : ℝ) (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) => ⟨hφ.1.le, hφ.2.le⟩))
    refine hint.congr_fun (fun p hp => ?_) (measurableSet_Ioc.prod measurableSet_Ioo)
    rw [polarCoord_symm_apply, smul_eq_mul, hpolar_pt p.1 p.2 hp.1.1]
  rw [hrestrict, MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.setIntegral_prod _ hpol_int]
  have hinner : ∀ r ∈ Set.Ioc (0 : ℝ) R3,
      (∫ φ in Set.Ioo (-Real.pi) Real.pi, r • G (polarCoord.symm (r, φ))) =
      (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radF r *
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), angF (φ + θ₁) * angF (φ + θ₂)) /
          Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) := by
    intro r hr
    have hpt : ∀ φ : ℝ, r • G (polarCoord.symm (r, φ)) =
        ((|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radF r /
          Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))) *
          (angF (φ + θ₁) * angF (φ + θ₂)) := fun φ => by
      rw [polarCoord_symm_apply, smul_eq_mul, hpolar_pt r φ hr.1]; ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hper : Function.Periodic (fun φ => angF (φ + θ₁) * angF (φ + θ₂)) (2 * Real.pi) := fun φ => by
      have hper1 : ∀ θ, angF (θ + 2 * Real.pi) = angF θ := fun θ => by
        dsimp only [angF]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only
      rw [show φ + 2 * Real.pi + θ₁ = (φ + θ₁) + 2 * Real.pi by ring,
          show φ + 2 * Real.pi + θ₂ = (φ + θ₂) + 2 * Real.pi by ring, hper1, hper1]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
    rw [hshift]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
      ← intervalIntegral.integral_of_le hR3_pos.le]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Measure bound on the angular transition band on `[0, 2π]`:
`∫_0^{2π} (angCinfHi - angCinfLo)(cos(φ + θ), sin(φ + θ)) dφ ≤ 32 * η`. -/
private lemma integral_angCinf_gap_le {δ_ang η : ℝ} (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4)
    (hη : 0 < η) (hη4 : η ≤ δ_ang / 4) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (angCinfHi η δ_ang (Real.cos (φ + θ)) (Real.sin (φ + θ)) -
       angCinfLo η δ_ang (Real.cos (φ + θ)) (Real.sin (φ + θ)))) ≤ 32 * η := by
  set g : ℝ → ℝ := fun ψ => angCinfHi η δ_ang (Real.cos ψ) (Real.sin ψ) - angCinfLo η δ_ang (Real.cos ψ) (Real.sin ψ)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ => by
    dsimp only [g]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq θ 0
  rw [zero_add] at hshift
  have hcomp : (∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ + θ)) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
    rw [intervalIntegral.integral_comp_add_right g θ, zero_add, add_comm (2 * Real.pi) θ, hshift]
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), g (φ + θ)) ≤ 32 * η
  rw [hcomp]
  -- `g ψ ∈ [0, 1]` and `g ψ = 0` outside two tiny intervals in `[0, 2π]`:
  -- `ψ ∈ [arcsin(δ_ang - η), arcsin(δ_ang + η)] ⊆ [0, π/2]` (width `≤ 4 η`) and
  -- `ψ ∈ [π/2 - 2η, π/2 + 2η]` (width `4 η`) and `ψ ∈ [3π/2 - 2η, 3π/2 + 2η]` (not even needed since sin < 0 there!)
  -- Even cleaner: `g ψ ≠ 0` implies `cos ψ > -η` AND `sin ψ > δ_ang - η > 0`, so `ψ ∈ (0, π/2 + 2η)`!
  -- Specifically on `[0, 2π]`: `g ψ = 0` unless `ψ ∈ [Real.arcsin (δ_ang - η), Real.arcsin (δ_ang + η)]` OR `ψ ∈ [π/2 - 2η, π/2 + 2η]`!
  set a₁ := Real.arcsin (δ_ang - η)
  set a₂ := Real.arcsin (δ_ang + η)
  set S : Set ℝ := Set.Icc a₁ a₂ ∪ Set.Icc (Real.pi / 2 - 2 * η) (Real.pi / 2 + 2 * η)
  have ha1_nn : 0 ≤ a₁ := Real.arcsin_nonneg.mpr (by linarith)
  have ha2_le : a₂ ≤ Real.pi / 3 := by
    have : δ_ang + η ≤ 1 / 2 := by linarith
    have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    calc a₂ ≤ Real.arcsin (1 / 2) := Real.arcsin_le_arcsin (by linarith)
      _ = Real.pi / 6 := by rw [← hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  have ha_diff : a₂ - a₁ ≤ 4 * η := by
    -- By MVT on `sin` on `[a₁, a₂] ⊆ [0, π/3]`, `sin a₂ - sin a₁ = cos ξ * (a₂ - a₁) ≥ (1/2) * (a₂ - a₁)`!
    have ha12 : a₁ ≤ a₂ := Real.arcsin_le_arcsin (by linarith)
    by_cases heq : a₁ = a₂
    · linarith
    · have hlt : a₁ < a₂ := lt_of_le_of_ne ha12 heq
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope Real.sin hlt Real.continuous_sin.continuousOn
        (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
      rw [Real.deriv_sin, Real.sin_arcsin (by linarith) (by linarith),
          Real.sin_arcsin (by linarith) (by linarith)] at hmvt
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos ξ := by
        have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
        rw [← hcos3]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hξ.1]) (by linarith [Real.pi_pos]) (by linarith [hξ.2])
      have h1 : 2 * η = Real.cos ξ * (a₂ - a₁) := by
        have hsub : (δ_ang + η) - (δ_ang - η) = 2 * η := by ring
        rw [hsub] at hmvt
        have hne : a₂ - a₁ ≠ 0 := by linarith
        field_simp [hne] at hmvt; linarith
      nlinarith
  have hg_cont : Continuous g := by
    dsimp only [g]; unfold angCinfHi angCinfLo
    exact (((stepInf_contDiff 0).continuous.comp ((Real.continuous_cos.add continuous_const).div_const η)).mul
      ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η))).sub
      (((stepInf_contDiff 0).continuous.comp (Real.continuous_cos.div_const η)).mul
      ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η)))
  have hg_le_ind : ∀ ψ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), g ψ ≤ Set.indicator S (fun _ => (1 : ℝ)) ψ := by
    intro ψ hψ
    by_cases hmem : ψ ∈ S
    · rw [Set.indicator_of_mem hmem]
      dsimp only [g]
      linarith [angCinfHi_le_one η δ_ang (Real.cos ψ) (Real.sin ψ),
                angCinfLo_nonneg η δ_ang (Real.cos ψ) (Real.sin ψ)]
    · rw [Set.indicator_of_notMem hmem]
      -- Show `g ψ = 0`: either `angCinfHi = 0` or `angCinfLo = 1`!
      have h1 : ψ ∉ Set.Icc a₁ a₂ := fun h => hmem (Or.inl h)
      have h2 : ψ ∉ Set.Icc (Real.pi / 2 - 2 * η) (Real.pi / 2 + 2 * η) := fun h => hmem (Or.inr h)
      by_cases hsin_lo : Real.sin ψ ≤ δ_ang - η
      · dsimp only [g]
        have hhi0 := angCinfHi_eq_zero_of_sin_le (c := Real.cos ψ) hη hsin_lo
        have hlo0 := angCinfLo_eq_zero_of_sin_le (δ_ang := δ_ang) (c := Real.cos ψ) (s := Real.sin ψ) hη (by linarith)
        linarith
      · push Not at hsin_lo
        -- So `Real.sin ψ > δ_ang - η > 0`, which forces `ψ < π`!
        have hψ_lt_pi : ψ < Real.pi := by
          by_contra hge; push Not at hge
          have h1 : 0 ≤ Real.sin (ψ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hψ.2])
          rw [Real.sin_sub_pi] at h1
          linarith
        by_cases hcos_lo : Real.cos ψ ≤ -η
        · dsimp only [g]
          have hhi0 : angCinfHi η δ_ang (Real.cos ψ) (Real.sin ψ) = 0 := by
            unfold angCinfHi
            rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
          have hlo0 : angCinfLo η δ_ang (Real.cos ψ) (Real.sin ψ) = 0 := by
            unfold angCinfLo
            rw [stepInf_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul]
          linarith
        · push Not at hcos_lo
          have hsin2 : η ≤ Real.sin (2 * η) := by
            obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope Real.sin (by linarith : (0 : ℝ) < 2 * η)
              Real.continuous_sin.continuousOn
              (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
            rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero] at hmvt
            have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos ξ := by
              rw [← Real.cos_pi_div_three]
              exact Real.cos_le_cos_of_nonneg_of_le_pi hξ.1.le (by linarith [Real.pi_gt_three])
                (by linarith [hξ.2, Real.pi_gt_three])
            have h1 : Real.sin (2 * η) = Real.cos ξ * (2 * η) := by
              have hne : 2 * η ≠ 0 := by linarith
              field_simp [hne] at hmvt; linarith
            nlinarith
          -- Now `-η < cos ψ`, and `ψ ∈ (0, π)`. Check `ψ < π/2 - 2η`!
          have hψ_lt_half : ψ < Real.pi / 2 - 2 * η := by
            by_contra hge; push Not at hge
            have hgt : Real.pi / 2 + 2 * η < ψ := by
              by_contra hle; push Not at hle; exact h2 ⟨hge, hle⟩
            -- On `[π/2 + 2η, π]`, `cos ψ ≤ cos(π/2 + 2η) = -sin(2η) ≤ -η`!
            have hcos_le : Real.cos ψ ≤ -Real.sin (2 * η) := by
              have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hψ_lt_pi.le hgt.le
              rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1; linarith
            linarith
          -- So `ψ ∈ (0, π/2 - 2η)`: `cos ψ ≥ cos(π/2 - 2η) = sin(2η) ≥ η`!
          have hcos_ge : η ≤ Real.cos ψ := by
            have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hψ.1.le (by linarith [Real.pi_pos]) hψ_lt_half.le
            rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
            linarith
          -- And since `sin ψ > δ_ang - η` on `(0, π/2)`, `a₁ < ψ`, and `ψ ∉ [a₁, a₂]` forces `a₂ < ψ`, hence `δ_ang + η < sin ψ`!
          have ha1_lt : a₁ < ψ := by
            by_contra hle; push Not at hle
            have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hψ.1, Real.pi_pos])
              (by linarith [ha2_le, Real.pi_pos, Real.arcsin_le_arcsin (by linarith : δ_ang - η ≤ δ_ang + η)]) hle
            rw [Real.sin_arcsin (by linarith) (by linarith)] at h1
            linarith
          have ha2_lt : a₂ < ψ := by
            by_contra hle; push Not at hle; exact h1 ⟨ha1_lt.le, hle⟩
          have hsin_ge : δ_ang + η ≤ Real.sin ψ := by
            have ha2_nn : 0 ≤ a₂ := Real.arcsin_nonneg.mpr (by linarith)
            have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) ha2_lt.le
            rw [Real.sin_arcsin (by linarith) (by linarith)] at h1
            exact h1
          -- Therefore `angCinfLo = 1` and `angCinfHi = 1`, so `g ψ = 0`!
          dsimp only [g]
          have hlo1 : angCinfLo η δ_ang (Real.cos ψ) (Real.sin ψ) = 1 := by
            unfold angCinfLo
            rw [stepInf_eq_one_of_ge ((one_le_div hη).mpr hcos_ge),
                stepInf_eq_one_of_ge ((one_le_div hη).mpr (by linarith)), mul_one]
          have hhi1 : angCinfHi η δ_ang (Real.cos ψ) (Real.sin ψ) ≤ 1 := angCinfHi_le_one _ _ _ _
          linarith
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hS_vol : MeasureTheory.volume S ≤ ENNReal.ofReal (8 * η) := by
    calc MeasureTheory.volume S
        ≤ MeasureTheory.volume (Set.Icc a₁ a₂) +
            MeasureTheory.volume (Set.Icc (Real.pi / 2 - 2 * η) (Real.pi / 2 + 2 * η)) :=
          MeasureTheory.measure_union_le _ _
      _ = ENNReal.ofReal (a₂ - a₁) + ENNReal.ofReal ((Real.pi / 2 + 2 * η) - (Real.pi / 2 - 2 * η)) := by
          rw [Real.volume_Icc, Real.volume_Icc]
      _ ≤ ENNReal.ofReal (4 * η) + ENNReal.ofReal (4 * η) := by
          gcongr
          linarith
      _ = ENNReal.ofReal (8 * η) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hS_vol' : MeasureTheory.volume.real S ≤ 8 * η := by
    rw [MeasureTheory.measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_vol).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hint_ind : MeasureTheory.IntegrableOn (Set.indicator S (fun _ => (1 : ℝ))) (Set.Ioc 0 (2 * Real.pi)) := by
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    exact hconst.indicator hS_meas
  have hint_g : MeasureTheory.IntegrableOn g (Set.Ioc 0 (2 * Real.pi)) :=
    (hg_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  calc ∫ ψ in Set.Ioc 0 (2 * Real.pi), g ψ
      ≤ ∫ ψ in Set.Ioc 0 (2 * Real.pi), Set.indicator S (fun _ => (1 : ℝ)) ψ :=
        MeasureTheory.setIntegral_mono_on hint_g hint_ind measurableSet_Ioc hg_le_ind
    _ = ∫ ψ in (Set.Ioc 0 (2 * Real.pi)) ∩ S, (1 : ℝ) := by
        rw [MeasureTheory.setIntegral_indicator hS_meas]
    _ = MeasureTheory.volume.real ((Set.Ioc 0 (2 * Real.pi)) ∩ S) := by simp [Set.univ_inter]
    _ ≤ MeasureTheory.volume.real S := by
        exact MeasureTheory.measureReal_mono Set.inter_subset_right
          (lt_of_le_of_lt hS_vol ENNReal.ofReal_lt_top).ne
    _ ≤ 8 * η := hS_vol'
    _ ≤ 32 * η := by linarith

/-- Master integral sandwich, smoothing gap, and upper bound for `s2PhiLo` and `s2PhiHi`. -/
theorem s2Phi_integral_sandwich_and_gap {k D₀ M₀ M₁ : ℕ} {δ_ang η : ℝ}
    (hD₀ : 1 ≤ D₀) (hM₀ : 1 ≤ M₀) (hM₀₁ : M₀ ≤ M₁) (hM₁2 : M₁ ≤ 2 * M₀)
    (hδ : 0 < δ_ang) (hδ4 : δ_ang ≤ 1 / 4) (hη : 0 < η) (hη4 : η ≤ δ_ang / 4)
    {z₁ z₂ : GaussianInt} (hz₁ : (D₀ : ℤ) ≤ z₁.norm) (hz₂ : (D₀ : ℤ) ≤ z₂.norm)
    (hΔ : gCross z₁ z₂ ≠ 0) :
    (∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p) ≤
      (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ∧
    (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * radIntegral M₀ M₁ * polarDispKernel δ_ang z₁ z₂ ≤
      (∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p) ∧
    (∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p) - (∫ p : ℝ × ℝ, s2PhiLo k M₀ M₁ δ_ang η z₁ z₂ p) ≤
      512 * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ∧
    (∫ p : ℝ × ℝ, s2PhiHi k M₀ M₁ δ_ang η z₁ z₂ p) ≤
      16 * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
  have hη8 : η ≤ 1 / 8 := by linarith
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (hM₀.trans hM₀₁)
  have hM₀₁R : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hz₁_pos : 0 < z₁.norm := by omega
  have hz₂_pos : 0 < z₂.norm := by omega
  have hz₁R : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast hz₁
  have hz₂R : (D₀ : ℝ) ≤ (z₂.norm : ℝ) := by exact_mod_cast hz₂
  have hlo_eq := s2Phi_integral_polar_eq false (k := k) hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_pos hz₂_pos hΔ
  have hhi_eq := s2Phi_integral_polar_eq true (k := k) hM₀ hM₀₁ hM₁2 hδ hδ4 hη hη4 hz₁_pos hz₂_pos hΔ
  dsimp only at hlo_eq hhi_eq
  simp only [Bool.false_eq_true, ↓reduceIte] at hlo_eq
  simp only [↓reduceIte] at hhi_eq
  rw [hlo_eq, hhi_eq]
  set R3 := Real.sqrt (3 * (M₁ : ℝ))
  set R2 := Real.sqrt (2 * (M₁ : ℝ))
  set θ₁ := Complex.arg (gToComplex z₁)
  set θ₂ := Complex.arg (gToComplex z₂)
  set Irad_lo := ∫ r in (0 : ℝ)..R3, radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)
  set Irad_hi := ∫ r in (0 : ℝ)..R3, radCinfHi (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)
  set aLo : ℝ → ℝ := fun θ => if 0 < Real.sin θ then angCinfLo η δ_ang (Real.cos θ) (Real.sin θ) / Real.sqrt (Real.sin θ) else 0
  set aHi : ℝ → ℝ := fun θ => if 0 < Real.sin θ then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) / Real.sqrt (Real.sin θ) else 0
  set Iang_lo := ∫ φ in (0 : ℝ)..(2 * Real.pi), aLo (φ + θ₁) * aLo (φ + θ₂)
  set Iang_hi := ∫ φ in (0 : ℝ)..(2 * Real.pi), aHi (φ + θ₁) * aHi (φ + θ₂)
  set Dzz := Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ))
  have hDzz_ge : Real.sqrt (D₀ : ℝ) ≤ Dzz := by
    dsimp only [Dzz]
    calc Real.sqrt (D₀ : ℝ) = Real.sqrt (Real.sqrt (D₀ : ℝ) * Real.sqrt (D₀ : ℝ)) := by
          rw [Real.mul_self_sqrt hD₀R.le]
      _ ≤ Real.sqrt (Real.sqrt (z₁.norm : ℝ) * Real.sqrt (z₂.norm : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul (Real.sqrt_le_sqrt hz₁R) (Real.sqrt_le_sqrt hz₂R) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hDzz_pos : 0 < Dzz := lt_of_lt_of_le (Real.sqrt_pos.mpr hD₀R) hDzz_ge
  -- Radial integral bounds
  have hR3_nn : 0 ≤ R3 := Real.sqrt_nonneg _
  have hrad_lo_cont : Continuous (fun r : ℝ => radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)) := by
    unfold radCinfLo
    exact ((stepCinfLo_contDiff 0 η).continuous.comp (((continuous_pow 2).sub continuous_const).div_const _)).mul
      ((stepCinfLo_contDiff 0 η).continuous.comp ((continuous_const.sub (continuous_pow 2)).div_const _))
  have hrad_hi_cont : Continuous (fun r : ℝ => radCinfHi (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)) := by
    unfold radCinfHi
    exact ((stepCinfHi_contDiff 0 η).continuous.comp (((continuous_pow 2).sub continuous_const).div_const _)).mul
      ((stepCinfHi_contDiff 0 η).continuous.comp ((continuous_const.sub (continuous_pow 2)).div_const _))
  have hrad_mid_cont : Continuous (fun r : ℝ => radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)) := by
    have hsm_cont : Continuous smoothStep := by
      unfold smoothStep
      have hpiece : Continuous (fun u : ℝ =>
          let t := min 1 (max 0 u)
          t ^ 3 * (10 - 15 * t + 6 * t ^ 2)) := by fun_prop
      convert hpiece using 1
      ext u
      by_cases h0 : u ≤ 0
      · simp [h0]
      · push Not at h0
        by_cases h1 : 1 ≤ u
        · simp [not_le.mpr h0, h1, max_eq_right h0.le, min_eq_left h1]; norm_num
        · push Not at h1
          simp [not_le.mpr h0, not_le.mpr h1, max_eq_right h0.le, min_eq_right h1.le]
    have heq : (fun r : ℝ => radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)) =
        fun r => smoothStep ((r ^ 2 - (M₀ : ℝ) / 2) / ((M₀ : ℝ) / 2)) * smoothStep ((2 * (M₁ : ℝ) - r ^ 2) / (M₁ : ℝ)) := by
      ext r; exact radBump_eq_mul_smoothStep hM₀R hM₀₁R
    rw [heq]
    exact (hsm_cont.comp (((continuous_pow 2).sub continuous_const).div_const _)).mul
      (hsm_cont.comp ((continuous_const.sub (continuous_pow 2)).div_const _))
  have hrad_mid_eq : radIntegral M₀ M₁ = ∫ r in (0 : ℝ)..R3, radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2) := by
    unfold radIntegral
    have hR23 : R2 ≤ R3 := Real.sqrt_le_sqrt (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := R2) (c := R3)
      (hrad_mid_cont.intervalIntegrable 0 R2)
      (hrad_mid_cont.intervalIntegrable R2 R3)]
    have htail : (∫ r in R2..R3, radBump (M₀ : ℝ) (M₁ : ℝ) (r ^ 2)) = 0 := by
      rw [intervalIntegral.integral_of_le hR23]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr2 : 2 * (M₁ : ℝ) ≤ r ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr.1.le 2
        rwa [Real.sq_sqrt (by positivity)] at this
      exact radBump_eq_zero_of_ge hM₀R hM₀₁R hr2
    rw [htail, add_zero]
  have hIrad_sand : Irad_lo ≤ radIntegral M₀ M₁ ∧ radIntegral M₀ M₁ ≤ Irad_hi := by
    rw [hrad_mid_eq]
    exact ⟨intervalIntegral.integral_mono_on hR3_nn (hrad_lo_cont.intervalIntegrable 0 R3)
            (hrad_mid_cont.intervalIntegrable 0 R3)
            (fun r _ => radCinfLo_le_radBump hM₀R hM₀₁R hη hη8),
           intervalIntegral.integral_mono_on hR3_nn (hrad_mid_cont.intervalIntegrable 0 R3)
            (hrad_hi_cont.intervalIntegrable 0 R3)
            (fun r _ => radBump_le_radCinfHi hM₀R hM₀₁R hη hη8)⟩
  have hIrad_lo_nn : 0 ≤ Irad_lo :=
    intervalIntegral.integral_nonneg hR3_nn fun r _ => by
      unfold radCinfLo; exact mul_nonneg (stepCinfLo_nonneg hη hη8 _) (stepCinfLo_nonneg hη hη8 _)
  have hIrad_hi_le : Irad_hi ≤ 2 * Real.sqrt (M₁ : ℝ) := by
    have h1 : Irad_hi ≤ ∫ _ in (0 : ℝ)..R3, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hR3_nn (hrad_hi_cont.intervalIntegrable 0 R3) intervalIntegrable_const
        (fun r _ => by
          unfold radCinfHi
          exact (mul_le_mul (stepCinfHi_le_one hη hη8 _) (stepCinfHi_le_one hη hη8 _)
            (stepCinfHi_nonneg hη hη8 _) zero_le_one).trans_eq (one_mul 1))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
    have hR3_le : R3 ≤ 2 * Real.sqrt (M₁ : ℝ) := by
      dsimp only [R3]; rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg (M₁ : ℝ)]
    exact h1.trans hR3_le
  have hIrad_gap : Irad_hi - Irad_lo ≤ 16 * η * Real.sqrt (M₁ : ℝ) := by
    rw [← intervalIntegral.integral_sub (hrad_hi_cont.intervalIntegrable 0 R3) (hrad_lo_cont.intervalIntegrable 0 R3)]
    have h1 : (∫ r in (0 : ℝ)..R3, radCinfHi (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2) - radCinfLo (M₀ : ℝ) (M₁ : ℝ) η (r ^ 2)) ≤
        ∫ _ in (0 : ℝ)..R3, (8 * η) :=
      intervalIntegral.integral_mono_on hR3_nn
        ((hrad_hi_cont.sub hrad_lo_cont).intervalIntegrable 0 R3) intervalIntegrable_const
        (fun r _ => radCinfHi_sub_radCinfLo_le hη hη8)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hR3_le : R3 ≤ 2 * Real.sqrt (M₁ : ℝ) := by
      dsimp only [R3]; rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      nlinarith [Real.sqrt_nonneg (M₁ : ℝ)]
    have hmul : R3 * (8 * η) ≤ (2 * Real.sqrt (M₁ : ℝ)) * (8 * η) :=
      mul_le_mul_of_nonneg_right hR3_le (by positivity)
    linarith
  -- Angular integral bounds
  have ha_cont : ∀ isHi : Bool, Continuous (if isHi then aHi else aLo) := by
    intro isHi
    have hrew : (if isHi then aHi else aLo) = fun θ =>
        (if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) /
          Real.sqrt (max (δ_ang / 2) (Real.sin θ)) := by
      ext θ
      by_cases hsin : δ_ang / 2 ≤ Real.sin θ
      · cases isHi <;> simp [aHi, aLo, show 0 < Real.sin θ by linarith, max_eq_right hsin]
      · push Not at hsin
        have hw0 : (if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) = 0 := by
          cases isHi
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact angCinfLo_eq_zero_of_sin_le hη (by linarith)
          · simp only [↓reduceIte]; exact angCinfHi_eq_zero_of_sin_le hη (by linarith)
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw0 ⊢
        · simp [aLo, hw0]
        · simp [aHi, hw0]
    rw [hrew]
    have hnum : Continuous (fun θ => if isHi then angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) else angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) := by
      cases isHi
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold angCinfLo
        exact ((stepInf_contDiff 0).continuous.comp (Real.continuous_cos.div_const η)).mul
          ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η))
      · simp only [↓reduceIte]; unfold angCinfHi
        exact ((stepInf_contDiff 0).continuous.comp ((Real.continuous_cos.add continuous_const).div_const η)).mul
          ((stepInf_contDiff 0).continuous.comp ((Real.continuous_sin.sub continuous_const).div_const η))
    exact hnum.div (Real.continuous_sqrt.comp (continuous_const.max Real.continuous_sin))
      (fun θ => (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))).ne')
  have haLo_cont : Continuous aLo := by simpa using ha_cont false
  have haHi_cont : Continuous aHi := by simpa using ha_cont true
  have ha_pt : ∀ θ : ℝ, 0 ≤ aLo θ ∧ aLo θ ≤ polarAngWeight δ_ang θ ∧
      polarAngWeight δ_ang θ ≤ aHi θ ∧ aHi θ ≤ 1 / Real.sqrt (δ_ang / 2) := by
    intro θ
    have hlo_nn : 0 ≤ aLo θ := by
      dsimp only [aLo]; split_ifs
      · exact div_nonneg (angCinfLo_nonneg _ _ _ _) (Real.sqrt_nonneg _)
      · exact le_rfl
    have hlo_le : aLo θ ≤ polarAngWeight δ_ang θ := by
      dsimp only [aLo]; unfold polarAngWeight
      have hind := angCinfLo_le_indicator (η := η) (δ_ang := δ_ang) (c := Real.cos θ) (s := Real.sin θ) hη
      split_ifs with h1 h2 h2
      · rw [if_pos h2] at hind
        exact div_le_div_of_nonneg_right hind (Real.sqrt_nonneg _)
      · rw [if_neg h2] at hind
        have h0 : angCinfLo η δ_ang (Real.cos θ) (Real.sin θ) = 0 :=
          le_antisymm hind (angCinfLo_nonneg _ _ _ _)
        rw [h0, zero_div]
      · positivity
      · exact le_rfl
    have hhi_ge : polarAngWeight δ_ang θ ≤ aHi θ := by
      dsimp only [aHi]; unfold polarAngWeight
      have hind := indicator_le_angCinfHi (η := η) (δ_ang := δ_ang) (c := Real.cos θ) (s := Real.sin θ) hη
      split_ifs with h1 h2 h2
      · rw [if_pos h1] at hind
        exact div_le_div_of_nonneg_right hind (Real.sqrt_nonneg _)
      · exfalso; exact h2 (lt_of_lt_of_le hδ h1.2)
      · exact div_nonneg (angCinfHi_nonneg _ _ _ _) (Real.sqrt_nonneg _)
      · exact le_rfl
    have hhi_le : aHi θ ≤ 1 / Real.sqrt (δ_ang / 2) := by
      dsimp only [aHi]
      split_ifs with hs
      · by_cases hsin : δ_ang / 2 ≤ Real.sin θ
        · calc angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) / Real.sqrt (Real.sin θ)
              ≤ 1 / Real.sqrt (Real.sin θ) := div_le_div_of_nonneg_right (angCinfHi_le_one _ _ _ _) (Real.sqrt_nonneg _)
            _ ≤ 1 / Real.sqrt (δ_ang / 2) := div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt hsin)
        · push Not at hsin
          rw [angCinfHi_eq_zero_of_sin_le hη (by linarith), zero_div]; positivity
      · positivity
    exact ⟨hlo_nn, hlo_le, hhi_ge, hhi_le⟩
  have hpol_int : IntervalIntegrable (fun φ => polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas1 : Measurable (fun φ => polarAngWeight δ_ang (φ + θ₁)) := by
      unfold polarAngWeight
      refine Measurable.ite ?_ (measurable_const.div (Real.continuous_sqrt.comp (Real.continuous_sin.comp (continuous_id.add continuous_const))).measurable) measurable_const
      change MeasurableSet ({φ : ℝ | 0 < Real.cos (φ + θ₁)} ∩ {φ : ℝ | δ_ang ≤ Real.sin (φ + θ₁)})
      exact (measurableSet_lt measurable_const (Real.continuous_cos.comp (continuous_id.add continuous_const)).measurable).inter
        (measurableSet_le measurable_const (Real.continuous_sin.comp (continuous_id.add continuous_const)).measurable)
    have hmeas2 : Measurable (fun φ => polarAngWeight δ_ang (φ + θ₂)) := by
      unfold polarAngWeight
      refine Measurable.ite ?_ (measurable_const.div (Real.continuous_sqrt.comp (Real.continuous_sin.comp (continuous_id.add continuous_const))).measurable) measurable_const
      change MeasurableSet ({φ : ℝ | 0 < Real.cos (φ + θ₂)} ∩ {φ : ℝ | δ_ang ≤ Real.sin (φ + θ₂)})
      exact (measurableSet_lt measurable_const (Real.continuous_cos.comp (continuous_id.add continuous_const)).measurable).inter
        (measurableSet_le measurable_const (Real.continuous_sin.comp (continuous_id.add continuous_const)).measurable)
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    have hbd : ∀ φ, ‖polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)‖ ≤ (1 / Real.sqrt (δ_ang / 2)) ^ 2 := fun φ => by
      have h1 := ha_pt (φ + θ₁)
      have h2 := ha_pt (φ + θ₂)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h1.1.trans h1.2.1) (h2.1.trans h2.2.1)), sq]
      exact mul_le_mul (h1.2.2.1.trans h1.2.2.2) (h2.2.2.1.trans h2.2.2.2) (h2.1.trans h2.2.1) (by positivity)
    exact MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne))
      (hmeas1.mul hmeas2).aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  have hIang_sand : Iang_lo ≤ (∫ φ in (0 : ℝ)..(2 * Real.pi),
      polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)) ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
      polarAngWeight δ_ang (φ + θ₁) * polarAngWeight δ_ang (φ + θ₂)) ≤ Iang_hi := by
    have hcont_lo : Continuous (fun φ => aLo (φ + θ₁) * aLo (φ + θ₂)) :=
      (haLo_cont.comp (continuous_id.add continuous_const)).mul (haLo_cont.comp (continuous_id.add continuous_const))
    have hcont_hi : Continuous (fun φ => aHi (φ + θ₁) * aHi (φ + θ₂)) :=
      (haHi_cont.comp (continuous_id.add continuous_const)).mul (haHi_cont.comp (continuous_id.add continuous_const))
    refine ⟨intervalIntegral.integral_mono_on (by positivity) (hcont_lo.intervalIntegrable 0 (2 * Real.pi)) hpol_int fun φ _ => ?_,
            intervalIntegral.integral_mono_on (by positivity) hpol_int (hcont_hi.intervalIntegrable 0 (2 * Real.pi)) fun φ _ => ?_⟩
    · have h1 := ha_pt (φ + θ₁); have h2 := ha_pt (φ + θ₂)
      exact mul_le_mul h1.2.1 h2.2.1 h2.1 (h1.1.trans h1.2.1)
    · have h1 := ha_pt (φ + θ₁); have h2 := ha_pt (φ + θ₂)
      exact mul_le_mul h1.2.2.1 h2.2.2.1 (h2.1.trans h2.2.1) (h1.1.trans (h1.2.1.trans h1.2.2.1))
  have hIang_lo_nn : 0 ≤ Iang_lo :=
    intervalIntegral.integral_nonneg (by positivity) fun φ _ => mul_nonneg (ha_pt _).1 (ha_pt _).1
  have hIang_hi_le : Iang_hi ≤ 16 / δ_ang := by
    have hcont_hi : Continuous (fun φ => aHi (φ + θ₁) * aHi (φ + θ₂)) :=
      (haHi_cont.comp (continuous_id.add continuous_const)).mul (haHi_cont.comp (continuous_id.add continuous_const))
    have h1 : Iang_hi ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 / δ_ang) :=
      intervalIntegral.integral_mono_on (by positivity) (hcont_hi.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const fun φ _ => by
        have h1 := ha_pt (φ + θ₁); have h2 := ha_pt (φ + θ₂)
        calc aHi (φ + θ₁) * aHi (φ + θ₂) ≤ (1 / Real.sqrt (δ_ang / 2)) * (1 / Real.sqrt (δ_ang / 2)) :=
              mul_le_mul h1.2.2.2 h2.2.2.2 (h2.1.trans (h2.2.1.trans h2.2.2.1)) (by positivity)
          _ = 1 / (δ_ang / 2) := by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]
          _ = 2 / δ_ang := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hmul : (2 * Real.pi) * (2 / δ_ang) ≤ 8 * (2 / δ_ang) := mul_le_mul_of_nonneg_right hpi (by positivity)
    linarith [show 8 * (2 / δ_ang) = 16 / δ_ang by ring]
  have hIang_gap : Iang_hi - Iang_lo ≤ 128 * (η / δ_ang) := by
    have hcont_lo : Continuous (fun φ => aLo (φ + θ₁) * aLo (φ + θ₂)) :=
      (haLo_cont.comp (continuous_id.add continuous_const)).mul (haLo_cont.comp (continuous_id.add continuous_const))
    have hcont_hi : Continuous (fun φ => aHi (φ + θ₁) * aHi (φ + θ₂)) :=
      (haHi_cont.comp (continuous_id.add continuous_const)).mul (haHi_cont.comp (continuous_id.add continuous_const))
    rw [← intervalIntegral.integral_sub (hcont_hi.intervalIntegrable 0 (2 * Real.pi)) (hcont_lo.intervalIntegrable 0 (2 * Real.pi))]
    have hdiff_pt : ∀ θ : ℝ, aHi θ - aLo θ ≤
        (angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) - angCinfLo η δ_ang (Real.cos θ) (Real.sin θ)) / Real.sqrt (δ_ang / 2) := by
      intro θ
      dsimp only [aHi, aLo]
      split_ifs with hs
      · by_cases hsin : δ_ang / 2 ≤ Real.sin θ
        · rw [← sub_div]
          have hsub_nn : 0 ≤ angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) - angCinfLo η δ_ang (Real.cos θ) (Real.sin θ) := by
            have := ha_pt θ; dsimp only [aHi, aLo] at this; simp only [hs, ↓reduceIte] at this
            have hle : angCinfLo η δ_ang (Real.cos θ) (Real.sin θ) / Real.sqrt (Real.sin θ) ≤
                angCinfHi η δ_ang (Real.cos θ) (Real.sin θ) / Real.sqrt (Real.sin θ) := this.2.1.trans this.2.2.1
            have hpos := Real.sqrt_pos.mpr hs
            have := (div_le_div_iff_of_pos_right hpos).mp hle
            linarith
          exact div_le_div_of_nonneg_left hsub_nn (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hsin)
        · push Not at hsin
          have hhi0 := angCinfHi_eq_zero_of_sin_le (c := Real.cos θ) hη (by linarith : Real.sin θ ≤ δ_ang - η)
          have hlo0 := angCinfLo_eq_zero_of_sin_le (δ_ang := δ_ang) (c := Real.cos θ) (s := Real.sin θ) hη (by linarith)
          rw [hhi0, hlo0]; simp
      · have hhi0 := angCinfHi_eq_zero_of_sin_le (c := Real.cos θ) hη (by linarith : Real.sin θ ≤ δ_ang - η)
        have hlo0 := angCinfLo_eq_zero_of_sin_le (δ_ang := δ_ang) (c := Real.cos θ) (s := Real.sin θ) hη (by linarith)
        rw [hhi0, hlo0]; simp
    have hpt_prod : ∀ φ : ℝ, aHi (φ + θ₁) * aHi (φ + θ₂) - aLo (φ + θ₁) * aLo (φ + θ₂) ≤
        (2 / δ_ang) * ((angCinfHi η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁)) -
          angCinfLo η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁))) +
         (angCinfHi η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)) -
          angCinfLo η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)))) := fun φ => by
      have h1 := ha_pt (φ + θ₁); have h2 := ha_pt (φ + θ₂)
      have hd1 := hdiff_pt (φ + θ₁); have hd2 := hdiff_pt (φ + θ₂)
      have hsq : (1 / Real.sqrt (δ_ang / 2)) * (1 / Real.sqrt (δ_ang / 2)) = 2 / δ_ang := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity)]; ring
      have ht1 : (aHi (φ + θ₁) - aLo (φ + θ₁)) * aHi (φ + θ₂) ≤
          (2 / δ_ang) * (angCinfHi η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁)) -
            angCinfLo η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁))) := by
        calc (aHi (φ + θ₁) - aLo (φ + θ₁)) * aHi (φ + θ₂)
            ≤ ((angCinfHi η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁)) -
                angCinfLo η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁))) / Real.sqrt (δ_ang / 2)) *
              (1 / Real.sqrt (δ_ang / 2)) :=
              mul_le_mul hd1 h2.2.2.2 (h2.1.trans (h2.2.1.trans h2.2.2.1))
                (by linarith [h1.2.1.trans h1.2.2.1])
          _ = ((1 / Real.sqrt (δ_ang / 2)) * (1 / Real.sqrt (δ_ang / 2))) *
              (angCinfHi η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁)) -
                angCinfLo η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁))) := by ring
          _ = _ := by rw [hsq]
      have ht2 : aLo (φ + θ₁) * (aHi (φ + θ₂) - aLo (φ + θ₂)) ≤
          (2 / δ_ang) * (angCinfHi η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)) -
            angCinfLo η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂))) := by
        calc aLo (φ + θ₁) * (aHi (φ + θ₂) - aLo (φ + θ₂))
            ≤ (1 / Real.sqrt (δ_ang / 2)) *
              ((angCinfHi η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)) -
                angCinfLo η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂))) / Real.sqrt (δ_ang / 2)) :=
              mul_le_mul (h1.2.1.trans (h1.2.2.1.trans h1.2.2.2)) hd2
                (by linarith [h2.2.1.trans h2.2.2.1]) (by positivity)
          _ = ((1 / Real.sqrt (δ_ang / 2)) * (1 / Real.sqrt (δ_ang / 2))) *
              (angCinfHi η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)) -
                angCinfLo η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂))) := by ring
          _ = _ := by rw [hsq]
      linarith [show aHi (φ + θ₁) * aHi (φ + θ₂) - aLo (φ + θ₁) * aLo (φ + θ₂) =
          (aHi (φ + θ₁) - aLo (φ + θ₁)) * aHi (φ + θ₂) + aLo (φ + θ₁) * (aHi (φ + θ₂) - aLo (φ + θ₂)) by ring]
    have hg1_cont : Continuous (fun φ => angCinfHi η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁)) -
        angCinfLo η δ_ang (Real.cos (φ + θ₁)) (Real.sin (φ + θ₁))) := by
      unfold angCinfHi angCinfLo
      exact ((((stepInf_contDiff 0).continuous.comp (((Real.continuous_cos.comp (continuous_id.add continuous_const)).add continuous_const).div_const η)).mul
        ((stepInf_contDiff 0).continuous.comp (((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub continuous_const).div_const η))).sub
        (((stepInf_contDiff 0).continuous.comp ((Real.continuous_cos.comp (continuous_id.add continuous_const)).div_const η)).mul
        ((stepInf_contDiff 0).continuous.comp (((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub continuous_const).div_const η))))
    have hg2_cont : Continuous (fun φ => angCinfHi η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂)) -
        angCinfLo η δ_ang (Real.cos (φ + θ₂)) (Real.sin (φ + θ₂))) := by
      unfold angCinfHi angCinfLo
      exact ((((stepInf_contDiff 0).continuous.comp (((Real.continuous_cos.comp (continuous_id.add continuous_const)).add continuous_const).div_const η)).mul
        ((stepInf_contDiff 0).continuous.comp (((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub continuous_const).div_const η))).sub
        (((stepInf_contDiff 0).continuous.comp ((Real.continuous_cos.comp (continuous_id.add continuous_const)).div_const η)).mul
        ((stepInf_contDiff 0).continuous.comp (((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub continuous_const).div_const η))))
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      ((hcont_hi.sub hcont_lo).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      (((hg1_cont.add hg2_cont).const_mul (2 / δ_ang)).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      (fun φ _ => hpt_prod φ)
    simp only [Pi.sub_apply, Pi.add_apply] at hmono
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hg1_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
          (hg2_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))] at hmono
    have hgap1 := integral_angCinf_gap_le hδ hδ4 hη hη4 θ₁
    have hgap2 := integral_angCinf_gap_le hδ hδ4 hη hη4 θ₂
    calc _ ≤ (2 / δ_ang) * (32 * η + 32 * η) :=
          hmono.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 128 * (η / δ_ang) := by ring
  -- Combine all 4 conclusions!
  have hpref_nn : 0 ≤ |(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ)) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold polarDispKernel
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hIrad_sand.1 (div_le_div_of_nonneg_right hIang_sand.1 hDzz_pos.le)
        (div_nonneg hIang_lo_nn hDzz_pos.le) (hIrad_lo_nn.trans hIrad_sand.1))
      hpref_nn
    rw [← mul_assoc, ← mul_assoc] at h1
    exact h1
  · unfold polarDispKernel
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul hIrad_sand.2 (div_le_div_of_nonneg_right hIang_sand.2 hDzz_pos.le)
        (div_nonneg (hIang_lo_nn.trans hIang_sand.1) hDzz_pos.le)
        (hIrad_lo_nn.trans (hIrad_sand.1.trans hIrad_sand.2)))
      hpref_nn
    rw [← mul_assoc, ← mul_assoc] at h1
    exact h1
  · have hprod_gap : Irad_hi * Iang_hi - Irad_lo * Iang_lo ≤ 512 * (η / δ_ang) * Real.sqrt (M₁ : ℝ) := by
      have h1 : (Irad_hi - Irad_lo) * Iang_hi ≤ (16 * η * Real.sqrt (M₁ : ℝ)) * (16 / δ_ang) :=
        mul_le_mul hIrad_gap hIang_hi_le (hIang_lo_nn.trans (hIang_sand.1.trans hIang_sand.2)) (by positivity)
      have h2 : Irad_lo * (Iang_hi - Iang_lo) ≤ (2 * Real.sqrt (M₁ : ℝ)) * (128 * (η / δ_ang)) :=
        mul_le_mul ((hIrad_sand.1.trans hIrad_sand.2).trans hIrad_hi_le) hIang_gap
          (by linarith [hIang_sand.1.trans hIang_sand.2]) (by positivity)
      have hid : Irad_hi * Iang_hi - Irad_lo * Iang_lo = (Irad_hi - Irad_lo) * Iang_hi + Irad_lo * (Iang_hi - Iang_lo) := by ring
      have hsum : (16 * η * Real.sqrt (M₁ : ℝ)) * (16 / δ_ang) + (2 * Real.sqrt (M₁ : ℝ)) * (128 * (η / δ_ang)) =
          512 * (η / δ_ang) * Real.sqrt (M₁ : ℝ) := by ring
      linarith
    have hdiv_Dzz : (Irad_hi * Iang_hi - Irad_lo * Iang_lo) / Dzz ≤ 512 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      rw [Real.sqrt_div hM₁R.le]
      calc (Irad_hi * Iang_hi - Irad_lo * Iang_lo) / Dzz
          ≤ (512 * (η / δ_ang) * Real.sqrt (M₁ : ℝ)) / Dzz := div_le_div_of_nonneg_right hprod_gap hDzz_pos.le
        _ ≤ (512 * (η / δ_ang) * Real.sqrt (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hD₀R) hDzz_ge
        _ = 512 * (η / δ_ang) * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by ring
    have hfac : |(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ)) * Irad_hi * (Iang_hi / Dzz) -
        |(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ)) * Irad_lo * (Iang_lo / Dzz) =
        (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * ((Irad_hi * Iang_hi - Irad_lo * Iang_lo) / Dzz) := by ring
    rw [hfac]
    calc (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * ((Irad_hi * Iang_hi - Irad_lo * Iang_lo) / Dzz)
        ≤ (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * (512 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_Dzz hpref_nn
      _ ≤ (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (512 * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) := by
          have h1 : |(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ)) ≤ |(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [show (0 : ℝ) < (4 ^ k : ℝ) by positivity])
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 512 * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
  · have hprod_hi : Irad_hi * (Iang_hi / Dzz) ≤ 32 * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
      rw [Real.sqrt_div hM₁R.le]
      have h1 : Irad_hi * Iang_hi ≤ (2 * Real.sqrt (M₁ : ℝ)) * (16 / δ_ang) :=
        mul_le_mul hIrad_hi_le hIang_hi_le (hIang_lo_nn.trans (hIang_sand.1.trans hIang_sand.2)) (by positivity)
      calc Irad_hi * (Iang_hi / Dzz) = (Irad_hi * Iang_hi) / Dzz := by ring
        _ ≤ (32 * (1 / δ_ang) * Real.sqrt (M₁ : ℝ)) / Dzz := by
            have : (2 * Real.sqrt (M₁ : ℝ)) * (16 / δ_ang) = 32 * (1 / δ_ang) * Real.sqrt (M₁ : ℝ) := by ring
            rw [← this]; exact div_le_div_of_nonneg_right h1 hDzz_pos.le
        _ ≤ (32 * (1 / δ_ang) * Real.sqrt (M₁ : ℝ)) / Real.sqrt (D₀ : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hD₀R) hDzz_ge
        _ = 32 * (1 / δ_ang) * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ)) := by ring
    calc |(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ)) * Irad_hi * (Iang_hi / Dzz)
        = (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * (Irad_hi * (Iang_hi / Dzz)) := by ring
      _ ≤ (|(gCross z₁ z₂ : ℝ)| / (4 * (4 ^ k : ℝ))) * (32 * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_hi hpref_nn
      _ = 8 * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by ring
      _ ≤ 16 * (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
          have : 0 ≤ (|(gCross z₁ z₂ : ℝ)| / (4 ^ k : ℝ)) * (1 / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by positivity
          linarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
