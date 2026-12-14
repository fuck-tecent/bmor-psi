import Mathlib

theorem Conjectures.Tfc.Remark11RadialIndex : (by
    classical
    exact
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (t : Ω → ℝ) (Q : (Ω → ℝ) → ℝ) (k₁ k₂ : ℝ) (n : ℕ),
      0 < n → 0 < k₂ → k₂ < k₁ → k₁ < 1 →
      let h : Ω → ℝ := fun x => 1+t x
      let wt : Ω → ℝ := fun x => k₂+(k₁-k₂)/h x
      let Y₀ : Ω → ℝ := fun x => h x * Real.sqrt (wt x)
      (∀ᵐ x ∂μ, 0 < h x ∧ h x ≤ 2) →
      (∫ x, t x ∂μ) = 0 → (∫ x, (t x)^(2:ℕ) ∂μ) = 1/((n:ℝ)+1) →
      MeasureTheory.Integrable h μ → MeasureTheory.Integrable (fun x => (h x)^(2:ℕ)) μ →
      Q h = 1+k₁/((n:ℝ)+1) →
      (∀ g : Ω → ℝ, (∫ x, g x ∂μ) = 0 →
        MeasureTheory.Integrable (fun x => (g x)^(2:ℕ)) μ →
        MeasureTheory.Integrable (fun x => (g x)^(2:ℕ)/h x) μ →
        ∃ z : Ω → ℝ,
          MeasureTheory.Integrable (fun x => h x*(z x)^(2:ℕ)) μ ∧
          MeasureTheory.Integrable (fun x => g x*z x) μ ∧
          MeasureTheory.Integrable (fun x => (z x)^(2:ℕ)) μ ∧
          (∫ x, g x*z x ∂μ) = (∫ x, (z x)^(2:ℕ) ∂μ) ∧
          (∫ x, h x*(z x)^(2:ℕ) ∂μ) = (∫ x, (z x)^(2:ℕ) ∂μ) ∧
          Q g ≤ k₂*(∫ x, (g x)^(2:ℕ) ∂μ) + (k₁-k₂)*(∫ x, (z x)^(2:ℕ) ∂μ)) →
      (∀ g : Ω → ℝ, (∫ x, g x ∂μ) = 0 →
        MeasureTheory.Integrable (fun x => (g x)^(2:ℕ)) μ →
        MeasureTheory.Integrable (fun x => (g x)^(2:ℕ)/h x) μ →
        Q g ≤ (∫ x, wt x*(g x)^(2:ℕ) ∂μ)) ∧
      MeasureTheory.Integrable (fun x => (Y₀ x)^(2:ℕ)) μ ∧
      (∫ x, (Y₀ x)^(2:ℕ) ∂μ) < Q h) := by
  classical
  intro Ω _ μ _ t Q k₁ k₂ n hn hk₂ hlt hk₁ h wt Y hh ht ht2 ih ih2 hQ hz
  have dk : 0 < k₁-k₂ := sub_pos.mpr hlt
  have it : MeasureTheory.Integrable t μ := by
    simpa [h, Pi.sub_def, add_comm] using (ih.sub (MeasureTheory.integrable_const (1:ℝ)) : MeasureTheory.Integrable (fun x => h x - 1) μ)
  have it2 : MeasureTheory.Integrable (fun x => t x^2) μ :=
    MeasureTheory.Integrable.of_integral_ne_zero (ht2.trans_ne (by positivity))
  have hmean : (∫ x, h x ∂μ) = 1 := by
    dsimp [h]; rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) it, ht]; simp
  have hm2 : (∫ x, h x^2 ∂μ) = 1+1/((n:ℝ)+1) := by
    have e (x : Ω) : h x ^2 = (t x^2 + 2*t x) + 1 := by dsimp [h]; ring
    have iadd : MeasureTheory.Integrable (fun x => t x^2 + 2*t x) μ := it2.add (it.const_mul 2)
    simp_rw [e]
    rw [MeasureTheory.integral_add iadd (MeasureTheory.integrable_const _), MeasureTheory.integral_add it2 (it.const_mul 2), MeasureTheory.integral_const_mul, ht2, ht]
    simp <;> ring
  constructor
  · intro g hzero ig igw
    obtain ⟨z,ihz,igz,iz,hgz,hz2,hub⟩ := hz g hzero ig igw
    have comp := MeasureTheory.integral_mono_ae (igz.const_mul 2) (igw.add ihz) (by
      filter_upwards [hh] with x hx
      change 2 * (g x*z x) ≤ g x^2/h x + h x*z x^2
      have hs := sq_nonneg (g x - h x * z x)
      have he : (g x^2/h x) * h x = g x^2 := div_mul_cancel₀ _ hx.1.ne'
      apply (mul_le_mul_iff_left₀ hx.1).mp
      nlinarith only [hs,he])
    simp only [Pi.add_apply] at comp
    rw [MeasureTheory.integral_add igw ihz, MeasureTheory.integral_const_mul, hgz,hz2] at comp
    have e (x : Ω) : wt x * g x^2 = k₂*g x^2 + (k₁-k₂)*(g x^2/h x) := by dsimp [wt]; ring
    simp_rw [e]
    rw [MeasureTheory.integral_add (ig.const_mul _) (igw.const_mul _), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    nlinarith [mul_nonneg dk.le (show 0 ≤ (∫ x, g x^2/h x ∂μ) - ∫ x, z x^2 ∂μ by linarith)]
  · have eqae : (fun x => Y x^2) =ᵐ[μ] (fun x => k₂*h x^2 + (k₁-k₂)*h x) := by
      filter_upwards [hh] with x hx
      have hw : 0 ≤ wt x := add_nonneg hk₂.le (div_nonneg dk.le hx.1.le)
      dsimp only [Y]
      rw [mul_pow,Real.sq_sqrt hw]
      dsimp [wt]
      field_simp [hx.1.ne'] <;> ring
    refine ⟨((ih2.const_mul k₂).add (ih.const_mul (k₁-k₂))).congr eqae.symm, ?_⟩
    rw [MeasureTheory.integral_congr_ae eqae,MeasureTheory.integral_add (ih2.const_mul _) (ih.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,hm2,hmean,hQ]
    have dpos : 0 < (n:ℝ)+1 := by positivity
    field_simp
    nlinarith
