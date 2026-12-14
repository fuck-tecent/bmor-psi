import Mathlib

theorem Conjectures.Tfc.SharedTwoMomentCrossing : (by
    classical
    exact
      ∀ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (h m : X → ℝ) (c : ℝ),
        MeasureTheory.Integrable h μ → MeasureTheory.Integrable (fun x => m x * h x) μ →
        (∀ᵐ x ∂μ, (m x < c → h x ≤ 0) ∧ (c < m x → 0 ≤ h x) ∧ (m x = c → h x = 0)) →
        (∫ x, h x ∂μ) = 0 → (∫ x, m x * h x ∂μ) = 0 → h =ᵐ[μ] (fun _ => 0)) := by
  intro X _ μ h m c ih im hsign h0 hm0
  let g := fun x => m x * h x - c * h x
  have ig : MeasureTheory.Integrable g μ := im.sub (ih.const_mul c)
  have pos : 0 ≤ᵐ[μ] g := by
    filter_upwards [hsign] with x hx
    change 0 ≤ m x * h x - c * h x
    rcases lt_trichotomy (m x) c with hl | he | hr
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (hx.1 hl)]
    · rw [he]; simp
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (hx.2.1 hr)]
  have eq0 : ∫ x, g x ∂μ = 0 := by
    dsimp [g]
    rw [MeasureTheory.integral_sub im (ih.const_mul c), MeasureTheory.integral_const_mul, hm0, h0]
    ring
  have zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae pos ig).mp eq0
  filter_upwards [zero, hsign] with x hz hx
  change m x * h x - c * h x = 0 at hz
  change h x = 0
  rw [← sub_mul, mul_eq_zero] at hz
  exact hz.elim (fun e => hx.2.2 (sub_eq_zero.mp e)) id
