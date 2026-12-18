import Mathlib

open MeasureTheory Set

theorem Conjectures.TriangleLogSaving.R08c : (∀ (ε : ℝ), 0 < ε →
  ∃ K0 : ℝ, 10 ≤ K0 ∧
    ∀ (K Llen ER : ℝ) (ES : ℝ → ℝ),
      K0 ≤ K → 0 < Llen → 0 < ER →
      (∀ τ0 : ℝ, 0 ≤ ES τ0) →
      IntervalIntegrable ES MeasureTheory.volume 0 Llen →
      ((1 / Llen) * ∫ τ0 in (0 : ℝ)..Llen, ES τ0) ≤ ε ^ 2 * ER →
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε * ER}).toReal
        ≥ (1 - ε) * Llen) := by
  intro ε hε
  refine ⟨10, le_rfl, ?_⟩
  intro K Llen ER ES hK hL hER hES hi hAvg
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) Llen)
  have hm : MeasureTheory.IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have hii : MeasureTheory.Integrable ES μ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hi
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (MeasureTheory.ae_of_all μ hES) hii (ε*ER)
  have hiEq : (∫ τ0, ES τ0 ∂μ) = ∫ τ0 in (0 : ℝ)..Llen, ES τ0 := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc
  rw [hiEq] at hmk
  have hInt : (∫ τ0 in (0 : ℝ)..Llen, ES τ0) ≤ ε^2*ER*Llen := by
    have hh := (div_le_iff₀ hL).mp (show (∫ τ0 in (0 : ℝ)..Llen, ES τ0)/Llen ≤ ε^2*ER by simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one] using hAvg)
    exact hh
  have hbad : μ.real {τ0 : ℝ | ε*ER ≤ ES τ0} ≤ ε*Llen := by
    have hp := hmk.trans hInt
    have hp' : (ε*ER)*μ.real {τ0 : ℝ | ε*ER ≤ ES τ0} ≤ (ε*ER)*(ε*Llen) := by nlinarith only [hp]
    exact (mul_le_mul_iff_right₀ (mul_pos hε hER)).mp hp'
  have hUnion : ({τ0 : ℝ | ES τ0 ≤ ε*ER} ∪ {τ0 : ℝ | ε*ER ≤ ES τ0}) = Set.univ := by
    ext τ0
    simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_univ,iff_true]
    exact le_total _ _
  have hall := MeasureTheory.measureReal_union_le (μ := μ)
    {τ0 : ℝ | ES τ0 ≤ ε*ER} {τ0 : ℝ | ε*ER ≤ ES τ0}
  rw [hUnion] at hall
  have hmass : μ.real Set.univ = Llen := by
    dsimp only [μ]
    rw [MeasureTheory.measureReal_restrict_apply_univ]
    simp only [Real.volume_Icc,MeasureTheory.measureReal_def]
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ Llen-0)]
    ring
  rw [hmass] at hall
  have hgood : μ.real {τ0 : ℝ | ES τ0 ≤ ε*ER} =
      (MeasureTheory.volume {τ0 ∈ Set.Icc (0 : ℝ) Llen | ES τ0 ≤ ε*ER}).toReal := by
    dsimp only [μ]
    rw [MeasureTheory.measureReal_restrict_apply' measurableSet_Icc]
    congr 1
    ext τ0
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq,and_comm]
  rw [hgood] at hall
  linarith
