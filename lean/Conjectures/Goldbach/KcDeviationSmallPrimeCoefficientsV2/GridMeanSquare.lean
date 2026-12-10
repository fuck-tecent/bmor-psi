import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Lemma5Grid

/- Adapted from Conjectures.Goldbach.KcDeviationProgressionThreshold / KcDeviationGridMeanSquare / KcDeviationComparisonEquivalence (Apache-2.0). -/
/-!
# Bridge to `KcDeviationGridMeanSquare` (Lemma 5)

Bridges `KcDeviation.lemma5_additive_grid_l2` to the exact statement of
`Conjectures.Goldbach.KcDeviationGridMeanSquare` without importing `Main`.
-/

namespace KcDeviation

open Complex Real MeasureTheory Filter Topology Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle

private lemma w_eq_wLine_bridge (N u : ℝ) :
    ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)) = wLine N u := by
  unfold wLine
  push_cast
  ring

private lemma F_eq_positiveFrequencySeries_bridge (N x : ℝ) :
    (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
    positiveFrequencySeries (mangoldtWeight N) (x : AddCircle (1 : ℝ)) := by
  unfold positiveFrequencySeries mangoldtWeight
  refine tsum_congr fun k => ?_
  rw [fourier_coe_apply, Complex.ofReal_mul]
  refine congrArg (fun z => (((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
      ((Real.exp (-(k : ℝ) / N) : ℝ) : ℂ)) * Complex.exp z) ?_
  simp only [Complex.ofReal_one, div_one, Int.cast_natCast]

private lemma ramanujanSum_eq_ramanujanCoeff_mul_totient_bridge (q b : ℕ) [NeZero q] :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) =
    ramanujanCoeff q b * (q.totient : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold ramanujanCoeff charCoefficient
  rw [div_mul_cancel₀ _ hφ]
  have h1 (v : (ZMod q)ˣ) :
      rationalAdditivePhase q b (v : ZMod q) *
        (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) (v : ZMod q)) =
      rationalAdditivePhase q b (v : ZMod q) := by
    have hv : (1 : DirichletCharacter ℂ q) (v : ZMod q) = 1 :=
      MulChar.one_apply v.isUnit
    rw [hv, map_one, mul_one]
  simp_rw [h1]
  refine Finset.sum_bij (fun a ha => ZMod.unitOfCoprime a (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ heq
    have hval := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) heq
    simp only [ZMod.coe_unitOfCoprime] at hval
    have h1lt : a₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
    have h2lt : a₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
    rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hval
    exact hval
  · intro v _
    refine ⟨(v : ZMod q).val, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime v⟩
    · ext
      simp only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro a _
    simp only [ZMod.coe_unitOfCoprime]
    rw [rationalAdditivePhase_nat]
    congr 1
    ring

private lemma s_eq_ramanujanCoeff_mul_inv_wLine_bridge (q b : ℕ) [NeZero q] (N u : ℝ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
      ((Nat.totient q : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))) =
    ramanujanCoeff q b * (wLine N u)⁻¹ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [ramanujanSum_eq_ramanujanCoeff_mul_totient_bridge, w_eq_wLine_bridge, ← div_div,
    mul_div_cancel_right₀ _ hφ, div_eq_mul_inv]

private lemma wLine_ne_zero_bridge {N : ℝ} (hN : 0 < N) (u : ℝ) : wLine N u ≠ 0 := by
  intro h
  have hre : (wLine N u).re = N⁻¹ := by
    unfold wLine
    simp [Complex.mul_re]
  rw [h, Complex.zero_re] at hre
  exact (inv_pos.mpr hN).ne' hre.symm

private lemma continuous_wLine_bridge (N : ℝ) : Continuous (fun u : ℝ => wLine N u) := by
  unfold wLine
  fun_prop

private lemma intervalIntegral_finset_sum_bridge {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun u => ∑ j ∈ s, f j u) volume a b := by
      convert IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj)) using 1
      ext u; simp
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem kc_deviation_grid_mean_square_under_grh
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ), 3 ≤ N → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ N →
      ∀ (ξ : ℝ), 0 < ξ → ξ ≤ 2 →
      let L := Real.log (3 * N)
      let w := fun u : ℝ => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
      let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
      let s := fun (b : ℕ) (u : ℝ) =>
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
        ((Nat.totient q : ℂ) * w u)
      (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - s b u‖ ^ 2) ≤
        C * (q : ℝ) * N * ξ * L ^ 2 := by
  obtain ⟨C, hC, hgrid⟩ := lemma5_additive_grid_l2 hGRH
  refine ⟨C, hC, ?_⟩
  intro N hN q hq1 hqN ξ hξ0 hξ2
  have : NeZero q := ⟨by omega⟩
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  dsimp only
  have hcont_F : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable hN1)
  have hterm_eq (b : ℕ) (u : ℝ) :
      ‖(∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((b : ℝ) / (q : ℝ) + u : ℝ) : ℂ))) -
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
        ((Nat.totient q : ℂ) * ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ)))‖ ^ 2 =
      ‖positiveFrequencySeries (mangoldtWeight N)
          ((u + (b : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
        ramanujanCoeff q b * (wLine N u)⁻¹‖ ^ 2 := by
    rw [F_eq_positiveFrequencySeries_bridge, s_eq_ramanujanCoeff_mul_inv_wLine_bridge, add_comm]
  simp_rw [hterm_eq]
  have hint (b : ℕ) (_ : b ∈ Finset.range q) :
      IntervalIntegrable
        (fun u : ℝ =>
          ‖positiveFrequencySeries (mangoldtWeight N)
              ((u + (b : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ)) -
            ramanujanCoeff q b * (wLine N u)⁻¹‖ ^ 2)
        volume (-ξ) ξ := by
    have hc1 : Continuous (fun u : ℝ =>
        positiveFrequencySeries (mangoldtWeight N)
          ((u + (b : ℝ) / (q : ℝ) : ℝ) : AddCircle (1 : ℝ))) :=
      hcont_F.comp ((QuotientAddGroup.continuous_mk).comp (continuous_id.add continuous_const))
    have hc2 : Continuous (fun u : ℝ => ramanujanCoeff q b * (wLine N u)⁻¹) :=
      continuous_const.mul ((continuous_wLine_bridge N).inv₀ (wLine_ne_zero_bridge hN0))
    exact (((hc1.sub hc2).norm).pow 2).intervalIntegrable _ _
  rw [intervalIntegral_finset_sum_bridge _ _ hint]
  exact hgrid q N ξ hN hqN hξ0 hξ2

end KcDeviation
