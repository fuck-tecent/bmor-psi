import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap2DCusp
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Gap2DBottom

/-!
# Theorem 5.5: the gap inequality on the fundamental domain

For `f` satisfying `GapHyp f fx fy M` (continuity and first order derivatives on the
half-strip `gapR ⊇ F`, `|f| ≤ M` on `F`, finite energy on `F`) and with
`∫_F f dx dy / y^2 = 0`,

  `∫_F (|∂_x f|^2 + |∂_y f|^2) dx dy ≥ (1/4) ∫_F |f|^2 dx dy / y^2`  (`gap_inequality`),

with the explicit slack of `gap_inequality_precise`. Everything is in Euclidean coordinates
on `ℝ × ℝ` with Lebesgue measure; the hyperbolic measure is written as the weight `1 / y^2`.

`GapHyp.of_grad_bound` builds the hypotheses for functions of the class `W` of section 2
(bounded, with `y |∂_x f|` and `y |∂_y f|` bounded on `F`).
-/

open MeasureTheory Set Filter Topology

namespace DISoft

/-- **Theorem 5.5** with explicit slack. The terms `∫_{y>1} gapVar fy y` and
`∫_{y>1} gapVar f y` are the integrals over the cusp strip of `|∂_y f1|^2` and `|f1|^2`
(with `f1 = f - f0`, `f0` the mean over `x`), and `gapMean f 1 = f0(1)`. -/
theorem gap_inequality_precise {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M)
    (hmean : ∫ p in gapF, f p.1 p.2 / (p.2 : ℂ) ^ 2 = 0) :
    (97 / 100) * (∫ p in gapF1, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2)) +
        (1 / 20) * ‖gapMean f 1‖ ^ 2 + (4 / 5) * (∫ y in Ioi (1 : ℝ), gapVar fy y) +
        (7 / 5) * (∫ y in Ioi (1 : ℝ), gapVar f y) ≤
      (∫ p in gapF, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2)) -
        (1 / 4) * ∫ p in gapF, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 := by
  have iCx := h.intx.mono_set gapC_sub_F
  have iCy := h.inty.mono_set gapC_sub_F
  have i1x := h.intx.mono_set gapF1_sub_F
  have i1y := h.inty.mono_set gapF1_sub_F
  obtain ⟨iCm, iCf⟩ := gap2d_int_mass h measurableSet_gapC gapC_sub_F
  obtain ⟨i1m, i1f⟩ := gap2d_int_mass h measurableSet_gapF1 gapF1_sub_F
  -- splitting F = C ∪ F1
  have sE : ∫ p in gapF, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) =
      (∫ p in gapC, ‖fx p.1 p.2‖ ^ 2) + (∫ p in gapC, ‖fy p.1 p.2‖ ^ 2) +
        ∫ p in gapF1, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) := by
    have iC : IntegrableOn (fun p : ℝ × ℝ => ‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) gapC :=
      iCx.add iCy
    have i1 : IntegrableOn (fun p : ℝ × ℝ => ‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) gapF1 :=
      i1x.add i1y
    rw [gapF_eq_union, setIntegral_union gapC_disj_F1 measurableSet_gapF1 iC i1,
      integral_add iCx iCy]
  have sE1 : ∫ p in gapF1, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) =
      (∫ p in gapF1, ‖fx p.1 p.2‖ ^ 2) + ∫ p in gapF1, ‖fy p.1 p.2‖ ^ 2 :=
    integral_add i1x i1y
  have sM : ∫ p in gapF, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 =
      (∫ p in gapC, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2) + ∫ p in gapF1, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 := by
    rw [gapF_eq_union, setIntegral_union gapC_disj_F1 measurableSet_gapF1 iCm i1m]
  have sm : (∫ p in gapC, f p.1 p.2 / (p.2 : ℂ) ^ 2) + ∫ p in gapF1, f p.1 p.2 / (p.2 : ℂ) ^ 2 = 0 := by
    rw [← setIntegral_union gapC_disj_F1 measurableSet_gapF1 iCf i1f, ← gapF_eq_union, hmean]
  have hmm : ‖∫ p in gapC, f p.1 p.2 / (p.2 : ℂ) ^ 2‖ = ‖∫ p in gapF1, f p.1 p.2 / (p.2 : ℂ) ^ 2‖ := by
    rw [eq_neg_of_add_eq_zero_left sm, norm_neg]
  -- the four ingredients
  have hcusp := gap2d_cusp h
  have htr := gap2d_trace h
  have hbot := gap2d_bottom h
  have hcs := gap2d_cs_F1 h
  have hV0 := gap2d_varint_nonneg f
  have hD0 := gap2d_varint_nonneg fy
  have hx1 : 0 ≤ ∫ p in gapF1, ‖fx p.1 p.2‖ ^ 2 :=
    setIntegral_nonneg measurableSet_gapF1 (fun _ _ => sq_nonneg _)
  have hy1 : 0 ≤ ∫ p in gapF1, ‖fy p.1 p.2‖ ^ 2 :=
    setIntegral_nonneg measurableSet_gapF1 (fun _ _ => sq_nonneg _)
  have hN0 : 0 ≤ ∫ p in gapF1, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 :=
    setIntegral_nonneg measurableSet_gapF1 (fun _ _ => by positivity)
  rw [hmm] at hcusp
  rw [sE, sM, sE1]
  nlinarith [sq_nonneg ‖gapMean f 1‖]

/-- **Theorem 5.5** (gap inequality): `E_F(f) ≥ (1/4) ‖f‖^2` for mean-zero `f`. -/
theorem gap_inequality {f fx fy : ℝ → ℝ → ℂ} {M : ℝ} (h : GapHyp f fx fy M)
    (hmean : ∫ p in gapF, f p.1 p.2 / (p.2 : ℂ) ^ 2 = 0) :
    (1 / 4) * ∫ p in gapF, ‖f p.1 p.2‖ ^ 2 / p.2 ^ 2 ≤
      ∫ p in gapF, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) := by
  have hp := gap_inequality_precise h hmean
  have hV0 := gap2d_varint_nonneg f
  have hD0 := gap2d_varint_nonneg fy
  have hE1 : 0 ≤ ∫ p in gapF1, (‖fx p.1 p.2‖ ^ 2 + ‖fy p.1 p.2‖ ^ 2) :=
    setIntegral_nonneg measurableSet_gapF1 (fun _ _ => by positivity)
  nlinarith [sq_nonneg ‖gapMean f 1‖]

/-- The hypotheses of the gap inequality for a function of class `W`: continuity and
derivatives on `gapR`, `|f| ≤ M` on `F`, and `y |∂_x f| ≤ K`, `y |∂_y f| ≤ K` on `F`. -/
theorem GapHyp.of_grad_bound {f fx fy : ℝ → ℝ → ℂ} {M K : ℝ}
    (cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) gapR)
    (contx : ContinuousOn (fun p : ℝ × ℝ => fx p.1 p.2) gapR)
    (conty : ContinuousOn (fun p : ℝ × ℝ => fy p.1 p.2) gapR)
    (derx : ∀ p ∈ gapR, HasDerivAt (fun x => f x p.2) (fx p.1 p.2) p.1)
    (dery : ∀ p ∈ gapR, HasDerivAt (fun y => f p.1 y) (fy p.1 p.2) p.2)
    (bound : ∀ p ∈ gapF, ‖f p.1 p.2‖ ≤ M)
    (gradx : ∀ p ∈ gapF, p.2 * ‖fx p.1 p.2‖ ≤ K)
    (grady : ∀ p ∈ gapF, p.2 * ‖fy p.1 p.2‖ ≤ K) : GapHyp f fx fy M := by
  have key : ∀ g : ℝ → ℝ → ℂ, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) gapR →
      (∀ p ∈ gapF, p.2 * ‖g p.1 p.2‖ ≤ K) →
      IntegrableOn (fun p : ℝ × ℝ => ‖g p.1 p.2‖ ^ 2) gapF := by
    intro g hc hb
    refine gap2d_int_bdd measurableSet_gapF gapF_sub_R ((hc.mono gapF_sub_R).norm.pow 2)
      (K := K ^ 2) (fun p hp => ?_)
    have hy : 0 < p.2 := lt_of_lt_of_le (by norm_num) (gapF_lower hp)
    have h1 := hb p hp
    have h0 : 0 ≤ p.2 * ‖g p.1 p.2‖ := by positivity
    have h2 : (p.2 * ‖g p.1 p.2‖) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨cont, contx, conty, derx, dery, bound, key fx contx gradx, key fy conty grady⟩

end DISoft
