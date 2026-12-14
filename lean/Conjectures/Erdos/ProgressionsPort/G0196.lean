import Conjectures.Erdos.ProgressionsPort.G0182
import Conjectures.Erdos.ProgressionsPort.G0184
import Conjectures.Erdos.ProgressionsPort.G0192
import Conjectures.Erdos.ProgressionsPort.G0194

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.PreparedRelativeEndpointForecastBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

set_option maxHeartbeats 950000 in
theorem exists_preparedConcreteSlicedForecastPacketLog_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {r Pdim cost pRadius gainLog Qstride PF Pchart childLog E : ℝ},
      0 ≤ r →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ r →
      ((nX + m * M : ℕ) : ℝ) ≤ r →
      Pdim ∈ Set.Icc 0 r → cost ∈ Set.Icc 0 r → pRadius ∈ Set.Icc 0 r →
      gainLog ∈ Set.Icc 0 r → Qstride ∈ Set.Icc 0 r → PF ∈ Set.Icc 0 r →
      Pchart ∈ Set.Icc 0 r → childLog ∈ Set.Icc 0 r → E ∈ Set.Icc 0 r →
      preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E ∈ Set.Icc 0 ((r + C) ^ C) ∧
      preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog E ∈ Set.Icc 0 ((r + C) ^ C) ∧
      preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E ∈ Set.Icc 0 ((r + C) ^ C) := by
  obtain ⟨Cs, _, hsp⟩ := exists_preparedCenteredForecastSpatialLog_budget
  let Ct : ℕ := ⌈preparedSlicedForecastPrimitiveCap⌉₊
  let Ccut : ℕ := ⌈(normalizedSiteCutoffBound : ℝ)⌉₊
  let X : Polynomial ℕ := Polynomial.X
  let S := 3 * X + 9 + (X + Polynomial.C Cs) ^ Cs
  let Dp := S + Polynomial.C (layerTailDegree m + 1) + 1
  let Tp := Polynomial.C Ct + X + 1
  let Vp := S + 2 * X + 1
  let Kp := (X + Polynomial.C m) * (4 * X + 11)
  let Sp := Polynomial.C (10 * m + 30) * (S + (X + 1) * (X + 1) + 1) ^ 2
  let Bp := 2 * X ^ 2 +
    Polynomial.C (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)) + X + 11
  let Rp := 20 * X + 32 + Dp + Tp + Vp + Kp + 2 * Sp + Bp + Polynomial.C Ccut
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget
    ((forecastSlicedEarlyPolynomial m).comp Rp + X + 2)
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc r Pdim cost pRadius gainLog Qstride PF Pchart childLog E
    hr hDbase hDmod hPdim hcost hRadius hGain hStride hPF hChart hChild hE
  let spatial := 3 * r + 9 + (r + Cs) ^ Cs
  let dim := spatial + ((layerTailDegree m + 1 : ℕ) : ℝ) + 1
  let tail := (Ct : ℝ) + r + 1
  let radius := spatial + 2 * r + 1
  let jac := (r + m) * (4 * r + 11)
  let smooth := (10 * (m : ℝ) + 30) * (spatial + (r + 1) * (r + 1) + 1) ^ 2
  let bad := 2 * r ^ 2 +
    (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + r + 11
  let R := 20 * r + 32 + dim + tail + radius + jac + 2 * smooth + bad + Ccut
  have hs0 : 0 ≤ spatial := by dsimp only [spatial]; positivity
  have hd0 : 0 ≤ dim := by dsimp only [dim]; positivity
  have ht0 : 0 ≤ tail := by dsimp only [tail]; positivity
  have hv0 : 0 ≤ radius := by dsimp only [radius]; positivity
  have hk0 : 0 ≤ jac := by dsimp only [jac]; positivity
  have hsm0 : 0 ≤ smooth := by dsimp only [smooth]; positivity
  have hb0 : 0 ≤ bad := by dsimp only [bad]; positivity
  have hcc0 : (0 : ℝ) ≤ Ccut := Nat.cast_nonneg _
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hdR : dim ≤ R := by dsimp only [R]; linarith
  have htR : tail ≤ R := by dsimp only [R]; linarith
  have hvR : radius ≤ R := by dsimp only [R]; linarith
  have hksR : jac + smooth ≤ R := by dsimp only [R]; linarith
  have hsR : smooth ≤ R := by dsimp only [R]; linarith
  have hbR : bad ≤ R := by dsimp only [R]; linarith
  have hrR : r + 1 ≤ R := by dsimp only [R]; linarith
  have hspR : 2 * r + 16 ≤ R := by dsimp only [R]; linarith
  have hcoordR : 3 * r ≤ R := by dsimp only [R]; linarith
  have hcutR : 4 * r + Ccut + 1 ≤ R := by dsimp only [R]; linarith
  let Dbase := allocatedComparisonDimension m
    (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
  let P := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
  let D := P + ((layerTailDegree m + 1 : ℕ) : ℝ) + 1
  let v := P + (Dbase + pRadius + 1)
  let K := preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart
  let Sm := forecastOriginalSmoothBudget m (P + (nX + 1) * (cost + 1))
  let Bad := preparedSlicedForecastBadLog m nX Qstride gainLog
  have hDbase0 : 0 ≤ Dbase := (allocatedComparisonDimension_bounds m (Nat.cast_nonneg _)).1
  have hnX : (nX : ℝ) ≤ r :=
    (Nat.cast_le.mpr (Nat.le_add_right nX (m * M))).trans hDmod
  have hcenter : preparedCenteredForecastSpatialLog Pdim ≤ (r + Cs) ^ Cs :=
    (hsp hPdim.1).trans (pow_le_pow_left₀ (add_nonneg hPdim.1 (Nat.cast_nonneg Cs))
      (add_le_add hPdim.2 le_rfl) Cs)
  have hP0 : 0 ≤ P := by
    apply le_trans _ (le_max_left _ _)
    dsimp only [Dbase] at hDbase0
    positivity
  have hP : P ≤ spatial := by
    unfold P preparedSlicedForecastSpatialBudget
    have hpow : 0 ≤ (r + Cs) ^ Cs := by positivity
    dsimp only [spatial]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith only [hDbase, hnX, hcenter, hcost.2, hr, hpow]
  have hD0 : 0 ≤ D := by dsimp only [D]; positivity
  have hD : D ≤ R := (by dsimp only [D, dim]; linarith only [hP] : D ≤ dim).trans hdR
  have hvInput0 : 0 ≤ v := by dsimp only [v]; linarith only [hP0, hDbase0, hRadius.1]
  have hvInput : v ≤ R := (by dsimp only [v, radius]; linarith only [hP, hDbase, hRadius.2] : v ≤ radius).trans hvR
  have htail0 : 0 ≤ preparedSlicedForecastTailLog cost := preparedSlicedForecastTailLog_nonneg hcost.1
  have htail : preparedSlicedForecastTailLog cost ≤ R := by
    apply le_trans _ htR
    have hceil : preparedSlicedForecastPrimitiveCap ≤ (Ct : ℝ) := Nat.le_ceil _
    dsimp only [preparedSlicedForecastTailLog, tail]
    linarith only [hceil, hcost.2]
  have hK0 : 0 ≤ K := by
    dsimp only [K, preparedSlicedForecastJacobianLog]
    have := hRadius.1
    have := hGain.1
    have := hChart.1
    positivity
  have hK : K ≤ jac := by
    have hleft : ((nX + m + m * M : ℕ) : ℝ) ≤ r + m := by
      have hdim : (nX : ℝ) + m * M ≤ r := by simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
      simp only [Nat.cast_add, Nat.cast_mul]
      linarith only [hdim]
    have hright : pRadius + gainLog + nX + Pchart + 11 ≤ 4 * r + 11 := by
      linarith only [hRadius.2, hGain.2, hnX, hChart.2]
    exact mul_le_mul hleft hright
      (by have hn0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg _; linarith only [hRadius.1, hGain.1, hChart.1, hn0])
      (by positivity)
  have harg0 : 0 ≤ P + (nX + 1) * (cost + 1) :=
    add_nonneg hP0 (mul_nonneg (by positivity) (by linarith only [hcost.1]))
  have harg : P + (nX + 1) * (cost + 1) ≤ spatial + (r + 1) * (r + 1) :=
    add_le_add hP (mul_le_mul (add_le_add hnX le_rfl) (add_le_add hcost.2 le_rfl)
      (by linarith only [hcost.1]) (by linarith only [hr]))
  have hSm0 : 0 ≤ Sm := (forecastOriginalSmoothBudget_bounds m harg0).1
  have hSm : Sm ≤ smooth := by
    dsimp only [Sm, smooth, forecastOriginalSmoothBudget]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [harg0]) (add_le_add harg le_rfl) 2) (by positivity)
  have hBad0 : 0 ≤ Bad := by
    dsimp only [Bad, preparedSlicedForecastBadLog]
    have := hStride.1
    have := hGain.1
    positivity
  have hBad : Bad ≤ R := by
    apply le_trans _ hbR
    have hmul : 2 * (nX : ℝ) * Qstride ≤ 2 * r * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnX (by norm_num)) hStride.2 hStride.1 (by positivity)
    dsimp only [Bad, preparedSlicedForecastBadLog, bad]
    nlinarith only [hmul, hGain.2]
  have hspatial : (gainLog + nX + 8) + 8 ∈ Set.Icc 0 R := by
    have hn0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
    exact ⟨by linarith only [hGain.1, hn0], (by linarith only [hGain.2, hnX] : (gainLog + nX + 8) + 8 ≤ 2 * r + 16).trans hspR⟩
  have hcoord : pRadius + PF + Dbase ∈ Set.Icc 0 R :=
    ⟨by linarith only [hRadius.1, hPF.1, hDbase0],
      (by linarith only [hRadius.2, hPF.2, hDbase] : pRadius + PF + Dbase ≤ 3 * r).trans hcoordR⟩
  have hcut : pRadius + PF + 2 * Dbase + normalizedSiteCutoffBound + 1 ∈ Set.Icc 0 R := by
    have hc0 : (0 : ℝ) ≤ normalizedSiteCutoffBound := normalizedSiteCutoffBound.2
    have hceil : (normalizedSiteCutoffBound : ℝ) ≤ Ccut := Nat.le_ceil _
    exact ⟨by linarith only [hRadius.1, hPF.1, hDbase0, hc0],
      (by linarith only [hRadius.2, hPF.2, hDbase, hceil] :
        pRadius + PF + 2 * Dbase + normalizedSiteCutoffBound + 1 ≤ 4 * r + Ccut + 1).trans hcutR⟩
  have hdiag := forecastSlicedEarlyLogs_le_diagonal_of_dimensions m (nX + m * M) (nX + m * M + 1) hR0
    ⟨hD0, hD⟩ ⟨htail0, htail⟩ ⟨hvInput0, hvInput⟩
    ⟨hcost.1, hcost.2.trans (by linarith only [hrR])⟩
    ⟨by linarith only [hChild.1], (add_le_add hChild.2 le_rfl).trans hrR⟩
    ⟨add_nonneg hK0 hSm0, (add_le_add hK hSm).trans hksR⟩
    ⟨hSm0, hSm.trans hsR⟩ ⟨hBad0, hBad⟩
    ⟨by linarith only [hcost.1], (add_le_add hcost.2 le_rfl).trans hrR⟩
    ⟨hE.1, hE.2.trans (by linarith only [hrR])⟩ hspatial hcoord hcut
    (hDmod.trans (by linarith only [hrR]))
    (by simpa only [Nat.cast_add, Nat.cast_one] using (add_le_add hDmod le_rfl).trans hrR)
  let N := preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog E
  let Mass := preparedConcreteSlicedForecastMassLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog E
  let Cap := preparedConcreteSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog
  let V := preparedConcreteSlicedForecastPeriodLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog E
  have hresult : 0 ≤ N ∧ 0 ≤ Mass ∧ 0 ≤ Cap ∧
      N + Mass + Cap ≤ forecastSlicedEarlyDiagonalBudget m R := by
    simpa only [N, Mass, Cap, preparedConcreteSlicedForecastNativeLog,
      preparedConcreteSlicedForecastMassLog, preparedConcreteSlicedForecastCapLog,
      preparedConcreteSlicedForecastOutputLog, preparedConcreteSlicedForecastPeriodLog,
      preparedSlicedForecastCapLog, actualSlicedForecastModelCapLog,
      actualSlicedForecastModelPeriodLog, D, v, P, Dbase, K, Sm, Bad, add_assoc] using hdiag
  have hV : V = Cap + E + 2 := by
    dsimp only [V, Cap, preparedConcreteSlicedForecastPeriodLog,
      preparedConcreteSlicedForecastCapLog, preparedSlicedForecastCapLog,
      actualSlicedForecastModelPeriodLog, actualSlicedForecastModelCapLog]
    ring
  have hfinal : forecastSlicedEarlyDiagonalBudget m R + r + 2 ≤ (r + C) ^ C := by
    simpa [Rp, Dp, Tp, Vp, Kp, Sp, Bp, S, X, R, spatial, dim, tail, radius, jac, smooth, bad,
      Polynomial.eval₂_comp, Polynomial.eval₂_pow, forecastSlicedEarlyPolynomial_eval] using hpoly r hr
  change V ∈ Set.Icc 0 ((r + C) ^ C) ∧ N ∈ Set.Icc 0 ((r + C) ^ C) ∧ Mass ∈ Set.Icc 0 ((r + C) ^ C)
  exact ⟨⟨by linarith only [hV, hresult.2.2.1, hE.1],
      by linarith only [hV, hresult.1, hresult.2.1, hresult.2.2.2, hE.2, hfinal]⟩,
    ⟨hresult.1, by linarith only [hresult.2.1, hresult.2.2.1, hresult.2.2.2, hr, hfinal]⟩,
    ⟨hresult.2.1, by linarith only [hresult.1, hresult.2.2.1, hresult.2.2.2, hr, hfinal]⟩⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedConcreteSlicedForecastLocalModel_budget (m Cnative : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {t Pdim cost pRadius gainLog Qstride PF Pchart childLog u p budget : ℝ},
      0 ≤ t →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t →
      ((nX + m * M : ℕ) : ℝ) ≤ t →
      Pdim ∈ Set.Icc 0 t → cost ∈ Set.Icc 0 t → pRadius ∈ Set.Icc 0 t →
      gainLog ∈ Set.Icc 0 t → Qstride ∈ Set.Icc 0 t → PF ∈ Set.Icc 0 t →
      Pchart ∈ Set.Icc 0 t → childLog ∈ Set.Icc 0 t →
      u ∈ Set.Icc 0 t → p ∈ Set.Icc 0 t →
      budget ∈ Set.Icc 0 ((t + Cnative) ^ Cnative) →
      let Edata := 2 * u + 4 * p + 12
      let period := preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog Edata
      let native := preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog Edata
      let mass := preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog Edata
      let commonBudget := max budget (3 * native + 3)
      let Qmodel := max commonBudget (2 * u + 4 * p + max 0 mass + 20)
      period ∈ Set.Icc 0 ((t + C) ^ C) ∧
      native ∈ Set.Icc 0 ((t + C) ^ C) ∧
      mass ∈ Set.Icc 0 ((t + C) ^ C) ∧
      commonBudget ∈ Set.Icc 0 ((t + C) ^ C) ∧
      Qmodel ∈ Set.Icc 0 ((t + C) ^ C) ∧
      Qmodel + 2 ∈ Set.Icc 0 ((t + C) ^ C) ∧
      2 * Qmodel + 2 * u + 4 * p + 34 ∈ Set.Icc 0 ((t + C) ^ C) ∧
      actualForecastDataModelRequired budget native mass u p ∈ Set.Icc 0 ((t + C) ^ C) := by
  obtain ⟨Cp, _, hpacket⟩ := exists_preparedConcreteSlicedForecastPacketLog_budget m
  let X : Polynomial ℕ := Polynomial.X
  let V : Polynomial ℕ := (X + Polynomial.C Cnative) ^ Cnative
  let Z : Polynomial ℕ := (6 * X + 12 + Polynomial.C Cp) ^ Cp
  let F : Polynomial ℕ := 2 * V + 8 * Z + 18 * X + 80
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget F
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc t Pdim cost pRadius gainLog Qstride PF Pchart childLog u p budget
    ht hDbase hDmod hPdim hcost hRadius hGain hStride hPF hChart hChild hu hp hbudget
    Edata period native mass commonBudget Qmodel
  let r : ℝ := 6 * t + 12
  let v : ℝ := (t + Cnative) ^ Cnative
  let z : ℝ := (r + Cp) ^ Cp
  have hr : 0 ≤ r := by dsimp only [r]; linarith only [ht]
  have htr : t ≤ r := by dsimp only [r]; linarith only [ht]
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  change budget ∈ Set.Icc 0 v at hbudget
  have hE0 : 0 ≤ Edata := by dsimp only [Edata]; linarith only [hu.1, hp.1]
  have hE : Edata ≤ r := by dsimp only [Edata, r]; linarith only [hu.2, hp.2]
  obtain ⟨hperiod, hnative, hmass⟩ := hpacket M nX Jalloc hr
    (hDbase.trans htr) (hDmod.trans htr)
    ⟨hPdim.1, hPdim.2.trans htr⟩ ⟨hcost.1, hcost.2.trans htr⟩
    ⟨hRadius.1, hRadius.2.trans htr⟩ ⟨hGain.1, hGain.2.trans htr⟩
    ⟨hStride.1, hStride.2.trans htr⟩ ⟨hPF.1, hPF.2.trans htr⟩
    ⟨hChart.1, hChart.2.trans htr⟩ ⟨hChild.1, hChild.2.trans htr⟩ ⟨hE0, hE⟩
  change period ∈ Set.Icc 0 z at hperiod
  change native ∈ Set.Icc 0 z at hnative
  change mass ∈ Set.Icc 0 z at hmass
  have hcommon0 : 0 ≤ commonBudget := hbudget.1.trans (le_max_left _ _)
  have hcommon : commonBudget ≤ v + 3 * z + 3 :=
    max_le (by linarith only [hbudget.2, hz]) (by linarith only [hnative.2, hv])
  have hQ0 : 0 ≤ Qmodel := hcommon0.trans (le_max_left _ _)
  have hQ : Qmodel ≤ v + 4 * z + 6 * t + 23 := by
    change max commonBudget (2 * u + 4 * p + max 0 mass + 20) ≤ _
    rw [max_eq_right hmass.1]
    exact max_le (by linarith only [hcommon, hz, ht])
      (by linarith only [hu.2, hp.2, hmass.2, hv, hz])
  have hrequired : actualForecastDataModelRequired budget native mass u p =
      u + 2 * p + Qmodel + 32 := rfl
  have hfinal : 2 * v + 8 * z + 18 * t + 80 ≤ (t + C) ^ C := by
    simpa [F, V, Z, X, v, z, r, Polynomial.eval₂_pow] using hpoly t ht
  have hraise : z ≤ (t + C) ^ C := by linarith only [hfinal, hv, hz, ht]
  refine ⟨⟨hperiod.1, hperiod.2.trans hraise⟩,
    ⟨hnative.1, hnative.2.trans hraise⟩, ⟨hmass.1, hmass.2.trans hraise⟩,
    ⟨hcommon0, ?_⟩, ⟨hQ0, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [hcommon, hfinal, hv, hz, ht]
  · linarith only [hQ, hfinal, hv, hz, ht]
  · linarith only [hQ0]
  · linarith only [hQ, hfinal, hv, hz, ht]
  · linarith only [hQ0, hu.1, hp.1]
  · linarith only [hQ, hu.2, hp.2, hfinal]
  · linarith only [hrequired, hQ0, hu.1, hp.1]
  · linarith only [hrequired, hQ, hu.2, hp.2, hfinal, hv, hz, ht]

noncomputable def preparedConcreteSlicedForecastLocalModelExponent (m Cnative : ℕ) : ℕ :=
  Classical.choose (exists_preparedConcreteSlicedForecastLocalModel_budget m Cnative)

theorem preparedConcreteSlicedForecastLocalModelExponent_two_le (m Cnative : ℕ) :
    2 ≤ preparedConcreteSlicedForecastLocalModelExponent m Cnative :=
  (Classical.choose_spec (exists_preparedConcreteSlicedForecastLocalModel_budget m Cnative)).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedRelativeEndpointForecast_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {t Pdim cost pRadius gainLog Qstride PF Pchart childLog u p budget Pspatial : ℝ},
      0 ≤ t →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t →
      ((nX + m * M : ℕ) : ℝ) ≤ t →
      Pdim ∈ Set.Icc 0 t → cost ∈ Set.Icc 0 t → pRadius ∈ Set.Icc 0 t →
      gainLog ∈ Set.Icc 0 t → Qstride ∈ Set.Icc 0 t → PF ∈ Set.Icc 0 t →
      Pchart ∈ Set.Icc 0 t → childLog ∈ Set.Icc 0 t →
      u ∈ Set.Icc 0 t → p ∈ Set.Icc 0 t → budget ∈ Set.Icc 0 t →
      Pspatial ∈ Set.Icc 0 t →
      let Eearly := 2 * u + 4 * p + 12
      let nativeEarly := preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog Eearly
      let massEarly := preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog Eearly
      let Ptest := max budget (3 * nativeEarly + 3)
      let Ecompare := max Ptest (2 * u + 4 * p + max 0 massEarly + 20) + 2 + cost + cost + 8
      let nativeLate := preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog (Ecompare + 8)
      let massLate := preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog (Ecompare + 8)
      let ambient := (max (max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1))
        (massLate + Ecompare + 8) + nativeForecastAmbientExponent m) ^
          nativeForecastAmbientExponent m
      Ptest ∈ Set.Icc 0 ((t + C) ^ C) ∧
      Ecompare ∈ Set.Icc 0 ((t + C) ^ C) ∧
      nativeEarly ∈ Set.Icc 0 ((t + C) ^ C) ∧
      massEarly ∈ Set.Icc 0 ((t + C) ^ C) ∧
      nativeLate ∈ Set.Icc 0 ((t + C) ^ C) ∧
      massLate ∈ Set.Icc 0 ((t + C) ^ C) ∧
      actualForecastDataModelRequired budget nativeEarly massEarly u p ∈
        Set.Icc 0 ((t + C) ^ C) ∧ ambient ∈ Set.Icc 0 ((t + C) ^ C) := by
  obtain ⟨Cearly, _, hearly⟩ := exists_preparedConcreteSlicedForecastLocalModel_budget m 1
  obtain ⟨Clate, _, hlate⟩ := exists_preparedConcreteSlicedForecastPacketLog_budget m
  let Ca := nativeForecastAmbientExponent m
  let X : Polynomial ℕ := Polynomial.X
  let W : Polynomial ℕ := (X + Polynomial.C Cearly) ^ Cearly
  let R : Polynomial ℕ := W + 3 * X + 20
  let Z : Polynomial ℕ := (R + Polynomial.C Clate) ^ Clate
  let F : Polynomial ℕ := W + R + Z +
    (X + 3 * W + 7 * Z + R + 16 + Polynomial.C Ca) ^ Ca
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget F
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc t Pdim cost pRadius gainLog Qstride PF Pchart childLog u p budget Pspatial
    ht hD hdim hPdim hcost hRadius hGain hStride hPF hChart hChild hu hp hbudget hSpatial
    Eearly nativeEarly massEarly Ptest Ecompare nativeLate massLate ambient
  let w : ℝ := (t + Cearly) ^ Cearly
  let r : ℝ := w + 3 * t + 20
  let z : ℝ := (r + Clate) ^ Clate
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have htr : t ≤ r := by dsimp only [r]; linarith only [hw, ht]
  have hb : budget ∈ Set.Icc 0 ((t + (1 : ℕ)) ^ (1 : ℕ)) := by
    simpa only [Nat.cast_one, pow_one] using
      (show budget ∈ Set.Icc 0 (t + 1) from ⟨hbudget.1, by linarith only [hbudget.2]⟩)
  obtain ⟨_, hnEarly, hmEarly, hTest, hQ, _, _, hRequired⟩ :=
    hearly M nX Jalloc ht hD hdim hPdim hcost hRadius hGain hStride hPF hChart
      hChild hu hp hb
  change nativeEarly ∈ Set.Icc 0 w at hnEarly
  change massEarly ∈ Set.Icc 0 w at hmEarly
  change Ptest ∈ Set.Icc 0 w at hTest
  change max Ptest (2 * u + 4 * p + max 0 massEarly + 20) ∈ Set.Icc 0 w at hQ
  change actualForecastDataModelRequired budget nativeEarly massEarly u p ∈ Set.Icc 0 w at hRequired
  have hE0 : 0 ≤ Ecompare := by
    dsimp only [Ecompare]
    linarith only [hQ.1, hcost.1]
  have hE : Ecompare + 8 ≤ r := by
    dsimp only [Ecompare, r]
    linarith only [hQ.2, hcost.2, ht]
  have lift {a : ℝ} (ha : a ∈ Set.Icc 0 t) : a ∈ Set.Icc 0 r :=
    ⟨ha.1, ha.2.trans htr⟩
  obtain ⟨_, hnLate, hmLate⟩ := hlate M nX Jalloc hr (hD.trans htr) (hdim.trans htr)
    (lift hPdim) (lift hcost) (lift hRadius) (lift hGain) (lift hStride) (lift hPF)
    (lift hChart) (lift hChild) (show Ecompare + 8 ∈ Set.Icc 0 r from
      ⟨by linarith only [hE0], hE⟩)
  change nativeLate ∈ Set.Icc 0 z at hnLate
  change massLate ∈ Set.Icc 0 z at hmLate
  let a : ℝ := t + 3 * w + 7 * z + r + 16 + Ca
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hmaxTest : max Ptest (3 * nativeLate + 3) ≤ w + 3 * z + 3 := by
    apply max_le
    · linarith only [hTest.2, hz]
    · linarith only [hnLate.2, hw]
  have hmax : max (max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1))
      (massLate + Ecompare + 8) + Ca ≤ a := by
    have hleft : max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1) ≤
        t + 3 * w + 7 * z + r + 16 := by
      apply max_le
      · linarith only [hSpatial.2, hw, hz, hr]
      · linarith only [hmaxTest, ht, hw, hz, hr]
    have hright : massLate + Ecompare + 8 ≤ t + 3 * w + 7 * z + r + 16 := by
      linarith only [hmLate.2, hE, ht, hw, hz]
    dsimp only [a]
    exact add_le_add (max_le hleft hright) (le_refl (Ca : ℝ))
  have hbase0 : 0 ≤ max (max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1))
      (massLate + Ecompare + 8) + Ca := by
    have h0 : 0 ≤ max (max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1))
        (massLate + Ecompare + 8) :=
      hSpatial.1.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact add_nonneg h0 (Nat.cast_nonneg _)
  have hAmb0 : 0 ≤ ambient := pow_nonneg hbase0 _
  have hAmb : ambient ≤ a ^ Ca := pow_le_pow_left₀ hbase0 hmax _
  have hpower : 0 ≤ a ^ Ca := pow_nonneg ha _
  have hfinal : w + r + z + a ^ Ca ≤ (t + C) ^ C := by
    simpa [F, W, R, Z, X, w, r, z, a, Polynomial.eval₂_pow] using hbound t ht
  have hwFinal : w ≤ (t + C) ^ C := by linarith only [hfinal, hr, hz, hpower]
  have hrFinal : r ≤ (t + C) ^ C := by linarith only [hfinal, hw, hz, hpower]
  have hzFinal : z ≤ (t + C) ^ C := by linarith only [hfinal, hw, hr, hpower]
  refine ⟨⟨hTest.1, hTest.2.trans hwFinal⟩,
    ⟨hE0, (by linarith only [hE] : Ecompare ≤ r).trans hrFinal⟩,
    ⟨hnEarly.1, hnEarly.2.trans hwFinal⟩, ⟨hmEarly.1, hmEarly.2.trans hwFinal⟩,
    ⟨hnLate.1, hnLate.2.trans hzFinal⟩, ⟨hmLate.1, hmLate.2.trans hzFinal⟩,
    ⟨hRequired.1, hRequired.2.trans hwFinal⟩, hAmb0, ?_⟩
  linarith only [hAmb, hfinal, hw, hr, hz]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedRelativeEndpointNumericalBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedRelativeEndpointForecastExponent (m : ℕ) : ℕ :=
  (exists_preparedRelativeEndpointForecast_budget m).choose

noncomputable def preparedRelativeEndpointPerturbationExponent (m : ℕ) : ℕ :=
  (exists_preparedRelativeEndpointPerturbationLog_budget m).choose

noncomputable def preparedRelativeEndpointGeometryScale (m : ℕ) (t : ℝ) : ℝ :=
  t + (t + preparedRelativeEndpointForecastExponent m) ^
    preparedRelativeEndpointForecastExponent m + 1

noncomputable def preparedRelativeEndpointUniformKnob (m : ℕ) (t : ℝ) : ℝ :=
  let T := preparedRelativeEndpointGeometryScale m t
  4 * T + (T + preparedRelativeEndpointPerturbationExponent m) ^
    preparedRelativeEndpointPerturbationExponent m + (T + 10) ^ (2 * m + 20) + 20

theorem preparedRelativeEndpointGeometryScale_bounds (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ preparedRelativeEndpointGeometryScale m t ∧
    t ≤ preparedRelativeEndpointGeometryScale m t ∧
    (t + preparedRelativeEndpointForecastExponent m) ^
      preparedRelativeEndpointForecastExponent m ≤ preparedRelativeEndpointGeometryScale m t := by
  have hw : 0 ≤ (t + preparedRelativeEndpointForecastExponent m) ^
      preparedRelativeEndpointForecastExponent m := by positivity
  unfold preparedRelativeEndpointGeometryScale
  exact ⟨by linarith only [ht, hw], by linarith only [hw], by linarith only [ht]⟩

theorem preparedRelativeEndpointUniformKnob_bounds (m : ℕ)
    {t seed childCost cost Ptest Ecompare D primitiveCap modelRequired nativeAmbient : ℝ}
    (ht : 0 ≤ t)
    (hseed : seed ≤ preparedRelativeEndpointGeometryScale m t)
    (hchild : childCost ≤ preparedRelativeEndpointGeometryScale m t)
    (hcost : cost ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hTest : Ptest ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hCompare : Ecompare ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hD : D ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hcap : primitiveCap ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hModel : modelRequired ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t))
    (hAmbient : nativeAmbient ∈ Set.Icc 0 (preparedRelativeEndpointGeometryScale m t)) :
    let T := preparedRelativeEndpointGeometryScale m t
    let floorLog := (T + 10) ^ (2 * m + 20)
    let K := preparedRelativeEndpointUniformKnob m t
    1 ≤ K ∧ T ≤ K ∧
      preparedRelativeEndpointMinimumLog seed 0 childCost cost floorLog ≤ K ∧
      preparedRelativeEndpointGoodLog Ptest ≤ K ∧
      preparedRelativeEndpointSigmaLog D primitiveCap Ptest Ecompare cost m ≤ K ∧
      preparedRelativeEndpointCoarseLog D primitiveCap Ptest Ecompare ≤ K ∧
      preparedRelativeEndpointAmbientLog modelRequired nativeAmbient floorLog ≤ K := by
  intro T floorLog K
  have hT := (preparedRelativeEndpointGeometryScale_bounds m ht).1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  let V := (T + preparedRelativeEndpointPerturbationExponent m) ^
    preparedRelativeEndpointPerturbationExponent m
  have hV0 : 0 ≤ V := by dsimp only [V]; positivity
  have hF0 : 0 ≤ floorLog := by dsimp only [floorLog]; positivity
  have hK : K = 4 * T + V + floorLog + 20 := rfl
  obtain ⟨hSigma, hCoarse⟩ :=
    (exists_preparedRelativeEndpointPerturbationLog_budget m).choose_spec.2
      hT0 hD hcap hTest hCompare hcost
  change preparedRelativeEndpointSigmaLog D primitiveCap Ptest Ecompare cost m ∈ Set.Icc 0 V at hSigma
  change preparedRelativeEndpointCoarseLog D primitiveCap Ptest Ecompare ∈ Set.Icc 0 V at hCoarse
  have hcommon : preparedSlicedForecastCommonFloorExponent 0 childCost cost floorLog ≤
      T + floorLog + 1 := by
    unfold preparedSlicedForecastCommonFloorExponent
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · linarith only [hT0, hF0]
    · linarith only [hT0, hF0]
    · linarith only [hchild, hF0]
    · linarith only [hcost.2, hF0]
    · linarith only [hT0]
  have hMinimum : preparedRelativeEndpointMinimumLog seed 0 childCost cost floorLog ≤
      T + floorLog + 2 := by
    unfold preparedRelativeEndpointMinimumLog
    exact max_le (by linarith only [hseed, hF0]) (by linarith only [hcommon])
  have hGood : preparedRelativeEndpointGoodLog Ptest ≤ 2 * T + 1 := by
    unfold preparedRelativeEndpointGoodLog
    linarith only [hTest.2]
  have hEnd : preparedRelativeEndpointAmbientLog modelRequired nativeAmbient floorLog ≤
      T + floorLog := by
    unfold preparedRelativeEndpointAmbientLog
    exact max_le (by linarith only [hModel.2, hF0])
      (max_le (by linarith only [hAmbient.2, hF0]) (by linarith only [hT0]))
  exact ⟨by linarith only [hK, hT, hV0, hF0],
    by linarith only [hK, hT0, hV0, hF0],
    by linarith only [hMinimum, hK, hT0, hV0],
    by linarith only [hGood, hK, hT0, hV0, hF0],
    by linarith only [hSigma.2, hK, hT0, hF0],
    by linarith only [hCoarse.2, hK, hT0, hF0],
    by linarith only [hEnd, hK, hT0, hV0]⟩

theorem exists_preparedRelativeEndpointUniformKnob_power_budget (m inputPower : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {x t : ℝ}, 0 ≤ x → t ∈ Set.Icc 0 ((x + 2) ^ inputPower) →
      preparedRelativeEndpointUniformKnob m t ≤ (x + 2) ^ C := by
  let Cf := preparedRelativeEndpointForecastExponent m
  let Cs := preparedRelativeEndpointPerturbationExponent m
  let X : Polynomial ℕ := Polynomial.X
  let P : Polynomial ℕ := (X + 2) ^ inputPower
  let T : Polynomial ℕ := P + (P + Polynomial.C Cf) ^ Cf + 1
  let K : Polynomial ℕ := 4 * T + (T + Polynomial.C Cs) ^ Cs +
    (T + 10) ^ (2 * m + 20) + 20
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget K
  refine ⟨C, hC, ?_⟩
  intro x t hx ht
  let p := (x + 2) ^ inputPower
  let b := p + (p + Cf) ^ Cf + 1
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hT0 := zero_le_one.trans (preparedRelativeEndpointGeometryScale_bounds m ht.1).1
  have hT : preparedRelativeEndpointGeometryScale m t ≤ b := by
    unfold preparedRelativeEndpointGeometryScale
    exact add_le_add (add_le_add ht.2
      (pow_le_pow_left₀ (add_nonneg ht.1 (Nat.cast_nonneg _))
        (add_le_add ht.2 le_rfl) _)) le_rfl
  have hB : preparedRelativeEndpointUniformKnob m t ≤
      4 * b + (b + Cs) ^ Cs + (b + 10) ^ (2 * m + 20) + 20 := by
    unfold preparedRelativeEndpointUniformKnob
    exact add_le_add (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num))
        (pow_le_pow_left₀ (add_nonneg hT0 (Nat.cast_nonneg _))
          (add_le_add hT le_rfl) _))
      (pow_le_pow_left₀ (by linarith only [hT0]) (add_le_add hT le_rfl) _)) le_rfl
  apply hB.trans
  simpa [K, T, P, X, p, b, Polynomial.eval₂_pow] using hbound x hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedRelativeEndpointPrimitiveExponent (m : ℕ) : ℕ :=
  (exists_preparedSlicedForecastScalarEnvelope m).choose

noncomputable def preparedRelativeEndpointInputBase (earlyPower : ℕ) (B : ℝ) : ℝ :=
  (B + 2) ^ earlyPower + B + 1

noncomputable def preparedRelativeEndpointInputScale (m earlyPower : ℕ) (B : ℝ) : ℝ :=
  let a := preparedRelativeEndpointInputBase earlyPower B
  a + (a + preparedRelativeEndpointPrimitiveExponent m) ^
    preparedRelativeEndpointPrimitiveExponent m + 1

theorem preparedRelativeEndpointInputBase_bounds (earlyPower : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    1 ≤ preparedRelativeEndpointInputBase earlyPower B ∧
    B ≤ preparedRelativeEndpointInputBase earlyPower B ∧
    (B + 2) ^ earlyPower + 1 ≤ preparedRelativeEndpointInputBase earlyPower B := by
  have hp : 0 ≤ (B + 2) ^ earlyPower := by positivity
  unfold preparedRelativeEndpointInputBase
  exact ⟨by linarith only [hp, hB], by linarith only [hp], by linarith only [hB]⟩

theorem preparedRelativeEndpointInputScale_bounds (m earlyPower : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    1 ≤ preparedRelativeEndpointInputScale m earlyPower B ∧
    preparedRelativeEndpointInputBase earlyPower B ≤ preparedRelativeEndpointInputScale m earlyPower B ∧
    (preparedRelativeEndpointInputBase earlyPower B + preparedRelativeEndpointPrimitiveExponent m) ^
      preparedRelativeEndpointPrimitiveExponent m ≤ preparedRelativeEndpointInputScale m earlyPower B := by
  have ha := preparedRelativeEndpointInputBase_bounds earlyPower hB
  have ha0 : 0 ≤ preparedRelativeEndpointInputBase earlyPower B := zero_le_one.trans ha.1
  have hw : 0 ≤ (preparedRelativeEndpointInputBase earlyPower B + preparedRelativeEndpointPrimitiveExponent m) ^
      preparedRelativeEndpointPrimitiveExponent m := by positivity
  unfold preparedRelativeEndpointInputScale
  exact ⟨by linarith only [ha.1, hw], by linarith only [hw], by linarith only [ha.1]⟩

theorem preparedRelativeEndpointInputScale_setup_bounds (m earlyPower M nX Jalloc : ℕ)
    {B Pdim cost pRadius gainLog Qstride Pchart PF childCost : ℝ} (hB : 0 ≤ B)
    (hDbase : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ preparedRelativeEndpointInputBase earlyPower B)
    (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ preparedRelativeEndpointInputBase earlyPower B)
    (hPdim : Pdim ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hcost : cost ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hRadius : pRadius ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hGain : gainLog ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hStride : Qstride ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hChart : Pchart ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hPF : PF ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hChild : childCost ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B)) :
    let t := preparedRelativeEndpointInputScale m earlyPower B
    preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ∈ Set.Icc 0 t ∧
    preparedSlicedForecastBadLog m nX Qstride gainLog ∈ Set.Icc 0 t ∧
    cost + 1 ∈ Set.Icc 0 t ∧ gainLog + nX + 8 ∈ Set.Icc 0 t ∧
    pRadius ∈ Set.Icc 0 t ∧
    allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ∈ Set.Icc 0 t ∧
    preparedSlicedForecastPrimitiveCap ∈ Set.Icc 0 t ∧
    (m : ℝ) ≤ t ∧ ((nX + m * M : ℕ) : ℝ) ≤ t ∧ (nX : ℝ) ≤ t ∧
    allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ∈ Set.Icc 0 t ∧
    preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ∈ Set.Icc 0 t ∧
    PF ∈ Set.Icc 0 t ∧ childCost + 1 ∈ Set.Icc 0 t := by
  intro t
  have ha := (preparedRelativeEndpointInputBase_bounds earlyPower hB).1
  obtain ⟨hP, hBad, hPres, hτ, hK, hD, hCap, hm, hDim, hnX, hscale, hJac, hF, hchild⟩ :=
    (exists_preparedSlicedForecastScalarEnvelope m).choose_spec.2 M nX Jalloc
      (zero_le_one.trans ha) hDbase hDmod hPdim hcost hRadius hGain hStride hChart hPF hChild
  have hW := (preparedRelativeEndpointInputScale_bounds m earlyPower hB).2.2
  have lift {a : ℝ}
      (h : a ∈ Set.Icc 0 ((preparedRelativeEndpointInputBase earlyPower B +
        preparedRelativeEndpointPrimitiveExponent m) ^ preparedRelativeEndpointPrimitiveExponent m)) :
      a ∈ Set.Icc 0 t := ⟨h.1, h.2.trans hW⟩
  exact ⟨lift hP, lift hBad, lift hPres, lift hτ, lift hK, lift hD, lift hCap,
    hm.trans hW, hDim.trans hW, hnX.trans hW, lift hscale, lift hJac, lift hF, lift hchild⟩

theorem exists_preparedRelativeEndpointInputScale_power_budget (m earlyPower : ℕ) :
    ∃ inputPower : ℕ, 2 ≤ inputPower ∧ ∀ {B : ℝ}, 0 ≤ B →
      preparedRelativeEndpointUniformKnob m (preparedRelativeEndpointInputScale m earlyPower B) ≤
        (B + 2) ^ inputPower := by
  let Cp := preparedRelativeEndpointPrimitiveExponent m
  let X : Polynomial ℕ := Polynomial.X
  let a : Polynomial ℕ := (X + 2) ^ earlyPower + X + 1
  let t : Polynomial ℕ := a + (a + Polynomial.C Cp) ^ Cp + 1
  obtain ⟨Cscale, _, hscale⟩ := exists_natPolynomial_fixed_power_budget t
  obtain ⟨C, hC, hknob⟩ := exists_preparedRelativeEndpointUniformKnob_power_budget m Cscale
  refine ⟨C, hC, ?_⟩
  intro B hB
  apply hknob hB
  constructor
  · exact zero_le_one.trans (preparedRelativeEndpointInputScale_bounds m earlyPower hB).1
  · simpa [t, a, X, preparedRelativeEndpointInputScale, preparedRelativeEndpointInputBase,
      Cp, Polynomial.eval₂_pow] using hscale B hB

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

 theorem preparedRelativeEndpoint_numerical_bounds
    (m earlyPower M nX Jalloc : ℕ)
    {B Pdim cost pRadius gainLog Qstride Pchart PF childCost u p budget seed : ℝ}
    (hB : 0 ≤ B)
    (hDbase : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ preparedRelativeEndpointInputBase earlyPower B)
    (hDmod : ((nX + m * M : ℕ) : ℝ) ≤ preparedRelativeEndpointInputBase earlyPower B)
    (hPdim : Pdim ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hcost : cost ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hRadius : pRadius ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hGain : gainLog ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hStride : Qstride ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hChart : Pchart ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hPF : PF ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hChild : childCost ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hu : u ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hp : p ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hbudget : budget ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B))
    (hseed : seed ≤ preparedRelativeEndpointInputBase earlyPower B) :
    let t := preparedRelativeEndpointInputScale m earlyPower B
    let T := preparedRelativeEndpointGeometryScale m t
    let K := preparedRelativeEndpointUniformKnob m t
    let Eearly := 2 * u + 4 * p + 12
    let nativeEarly := preparedConcreteSlicedForecastNativeLog m M nX Jalloc
      Pdim cost pRadius gainLog Qstride PF Pchart childCost Eearly
    let massEarly := preparedConcreteSlicedForecastMassLog m M nX Jalloc
      Pdim cost pRadius gainLog Qstride Pchart childCost Eearly
    let Ptest := preparedRelativeEndpointTestLog budget nativeEarly
    let Ecompare := preparedRelativeEndpointComparisonLog budget nativeEarly massEarly u p cost
    let nativeLate := preparedConcreteSlicedForecastNativeLog m M nX Jalloc
      Pdim cost pRadius gainLog Qstride PF Pchart childCost (Ecompare + 8)
    let massLate := preparedConcreteSlicedForecastMassLog m M nX Jalloc
      Pdim cost pRadius gainLog Qstride Pchart childCost (Ecompare + 8)
    let Pspatial := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
    let nativeAmbient := (max (max Pspatial (2 * max Ptest (3 * nativeLate + 3) + 1))
      (massLate + Ecompare + 8) + nativeForecastAmbientExponent m) ^ nativeForecastAmbientExponent m
    let modelRequired := actualForecastDataModelRequired budget nativeEarly massEarly u p
    let floorLog := (T + 10) ^ (2 * m + 20)
    1 ≤ T ∧ t ≤ T ∧ T ≤ K ∧ 1 ≤ K ∧
    Ptest ∈ Set.Icc 0 T ∧ Ecompare ∈ Set.Icc 0 T ∧
    nativeEarly ∈ Set.Icc 0 T ∧ massEarly ∈ Set.Icc 0 T ∧
    nativeLate ∈ Set.Icc 0 T ∧ massLate ∈ Set.Icc 0 T ∧
    modelRequired ∈ Set.Icc 0 T ∧ nativeAmbient ∈ Set.Icc 0 T ∧
    preparedRelativeEndpointMinimumLog seed 0 childCost cost floorLog ≤ K ∧
    preparedRelativeEndpointGoodLog Ptest ≤ K ∧
    preparedRelativeEndpointSigmaLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      preparedSlicedForecastPrimitiveCap Ptest Ecompare cost m ≤ K ∧
    preparedRelativeEndpointCoarseLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ))
      preparedSlicedForecastPrimitiveCap Ptest Ecompare ≤ K ∧
    preparedRelativeEndpointAmbientLog modelRequired nativeAmbient floorLog ≤ K ∧ floorLog ≤ K := by
  intro t T K Eearly nativeEarly massEarly Ptest Ecompare nativeLate massLate Pspatial nativeAmbient modelRequired floorLog
  have hInput := preparedRelativeEndpointInputScale_bounds m earlyPower hB
  have ht : 0 ≤ t := zero_le_one.trans hInput.1
  have hGeo := preparedRelativeEndpointGeometryScale_bounds m ht
  have hbase : preparedRelativeEndpointInputBase earlyPower B ≤ t := hInput.2.1
  have lift {a : ℝ} (ha : a ∈ Set.Icc 0 (preparedRelativeEndpointInputBase earlyPower B)) :
      a ∈ Set.Icc 0 t := ⟨ha.1, ha.2.trans hbase⟩
  have liftT {a : ℝ} (ha : a ∈ Set.Icc 0 t) : a ∈ Set.Icc 0 T :=
    ⟨ha.1, ha.2.trans hGeo.2.1⟩
  obtain ⟨hSpatial, _, _, _, _, hD, hCap, _, _, _, _, _, _, _⟩ :=
    preparedRelativeEndpointInputScale_setup_bounds m earlyPower M nX Jalloc hB hDbase hDmod
      hPdim hcost hRadius hGain hStride hChart hPF hChild
  obtain ⟨hTest, hCompare, hnEarly, hmEarly, hnLate, hmLate, hModel, hAmbient⟩ :=
    (exists_preparedRelativeEndpointForecast_budget m).choose_spec.2 M nX Jalloc ht
      (hDbase.trans hbase) (hDmod.trans hbase) (lift hPdim) (lift hcost) (lift hRadius)
      (lift hGain) (lift hStride) (lift hPF) (lift hChart) (lift hChild) (lift hu)
      (lift hp) (lift hbudget) hSpatial
  have up {a : ℝ} (ha : a ∈ Set.Icc 0 ((t + preparedRelativeEndpointForecastExponent m) ^
      preparedRelativeEndpointForecastExponent m)) : a ∈ Set.Icc 0 T :=
    ⟨ha.1, ha.2.trans hGeo.2.2⟩
  have hTest' : Ptest ∈ Set.Icc 0 T := up hTest
  have hCompare' : Ecompare ∈ Set.Icc 0 T := up hCompare
  have hnEarly' : nativeEarly ∈ Set.Icc 0 T := up hnEarly
  have hmEarly' : massEarly ∈ Set.Icc 0 T := up hmEarly
  have hnLate' : nativeLate ∈ Set.Icc 0 T := up hnLate
  have hmLate' : massLate ∈ Set.Icc 0 T := up hmLate
  have hModel' : modelRequired ∈ Set.Icc 0 T := up hModel
  have hAmbient' : nativeAmbient ∈ Set.Icc 0 T := up hAmbient
  obtain ⟨hK, hTK, hMin, hGood, hSigma, hCoarse, hEnd⟩ :=
    preparedRelativeEndpointUniformKnob_bounds m ht
      (hseed.trans (hbase.trans hGeo.2.1))
      ((lift hChild).2.trans hGeo.2.1) (liftT (lift hcost)) hTest' hCompare'
      (liftT hD) (liftT hCap) hModel' hAmbient'
  have hFloor : floorLog ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hEnd
  exact ⟨hGeo.1, hGeo.2.1, hTK, hK, hTest', hCompare', hnEarly', hmEarly', hnLate', hmLate',
    hModel', hAmbient', hMin, hGood, hSigma, hCoarse, hEnd, hFloor⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CanonicalZeroLayerBudgetedInitialization
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_allocatedZeroLayerInitialization_power_budget
    (s n₀ Cinit : ℕ) (extra : ℝ) (hextra : 0 ≤ extra) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (p : ℝ), 2 ≤ p →
      let q := p + extra + (n₀ : ℝ) + 2
      let b := (p + 2) ^ C
      p + extra ≤ b ∧ (q + 2) ^ Cinit ≤ b ∧
      Real.exp (-b) ≤ Real.exp (-((q + 2) ^ Cinit)) ∧
      ∀ D : ℕ, D ≤ ⌊p + extra⌋₊ →
        (D : ℝ) ≤ b ∧
        Real.exp (-b) ≤
          ((Real.exp (-p) / 4) / (((D + 1) * (s + 1) ^ D : ℕ) : ℝ)) *
            Real.exp (-((q + 2) ^ Cinit)) := by
  let E : ℕ := ⌈extra⌉₊
  let rankPoly : Polynomial ℕ := Polynomial.X + Polynomial.C E
  let depth : Polynomial ℕ := (Polynomial.X + Polynomial.C (E + n₀ + 4)) ^ Cinit
  let massLog : Polynomial ℕ :=
    depth + Polynomial.X + rankPoly + 5 + rankPoly * Polynomial.C (s + 1)
  obtain ⟨C, hC, hbudget⟩ :=
    exists_natPolynomial_fixed_power_budget (rankPoly + depth + massLog)
  refine ⟨C, hC, ?_⟩
  intro p hp q b
  let r : ℝ := p + E
  let L : ℝ := (p + E + n₀ + 4) ^ Cinit
  let T : ℝ := L + p + r + 5 + r * (s + 1)
  have hp0 : 0 ≤ p := by linarith
  have hE : extra ≤ (E : ℝ) := Nat.le_ceil extra
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hT0 : 0 ≤ T := by dsimp only [T]; positivity
  have hbudget' : r + L + T ≤ b := by
    simpa [rankPoly, depth, massLog, Polynomial.eval₂_pow, r, L, T, b,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc] using hbudget p hp0
  have hrb : r ≤ b := by linarith
  have hLb : L ≤ b := by linarith
  have hTb : T ≤ b := by linarith
  have hcost : p + extra ≤ r := by dsimp only [r]; linarith
  have hnorm : (q + 2) ^ Cinit ≤ L := by
    apply pow_le_pow_left₀
      (by dsimp only [q]; positivity)
      (by dsimp only [q]; linarith)
  have hnormalization : (q + 2) ^ Cinit ≤ b := hnorm.trans hLb
  refine ⟨hcost.trans hrb, hnormalization,
    Real.exp_le_exp.mpr (neg_le_neg hnormalization), ?_⟩
  intro D hD
  have hDr : (D : ℝ) ≤ p + extra :=
    (Nat.cast_le.mpr hD).trans (Nat.floor_le (add_nonneg hp0 hextra))
  refine ⟨hDr.trans (hcost.trans hrb), ?_⟩
  have hmassLog : (q + 2) ^ Cinit + p + (p + extra) + 5 +
      (p + extra) * (s + 1) ≤ T := by
    have hmul := mul_le_mul_of_nonneg_right hcost (show (0 : ℝ) ≤ s + 1 by positivity)
    dsimp only [T]
    linarith
  exact (Real.exp_le_exp.mpr (neg_le_neg (hmassLog.trans hTb))).trans
    (allocatedZeroLayerInitialization_mass_loss s D p (p + extra)
      ((q + 2) ^ Cinit) hDr)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def unconditionedCommonSide {n : ℕ} (P : Fin n → ℕ) : ℕ := 1 + ∑ i, P i

theorem unconditionedCommonSide_pos {n : ℕ} (P : Fin n → ℕ) :
    0 < unconditionedCommonSide P := by
  unfold unconditionedCommonSide
  omega

theorem le_unconditionedCommonSide {n : ℕ} (P : Fin n → ℕ) (j : Fin n) :
    P j ≤ unconditionedCommonSide P := by
  have hsum : P j ≤ ∑ i, P i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold unconditionedCommonSide
  omega

theorem unconditionedCommonSide_le {n : ℕ} (P : Fin n → ℕ)
    (hpos : ∀ i, 0 < P i) (hcompare : ∀ i j, P i ≤ 2 ^ (n + 1) * P j)
    (j : Fin n) :
    unconditionedCommonSide P ≤ (1 + n * 2 ^ (n + 1)) * P j := by
  have hsum : (∑ i, P i) ≤ n * (2 ^ (n + 1) * P j) := by
    calc
      _ ≤ ∑ _i : Fin n, 2 ^ (n + 1) * P j := Finset.sum_le_sum (fun i _ => hcompare i j)
      _ = _ := by simp
  calc
    unconditionedCommonSide P = 1 + ∑ i, P i := rfl
    _ ≤ P j + n * (2 ^ (n + 1) * P j) := Nat.add_le_add (hpos j) hsum
    _ = _ := by ring

@[simp] theorem unconditionedCommonSide_cast {n : ℕ} (P : Fin n → ℕ) :
    (unconditionedCommonSide P : ℝ) = 1 + unconditionedResidueSiteBound P := by
  simp [unconditionedCommonSide, unconditionedResidueSiteBound]

theorem unconditionedCommonSide_density {n : ℕ} (P : Fin n → ℕ)
    (hpos : ∀ i, 0 < P i) (hcompare : ∀ i j, P i ≤ 2 ^ (n + 1) * P j) :
    1 / ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) ^ n ≤
      (∏ i, (P i : ℝ)) / (unconditionedCommonSide P : ℝ) ^ n := by
  have hside : 0 < (unconditionedCommonSide P : ℝ) :=
    Nat.cast_pos.mpr (unconditionedCommonSide_pos P)
  have hfactor : 0 < ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) := by positivity
  have hprod : (unconditionedCommonSide P : ℝ) ^ n ≤
      ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) ^ n * ∏ i, (P i : ℝ) := by
    calc
      _ = ∏ _i : Fin n, (unconditionedCommonSide P : ℝ) := by simp
      _ ≤ ∏ i : Fin n, ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) * (P i : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => hside.le)
        intro i _
        exact_mod_cast unconditionedCommonSide_le P hpos hcompare i
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  apply (div_le_div_iff₀ (pow_pos hfactor _) (pow_pos hside _)).mpr
  simpa only [one_mul, mul_one, mul_comm] using hprod

theorem unconditionedCommonSide_root_budget {n : ℕ} (P : Fin n → ℕ) :
    1 + (n : ℝ) * (unconditionedCommonSide P : ℝ) ≤
      ((n : ℝ) + 1) * (1 + unconditionedResidueSiteBound P) := by
  rw [unconditionedCommonSide_cast]
  have hB : 0 ≤ unconditionedResidueSiteBound P :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  nlinarith

theorem unconditionedSpatialWidthCutoff_common_side_le {n : ℕ} (P : Fin n → ℕ)
    {τ L : ℝ} (hτ : 0 < τ) :
    unconditionedSpatialWidthCutoff ((n : ℝ) * (unconditionedCommonSide P : ℝ)) τ L ≤
      ((n : ℝ) + 1) *
        unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P) τ L := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hfactor : 0 ≤ (n : ℝ) + 1 := by positivity
  have hmax : 0 ≤ max (8 * (probabilityProfileLipschitz : ℝ)) L :=
    (by positivity : 0 ≤ 8 * (probabilityProfileLipschitz : ℝ)).trans (le_max_left _ _)
  unfold unconditionedSpatialWidthCutoff
  apply max_le
  · calc
      4 / τ ≤ ((n : ℝ) + 1) * (4 / τ) := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ.le,
          mul_nonneg hn (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hfactor
  · calc
      _ ≤ 8 * (((n : ℝ) + 1) * (1 + unconditionedResidueSiteBound P)) *
          max (8 * (probabilityProfileLipschitz : ℝ)) L / τ := by
        apply div_le_div_of_nonneg_right _ hτ.le
        apply mul_le_mul_of_nonneg_right _ hmax
        exact mul_le_mul_of_nonneg_left (unconditionedCommonSide_root_budget P) (by norm_num)
      _ = ((n : ℝ) + 1) * (8 * (1 + unconditionedResidueSiteBound P) *
          max (8 * (probabilityProfileLipschitz : ℝ)) L / τ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hfactor

theorem exists_unconditioned_late_prime_common_side_budget (n : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (p t : ℝ), 2 ≤ p → p ≤ t →
      ∃ (P : Fin n → ℕ) (hprime : ∀ i, (P i).Prime) (S : ℕ),
        Function.Injective P ∧ (∀ i j, P i ≤ 2 ^ (n + 1) * P j) ∧
        (∀ i, Real.exp t ≤ (P i : ℝ) ∧ (P i : ℝ) ≤ Real.exp (t + (n : ℝ) + 2)) ∧
        (∀ i, Real.exp p ≤ (P i : ℝ)) ∧
        S = 1 + ∑ i, P i ∧ 0 < S ∧ (∀ i, P i ≤ S) ∧
        (∀ i, S ≤ (1 + n * 2 ^ (n + 1)) * P i) ∧
        1 / ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) ^ n ≤
          (∏ i, (P i : ℝ)) / (S : ℝ) ^ n ∧
        ∀ d : ℕ, (d : ℝ) ≤ p →
          let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
          unconditionedSpatialWidthCutoff ((n : ℝ) * (S : ℝ))
            (unconditionedSpatialTrimFraction d (Real.exp (-p)))
            (unconditionedCollisionWidth P (Real.exp (-p))) ≤ Real.exp ((t + 2) ^ E) := by
  obtain ⟨E, hE, hchoose⟩ := exists_unconditioned_late_prime_side_budget n
  refine ⟨E + n + 3, by omega, ?_⟩
  intro p t hp hpt
  obtain ⟨P, hprime, hinj, hcompare, hrange, hearly, hcutoff⟩ := hchoose p t hp hpt
  refine ⟨P, hprime, unconditionedCommonSide P, hinj, hcompare, hrange, hearly, rfl,
    unconditionedCommonSide_pos P, le_unconditionedCommonSide P,
    unconditionedCommonSide_le P (fun i => (hprime i).pos) hcompare,
    unconditionedCommonSide_density P (fun i => (hprime i).pos) hcompare, ?_⟩
  intro d hd
  let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
  have hτ : 0 < unconditionedSpatialTrimFraction d (Real.exp (-p)) := by
    unfold unconditionedSpatialTrimFraction
    positivity
  exact (unconditionedSpatialWidthCutoff_common_side_le P hτ).trans
    ((mul_le_mul_of_nonneg_left (hcutoff d hd) (by positivity)).trans
      (commonSide_exp_absorption n E (by linarith : 0 ≤ t)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def unconditionedCommonSideScalarRatio (n : ℕ) : ℕ :=
  1 + n * unconditionedScalarPrimeRatio n

theorem unconditionedCommonSide_scalar_bound {n : ℕ} (P : Fin n → ℕ)
    {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ j, (P j : ℝ) ≤ (unconditionedScalarPrimeRatio n : ℝ) * Real.exp t) :
    (unconditionedCommonSide P : ℝ) ≤
      (unconditionedCommonSideScalarRatio n : ℝ) * Real.exp t := by
  have hsum : unconditionedResidueSiteBound P ≤
      (n : ℝ) * ((unconditionedScalarPrimeRatio n : ℝ) * Real.exp t) := by
    calc
      _ ≤ ∑ _j : Fin n, (unconditionedScalarPrimeRatio n : ℝ) * Real.exp t :=
        Finset.sum_le_sum (fun j _ => hP j)
      _ = _ := by simp
  rw [unconditionedCommonSide_cast]
  unfold unconditionedCommonSideScalarRatio
  push_cast
  nlinarith [Real.one_le_exp_iff.mpr ht]

theorem unconditionedCommonSide_scalar_bound_of_range {n : ℕ} (P : Fin n → ℕ)
    {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ j, (P j : ℝ) ≤ Real.exp (t + (n : ℝ) + 2)) :
    (unconditionedCommonSide P : ℝ) ≤
      (unconditionedCommonSideScalarRatio n : ℝ) * Real.exp t :=
  unconditionedCommonSide_scalar_bound P ht
    (fun j => (hP j).trans (unconditionedScalarPrimeRatio_exp_bound n t))

noncomputable def unconditionedCommonSideExtra (n : ℕ) : ℝ :=
  Real.log ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ)

theorem unconditionedCommonSideExtra_nonneg (n : ℕ) :
    0 ≤ unconditionedCommonSideExtra n := by
  apply Real.log_nonneg
  exact_mod_cast (by omega : 1 ≤ 1 + n * 2 ^ (n + 1))

@[simp] theorem exp_unconditionedCommonSideExtra (n : ℕ) :
    Real.exp (unconditionedCommonSideExtra n) = ((1 + n * 2 ^ (n + 1) : ℕ) : ℝ) := by
  exact Real.exp_log (by positivity)

theorem unconditionedCommonSide_le_exp_extra_mul {n : ℕ} (P : Fin n → ℕ)
    (hpos : ∀ j, 0 < P j) (hcompare : ∀ i j, P i ≤ 2 ^ (n + 1) * P j)
    (j : Fin n) :
    (unconditionedCommonSide P : ℝ) ≤
      Real.exp (unconditionedCommonSideExtra n) * (P j : ℝ) := by
  rw [exp_unconditionedCommonSideExtra]
  exact_mod_cast unconditionedCommonSide_le P hpos hcompare j

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

theorem exists_allocatedZeroLayer_budgeted_initialization (s n₀ : ℕ) :
    ∃ Cshape Cinput : ℕ, 2 ≤ Cshape ∧ Cshape ≤ Cinput ∧
    ∀ {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin 0 → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin 0 → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin 0 → ℝ}
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))],
    ∀ (S : LayerSamplerScale (G := G) B U b R σ)
      (_eG : G ≃ Fin n₀)
      (P : Fin n₀ → ℕ) [∀ j, NeZero (P j)] (_i : X)
      {p a Λ : ℝ},
      2 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ j, P j ≤ S.value) →
      (∀ j, (S.value : ℝ) ≤ Real.exp (unconditionedCommonSideExtra n₀) * (P j : ℝ)) →
      ∀ (d₀ : ℕ), RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ j, (P j).Prime) → Function.Injective P →
      (∀ j k, P j ≤ 2 ^ (n₀ + 1) * P k) →
      (∀ j, Real.exp p ≤ (P j : ℝ)) →
      ∀ (N : X → ℕ),
      (∀ x, unconditionedSpatialWidthCutoff
        ((Fintype.card (LayerSamplerVariables G I n B) : ℝ) * S.value)
        (unconditionedSpatialTrimFraction (Fintype.card X) (Real.exp (-p)))
        (unconditionedCollisionWidth P (Real.exp (-p))) ≤ (N x : ℝ)) →
      ∀ (f : (X → ℤ) → ℝ),
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
      a + (Real.exp (-p)) ≤ (𝔼 x ∈ integerBox N, f x) →
      let τ := unconditionedSpatialTrimFraction (Fintype.card X) (Real.exp (-p))
      let shape := (p + 2) ^ Cshape
      let input := (p + 2) ^ Cinput
      ∃ (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
          N poly hm τ 1 (fun _ => 1) {0} 0)
        (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables G I n B) s d),
        d ≤ d₀ ∧ (d : ℝ) ≤ shape ∧
        (patch.kernel.lip : ℝ) ≤ Real.exp shape ∧
        (∀ j, realPolynomialMass (patch.form.center j) ≤ shape) ∧
        letI := polynomialShearIndexFintype patch.weight patch.weight_pos
        ∀ [TopologicalSpace (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
          [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
          [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)]
          [T2Space (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)],
        ∃ M : ℝ≥0, patch.ExternalObservableRegularity M input ∧
        ∃ Q : AllocatedExternalCandidateProblem (E := E) A
          (polynomialShearNilmanifold patch.weight s patch.weight_le)
          (RationalTorus.trivialFiltration s) 0 1
          (fun _ y => (patch.shearObservable y : ℂ))
          (fun x => ((f x - Λ : ℝ) : ℂ))
          input (Real.exp (-input)) (Real.exp (-input)),
          Q.centerLift = allocatedZeroLayerCenterLift U ∧
          ∀ z, (Q.chart z).keep = fun _ => True := by
  obtain ⟨Cinit, _, hinit⟩ := exists_allocatedZeroLayer_commonSide_initialization_uniform s
  obtain ⟨Cshape, hCshape, hbudget⟩ := exists_allocatedZeroLayerInitialization_power_budget
    s n₀ Cinit (unconditionedCommonSideExtra n₀) (unconditionedCommonSideExtra_nonneg n₀)
  obtain ⟨Cobs, hCobs, hobs⟩ := exists_polynomialPatch_external_observable_budget s
  let Cinput := (Cshape + 1) * Cobs
  have hshapeInput : Cshape ≤ Cinput := by
    dsimp only [Cinput]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨Cshape, Cinput, hCshape, hshapeInput, ?_⟩
  intro G X _ _ I E J _ _ n B _ U b R σ hb o hR hσ poly hm _ S eG P _ i
    p a Λ hp ha hΛ hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff
    N hN f hf hfree hmean τ shape input
  have hp0 : 0 ≤ p := by linarith
  have hsurplus1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hvars : Fintype.card (LayerSamplerVariables G I n B) = n₀ := by
    rw [zeroLayerVariables_card]
    exact (Fintype.card_congr eG).trans (Fintype.card_fin n₀)
  have hsource := hinit (E := E) B U b hb o hR hσ poly hm S n₀ eG P i hp0 ha hΛ
    (Real.exp_pos _) hsurplus1 (unconditionedCommonSideExtra_nonneg n₀)
    hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean
  dsimp only at hsource
  rw [hvars] at hsource
  obtain ⟨A, d, patch, hd, hdD, hLip, hcenter, hproblem⟩ := hsource
  let : Fintype (PolynomialShearIndex patch.weight) := polynomialShearIndexFintype patch.weight patch.weight_pos
  obtain ⟨Pinit, hcenterLift, hkeep⟩ := hproblem
  have hb := hbudget p hp
  dsimp only at hb
  have hdFloor : d ≤ ⌊p + unconditionedCommonSideExtra n₀⌋₊ := hdD.trans (Nat.min_le_right _ _)
  have hrank : (d : ℝ) ≤ shape := (hb.2.2.2 d hdFloor).1
  have hshape0 : 0 ≤ shape := pow_nonneg (by linarith) _
  have hshape1 : 1 ≤ shape := one_le_pow₀ (by linarith : 1 ≤ p + 2)
  have hshapeLe : shape ≤ input := pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hshapeInput
  have hshift : shape + 2 ≤ (p + 2) ^ (Cshape + 1) := by
    rw [pow_succ']
    change shape + 2 ≤ (p + 2) * shape
    nlinarith
  have hobsLe : (shape + 2) ^ Cobs ≤ input := by
    calc
      _ ≤ ((p + 2) ^ (Cshape + 1)) ^ Cobs := pow_le_pow_left₀ (by positivity) hshift _
      _ = input := by dsimp only [input, Cinput]; rw [pow_mul]
  have hLipShape : (patch.kernel.lip : ℝ) ≤ Real.exp shape :=
    hLip.trans (Real.exp_le_exp.mpr hb.2.1)
  have hcenterShape : ∀ j, realPolynomialMass (patch.form.center j) ≤ shape :=
    fun j => (hcenter j).trans hb.2.1
  refine ⟨A, d, patch, hd, hrank, hLipShape, hcenterShape, ?_⟩
  intro _ _ _ _
  have hregularity := PolynomialPatch.ExternalObservableRegularity.mono patch
    (hobs patch shape hshape0 hrank hcenterShape hLipShape) hobsLe
  let D := min d₀ ⌊p + unconditionedCommonSideExtra n₀⌋₊
  have hmass := (hb.2.2.2 D (Nat.min_le_right _ _)).2
  have he : Real.exp (-input) ≤ Real.exp (-shape) := Real.exp_le_exp.mpr (neg_le_neg hshapeLe)
  let ref := Pinit.budgetRefinement (hb.1.trans hshapeLe) (he.trans hmass) (he.trans hb.2.2.1)
  refine ⟨⟨shape, hshape0⟩, hregularity, ref.problem, ?_, ?_⟩
  · exact hcenterLift
  · exact hkeep

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct NNReal

namespace CanonicalEmptyLayerGeometry

noncomputable def zeroLayerScale (G : Type) [Fintype G] (side : ℕ) (hside : 0 < side) :
    LayerSamplerScale (G := G) (B 0) (U 0) (b 0) (fun _ => 1) (fun _ => 1) :=
  emptyLayerSamplerScale (B 0) (U 0) (b 0) side hside (fun j => Fin.elim0 j)

@[simp] theorem zeroLayerScale_value (G : Type) [Fintype G] (side : ℕ) (hside : 0 < side) :
    (zeroLayerScale G side hside).value = side := rfl

theorem zeroLayer_one_pos (j : Fin 0) : (0 : ℝ) < 1 := Fin.elim0 j

end CanonicalEmptyLayerGeometry

local notation "C0" => CanonicalEmptyLayerGeometry.B 0
local notation "U0" => CanonicalEmptyLayerGeometry.U 0
local notation "b0" => CanonicalEmptyLayerGeometry.b 0
local notation "hb0" => CanonicalEmptyLayerGeometry.hb 0
local notation "o0" => CanonicalEmptyLayerGeometry.o 0
local notation "pos0" => CanonicalEmptyLayerGeometry.zeroLayer_one_pos

theorem exists_canonicalZeroLayer_budgeted_initialization (s n₀ : ℕ) :
    ∃ Cshape Cinput : ℕ, 2 ≤ Cshape ∧ Cshape ≤ Cinput ∧
    ∀ (nX side : ℕ) (hside : 0 < side)
      (P : Fin n₀ → ℕ) [∀ j, NeZero (P j)] (_i : Fin nX)
      {p a Λ : ℝ},
      2 ≤ p → 0 ≤ a → Λ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ j, P j ≤ side) →
      (∀ j, (side : ℝ) ≤ Real.exp (unconditionedCommonSideExtra n₀) * (P j : ℝ)) →
      ∀ d₀ : ℕ, RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
      (∀ j, (P j).Prime) → Function.Injective P →
      (∀ j k, P j ≤ 2 ^ (n₀ + 1) * P k) →
      (∀ j, Real.exp p ≤ (P j : ℝ)) →
      ∀ N : Fin nX → ℕ,
      (∀ x, unconditionedSpatialWidthCutoff ((n₀ : ℝ) * side)
        (unconditionedSpatialTrimFraction nX (Real.exp (-p)))
        (unconditionedCollisionWidth P (Real.exp (-p))) ≤ (N x : ℝ)) →
      ∀ f : (Fin nX → ℤ) → ℝ,
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
      a + Real.exp (-p) ≤ (𝔼 x ∈ integerBox N, f x) →
      let S := CanonicalEmptyLayerGeometry.zeroLayerScale (Fin n₀) side hside
      let τ := unconditionedSpatialTrimFraction (Fintype.card (Fin nX)) (Real.exp (-p))
      let shape := (p + 2) ^ Cshape
      let input := (p + 2) ^ Cinput
      ∃ (A : AllocatedExternalCandidateSampler C0 U0 b0 S hb0 o0 pos0 pos0
          N (CanonicalEmptyLayerGeometry.poly 0 (Fin nX))
          (CanonicalEmptyLayerGeometry.poly_mem 0 (Fin nX)) τ 1 (fun _ => 1) {0} 0)
        (d : ℕ) (patch : PolynomialPatch (LayerSamplerVariables (Fin n₀)
          (CanonicalEmptyLayerGeometry.I 0) (CanonicalEmptyLayerGeometry.n 0) C0) s d),
        d ≤ d₀ ∧ (d : ℝ) ≤ shape ∧
        (patch.kernel.lip : ℝ) ≤ Real.exp shape ∧
        (∀ j, realPolynomialMass (patch.form.center j) ≤ shape) ∧
        let := polynomialShearIndexFintype patch.weight patch.weight_pos
        let := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
        let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
        let := realification_moduleTopology_t2 (polynomialShearOrderedBasis patch.weight)
        ∃ M : ℝ≥0, patch.ExternalObservableRegularity M input ∧
        ∃ Q : AllocatedExternalCandidateProblem (E := CanonicalEmptyLayerGeometry.I 0) A
          (polynomialShearNilmanifold patch.weight s patch.weight_le)
          (RationalTorus.trivialFiltration s) 0 1
          (fun _ y => (patch.shearObservable y : ℂ))
          (fun x => ((f x - Λ : ℝ) : ℂ))
          input (Real.exp (-input)) (Real.exp (-input)),
          Q.centerLift = allocatedZeroLayerCenterLift U0 ∧
          ∀ z, (Q.chart z).keep = fun _ => True := by
  obtain ⟨Cshape, Cinput, hshape, hinput, hinit⟩ :=
    exists_allocatedZeroLayer_budgeted_initialization s n₀
  refine ⟨Cshape, Cinput, hshape, hinput, ?_⟩
  intro nX side hside P _ i p a Λ hp ha hΛ hPS hratio d₀ habsolute
    hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean S τ shape input
  have hsize : ∀ x, unconditionedSpatialWidthCutoff
      ((Fintype.card (LayerSamplerVariables (Fin n₀) (CanonicalEmptyLayerGeometry.I 0)
        (CanonicalEmptyLayerGeometry.n 0) C0) : ℝ) * S.value)
      (unconditionedSpatialTrimFraction (Fintype.card (Fin nX)) (Real.exp (-p)))
      (unconditionedCollisionWidth P (Real.exp (-p))) ≤ (N x : ℝ) := by
    simpa only [S, zeroLayerVariables_card, Fintype.card_fin, CanonicalEmptyLayerGeometry.zeroLayerScale_value]
      using hN
  have hdec : instDecidableEqFin nX = (fun a b : Fin nX => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hmean
  have hsource := hinit (E := CanonicalEmptyLayerGeometry.I 0) C0 U0 b0 hb0 o0 pos0 pos0
      (CanonicalEmptyLayerGeometry.poly 0 (Fin nX))
      (CanonicalEmptyLayerGeometry.poly_mem 0 (Fin nX)) S (Equiv.refl _) P i
      hp ha hΛ hPS hratio d₀ habsolute hprime hdistinct hcomparable hcutoff N hsize
      f (by simpa using hf) (by simpa using hfree) hmean
  obtain ⟨A, d, patch, hd, hrank, hLip, hcenter, hrest⟩ := hsource
  refine ⟨A, d, patch, hd, hrank, hLip, hcenter, ?_⟩
  let := polynomialShearIndexFintype patch.weight patch.weight_pos
  let := moduleTopology ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] PolynomialShearLieAlgebra patch.weight ℚ)
  let := realification_moduleTopology_t2 (polynomialShearOrderedBasis patch.weight)
  dsimp only
  simpa only [input] using hrest

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnconditionedCommonSideScalarRatioBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem unconditionedCommonSideScalarRatio_two_le {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ unconditionedCommonSideScalarRatio n := by
  have hmul := Nat.mul_le_mul hn (unconditionedScalarPrimeRatio_two_le n)
  unfold unconditionedCommonSideScalarRatio
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedSourceGeometryNormalizedPatchConclusion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m : ℕ} {G X J₀ : Type} [Fintype G] [Fintype X]
variable (prep : RankPreparationFamily X J₀ m)
variable {preparationP : ℝ} {Rprep : ℕ}
variable (hprep : prep.PreparedHeights preparationP Rprep)
variable (hpPrep : 0 ≤ preparationP) (hRprep : 1 ≤ Rprep)
variable {I Eout : Fin m → Type} [∀ j, Fintype (I j)]
  [∀ j, Fintype (Eout j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B (fun j : Fin m => (prep j).space) b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {N : X → ℕ} {τ ξ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S Dmod (allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) τ (Real.exp (-cost) / 2))
variable (qnum qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j))
  (euclideanSubspace ((fun j : Fin m => (prep j).space) j)))]
variable (ν : ∀ j, Measure (euclideanSubspace ((fun j : Fin m => (prep j).space) j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (EuclideanJetLayers (fun j : Fin m => (prep j).space) (fun _ : Fin m => Unit))]
variable {stride : X → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) (fun j : Fin m => (prep j).space)}
variable {A : AllocatedExternalCandidateSampler B (fun j : Fin m => (prep j).space) b S hb o hR hσ N (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
  τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem.Conclusion
local instance : Nonempty A.Site := A.site_nonempty
variable {Y M : Type} [LieRing M] [LieAlgebra ℚ M] {degree d t : ℕ}
variable (patch : PolynomialPatch Y degree d) [Fintype (PolynomialShearIndex patch.weight)]
variable {Fmark : NilpotentLieFiltration M t}
variable {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
variable {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) (fun j : Fin m => (prep j).Coord))}
variable (f : (X → ℤ) → ℝ) (lam : ℝ)
variable {chartCost massThreshold scoreThreshold outputMass outputScore : ℝ}
variable {P : AllocatedExternalCandidateProblem (E := Eout) A
  (polynomialShearNilmanifold patch.weight degree patch.weight_le) Fmark φ marked
  (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
  chartCost massThreshold scoreThreshold}
variable (out : P.Conclusion cost outputMass outputScore)
variable {δbase PpresBase : ℝ}
variable (path : ∀ _z : out.retained, ActualFixedSpatialForecastPath (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S hR hσ Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B (fun j : Fin m => (prep j).space) b S (fun _ => 0)) (S.value : ℝ) N τ δbase s.P s.Pbad PpresBase)
variable (hkeep : ∀ z : out.retained, ∀ k,
  (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔ qnum.Hchild ≤ A.sides k)
variable (hkernel : Nonempty G) (hcutoff : qnum.Hchild ≤ S.value)
variable (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
variable (hdensity : qnum.δ ≤ Real.exp (-cost)) (hlog : cost + 1 ≤ qnum.v)
variable (hprescribed : cost + 1 ≤ s.Ppres) (hstride : 2 * Real.exp cost ≤ qnum.Ptail)

local notation "input" z => out.denseSliceInput s qnum z (hkeep z) (ActualFixedSpatialForecastPath.commonTuple (path z))
  hkernel hcutoff hlate hdensity le_rfl hlog hprescribed hstride
local notation "member" z => ActualFixedSpatialForecastPath.toDenseSliceMember (path z) (input z)

include ν hpPrep hRprep in

theorem relativePatchSliceConclusion_of_actual_prepared_candidate
    (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
    (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget precision C Ecompare Ptest Rrank Crecovered : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : qnum.capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ qnum.E)
    (hPrecision : actualForecastDataModelRequired localBudget qnum.Pnative qnum.massLog u p ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp qnum.capLog)))
    (hexcess : letI : Nonempty A.Site := A.site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcostSlice : cost ≤ pSlice) (hchartCost : chartCost ≤ pSlice)
    (htest : 2 ≤ pTest)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hσ1 : ∀ j, σ j ≤ 1)
    {tagCount : ℕ} (e : Fin tagCount ≃ prep.PreparedCoordinate)
    {scoreLog massLogTransfer : ℝ}
    (hTransferMass : 0 ≤ massLogTransfer)
    (hscoreLower : Real.exp (-scoreLog) ≤ outputScore)
    (hmassLower : Real.exp (-massLogTransfer) ≤ outputMass)
    (hU : scoreLog + massLogTransfer + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * qnum.Pnative + 3))
        (2 * u + 4 * p + max 0 qnum.massLog + 20) + 2 +
      massLogTransfer + scoreLog + 8 ≤ Ecompare)
    (hcommonTest : max localBudget (3 * qnum.Pnative + 3) ≤ Ptest)
    (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      s.D (s.D + s.slicedComparisonSourceLog Ptest + 4) (cost + 1)
      (2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14) m))
    (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) (fun j : Fin m => (prep j).space) b R S.value
      (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).1)
        ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).2 : ℝ)) τ)
    (hEprec : 0 ≤ qLate.massLog + Ecompare + 8)
    (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (N i : ℝ))
    (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank ((fun j : Fin m => (prep j).space) j) ((fun j : Fin m => (prep j).poly) j))
    (sampleFn : out.retained → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : out.retained → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hglobal : ∀ z : out.retained, AllocatedCenteredRecoveredSampleReadAt B (fun j : Fin m => (prep j).space) bW b hb o S hR hσ
      (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1) (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) spatial kernel block Crecovered
      center (path z).center (path z).base (sampleFn z) (readFn z))
    (hcost : 0 ≤ cost) (hE : 0 ≤ Ecompare) (hτ1 : τ ≤ 1)
    (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) Ecompare ≤ S.value)
    (hξsmall : ξ ≤ Real.exp (-(2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14)))
    (hEdata : Ecompare + 8 ≤ qLate.E)
    (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
      (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ))
    (hprimes : ∀ z, (path z).primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊)
    (hexponent : ∀ z, (path z).exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
    (hbase : ∀ z, (path z).base = z.val.1.val)
    (hnoise : ∀ z, (path z).noise = z.val.2.val)
    (hsample : ∀ z, (path z).sample = sampleFn z z.val.2.val)
    (hread : ∀ z, (path z).read = allocatedReplaceReadNoise B z.val.2.val
      (allocatedJointFrameRead z.val.1.val (readFn z z.val.2.val)))
    (hcenter : ∀ z : out.retained, (path z).center = P.centerLift)
    (hcoord : ∀ j, (Fintype.card (prep j).Coord : ℝ) ≤ preparationP)
    (hbW : ∀ j a, ‖(bW j a).val‖ ≤
      Real.exp ((preparationP + 2) ^ preparedIntegralBasisExponent m))
    (patchCutoff : ℕ) (hPatchCutoff : 0 < patchCutoff)
    (hsmall : 2 / (patchCutoff : ℝ) ≤ 1 / 2)
    {qLog : ℝ}
    (hqLog : ∀ z : out.retained,
      ((member z).slice.path.referenceRetainedCRTModulus patchCutoff : ℝ) ≤ Real.exp qLog)
    {d₀ old removed : ℕ}
    (hm : m ≤ degree) (hprepared : (∑ j, (prep j).rank) ≤ m * removed)
    (hremoved : removed ≤ old) (hreturned : d ≤ d₀ + degree * (old - removed))
    {patchCost budget δ ε : ℝ}
    (hPatchCost : relativePatchComplexity patch ≤ patchCost)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (haccuracy : 4 / (patchCutoff : ℝ) ≤ δ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hdiscount : (1 + δ) * (1 - ε) ≤ 1 - δ)
    (hFinalBudget : 1 ≤ budget)
    (hRankBudget : ((d₀ + degree * old : ℕ) : ℝ) ≤ budget)
    (hDmodBudget : (Dmod : ℝ) ≤ budget)
    (hMatrixBudget : qLog + (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget)
    (hPatchCostBudget : patchCost ≤ budget)
    (hcapLog : qnum.capLog ≤ budget) (hPnative : qnum.Pnative ≤ budget)
    (hScoreBudget : scoreLog ≤ budget)
    (hFinalLarge : ∀ i, Real.exp (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) ≤
      (N i : ℝ)) :
    RelativePatchSliceConclusion degree N f ((1 - ε) * lam) (d₀ + degree * old)
      (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) := by
  classical
  let : Nonempty A.Site := A.site_nonempty
  obtain ⟨z, hz⟩ := out.exists_actual_shear_buffered_forecast_score
    (s := s) (qnum := qnum) (qLate := qLate) (bW := bW) (ν := ν)
    (patch := patch) (f := f) (lam := lam) (path := path)
    (hkeep := hkeep) (hkernel := hkernel) (hcutoff := hcutoff) (hlate := hlate)
    (hdensity := hdensity) (hlog := hlog) (hprescribed := hprescribed) (hstride := hstride)
    hδlate hHlate hvlate hTaillate hξone hmargin hu hp hbudget hSliceLog hC hCp hCap
    hAccuracy hPrecision hdirect hexcess hSlice hcostSlice hchartCost htest hf hlam
    hσ1 (fun j => (hprep j).1) e hTransferMass hscoreLower hmassLower hU hEcompare
    hcommonTest hσbound hκ hEprec hlarge hRrank hrank sampleFn readFn hglobal hcost hE
    hτ1 hfloor hξsmall hEdata hNgrid hprimes hexponent hbase hnoise hsample hread
  have hc : P.centerLift = (member z).slice.path.center := by
    rw [ActualFixedSpatialForecastPath.toDenseSliceMember_center]
    exact (hcenter z).symm
  have hs := (member z).prepared_shear_buffered_score_of_actual_target
    prep s qnum o bW hb e patch out.ambient P.centerLift hc (fun j => (hprep j).2.1)
    (majorPhasePlateauKernel tagCount) f lam hz
  have hFinalScore : Real.exp (-budget) ≤ outputScore :=
    (Real.exp_le_exp.mpr (neg_le_neg hScoreBudget)).trans hscoreLower
  exact (member z).relativePatchSliceConclusion_of_prepared_shear_score
    prep s qnum o bW hb e hprep hpPrep hRprep hcoord hbW
    patchCutoff hPatchCutoff hsmall (hqLog z) hm hprepared hremoved hreturned
    patch out.ambient hPatchCost f hf hlam hδ haccuracy hε hdiscount hs
    hFinalBudget hRankBudget hDmodBudget hMatrixBudget hPatchCostBudget hcapLog hPnative
    hFinalScore hFinalLarge

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m : ℕ} {G X J₀ : Type} [Fintype G] [Fintype X]
variable (prep : RankPreparationFamily X J₀ m)
variable {preparationP : ℝ} {Rprep : ℕ}
variable (hprep : prep.PreparedHeights preparationP Rprep)
variable (hpPrep : 0 ≤ preparationP) (hRprep : 1 ≤ Rprep)
variable {I Eout : Fin m → Type} [∀ j, Fintype (I j)]
  [∀ j, Fintype (Eout j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B (fun j : Fin m => (prep j).space) b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp] {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)}
variable {N : X → ℕ} {τ ξ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S Dmod (allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) τ (Real.exp (-cost) / 2))
variable (qnum qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j))
  (euclideanSubspace ((fun j : Fin m => (prep j).space) j)))]
variable (ν : ∀ j, Measure (euclideanSubspace ((fun j : Fin m => (prep j).space) j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (EuclideanJetLayers (fun j : Fin m => (prep j).space) (fun _ : Fin m => Unit))]
variable {stride : X → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) (fun j : Fin m => (prep j).space)}
variable {A : AllocatedExternalCandidateSampler B (fun j : Fin m => (prep j).space) b S hb o hR hσ N (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
  τ ξ stride cells center}

namespace AllocatedExternalCandidateProblem
local instance : Nonempty A.Site := A.site_nonempty
variable {Y : Type} {degree d : ℕ}
variable (patch : PolynomialPatch Y degree d) [Fintype (PolynomialShearIndex patch.weight)]
variable (f : (X → ℤ) → ℝ) (lam : ℝ)
variable {chartCost childCost normBudget : ℝ} {rankBound : ℕ}
variable {productive : Finset A.Path}
variable (P : AllocatedExternalCandidateProblem (E := Eout) A
  (polynomialShearNilmanifold patch.weight degree patch.weight_le)
  (RationalTorus.trivialFiltration degree) 0 1
  (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
  chartCost ((A.law.mass productive /
    ((min rankBound ⌊childCost⌋₊ + 1) * (degree + 1) ^ min rankBound ⌊childCost⌋₊ : ℕ)) *
    Real.exp (-normBudget)) (Real.exp (-normBudget)))
variable {gainLog gain pGlobal : ℝ} {netExponent : ℕ}
variable (hchild : 0 ≤ childCost) (hd : d ≤ min rankBound ⌊childCost⌋₊)
  (hchildBudget : childCost ≤ normBudget)
  (hcenters : ∀ i, realPolynomialMass (patch.form.center i) ≤ normBudget)
  (hLip : (patch.kernel.lip : ℝ) ≤ Real.exp normBudget)
  (hgain : Real.exp (-gainLog) ≤ gain)
  (hReady : gain / 16 < A.law.mass productive)
  (hregularityBudget : (normBudget + 2) ^
    allocatedNormalizedShearObservableExponent degree ≤ pGlobal)
  (hpGlobal : 0 ≤ pGlobal) (hchartGlobal : chartCost ≤ pGlobal)
  (hscoreGlobal : normBudget ≤ pGlobal)
  (hmassGlobal : gainLog + 16 + ((degree : ℝ) + 1) * childCost + normBudget ≤ pGlobal)
  (hfGlobal : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
  (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
  (rule : A.DegreeGlobalizationAt (E := Eout) (fun x => ((f x - lam : ℝ) : ℂ))
    degree netExponent pGlobal cost)
variable {δbase PpresBase : ℝ}
variable (path : ∀ _z : P.productive, ActualFixedSpatialForecastPath (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S hR hσ Dmod spatial kernel block spatialEquiv
  (allocatedPhysicalRootBudget B (fun j : Fin m => (prep j).space) b S (fun _ => 0)) (S.value : ℝ) N τ δbase s.P s.Pbad PpresBase)
variable (hkeep : ∀ z : P.productive, ∀ k,
  (P.chart z).keep k ↔ qnum.Hchild ≤ A.sides k)
variable (hkernel : Nonempty G) (hcutoff : qnum.Hchild ≤ S.value)
variable (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
variable (hdensity : qnum.δ ≤ Real.exp (-cost)) (hlog : cost + 1 ≤ qnum.v)
variable (hprescribed : cost + 1 ≤ s.Ppres) (hstride : 2 * Real.exp cost ≤ qnum.Ptail)

include ν hpPrep hRprep hchild hd hchildBudget hcenters hLip hgain hReady
  hregularityBudget hpGlobal hchartGlobal hscoreGlobal hmassGlobal hfGlobal hlam rule
  hkeep hkernel hcutoff hlate hdensity hlog hprescribed hstride in

theorem relativePatchSliceConclusion_of_normalized_prepared_degreeRule
    (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
    (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget precision C Ecompare Ptest Rrank Crecovered : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : qnum.capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ qnum.E)
    (hPrecision : actualForecastDataModelRequired localBudget qnum.Pnative qnum.massLog u p ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp qnum.capLog)))
    (hexcess : letI : Nonempty A.Site := A.site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcostSlice : cost ≤ pSlice) (hchartCost : chartCost ≤ pSlice)
    (htest : 2 ≤ pTest)
    (hσ1 : ∀ j, σ j ≤ 1)
    {tagCount : ℕ} (e : Fin tagCount ≃ prep.PreparedCoordinate)
    (hU : cost + cost + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * qnum.Pnative + 3))
        (2 * u + 4 * p + max 0 qnum.massLog + 20) + 2 +
      cost + cost + 8 ≤ Ecompare)
    (hcommonTest : max localBudget (3 * qnum.Pnative + 3) ≤ Ptest)
    (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      s.D (s.D + s.slicedComparisonSourceLog Ptest + 4) (cost + 1)
      (2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14) m))
    (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) (fun j : Fin m => (prep j).space) b R S.value
      (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).1)
        ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).2 : ℝ)) τ)
    (hEprec : 0 ≤ qLate.massLog + Ecompare + 8)
    (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (N i : ℝ))
    (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank ((fun j : Fin m => (prep j).space) j) ((fun j : Fin m => (prep j).poly) j))
    (sampleFn : P.productive → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : P.productive → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hglobal : ∀ z : P.productive, AllocatedCenteredRecoveredSampleReadAt B (fun j : Fin m => (prep j).space) bW b hb o S hR hσ
      (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1) (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) spatial kernel block Crecovered
      center (path z).center (path z).base (sampleFn z) (readFn z))
    (hcost : 0 ≤ cost) (hE : 0 ≤ Ecompare) (hτ1 : τ ≤ 1)
    (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) Ecompare ≤ S.value)
    (hξsmall : ξ ≤ Real.exp (-(2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14)))
    (hEdata : Ecompare + 8 ≤ qLate.E)
    (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
      (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ))
    (hprimes : ∀ z, (path z).primes = boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊)
    (hexponent : ∀ z, (path z).exponent = fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
    (hbase : ∀ z, (path z).base = z.val.1.val)
    (hnoise : ∀ z, (path z).noise = z.val.2.val)
    (hsample : ∀ z, (path z).sample = sampleFn z z.val.2.val)
    (hread : ∀ z, (path z).read = allocatedReplaceReadNoise B z.val.2.val
      (allocatedJointFrameRead z.val.1.val (readFn z z.val.2.val)))
    (hcenter : ∀ z : P.productive, (path z).center = P.centerLift)
    (hcoord : ∀ j, (Fintype.card (prep j).Coord : ℝ) ≤ preparationP)
    (hbW : ∀ j a, ‖(bW j a).val‖ ≤
      Real.exp ((preparationP + 2) ^ preparedIntegralBasisExponent m))
    {ε crtBudget : ℝ} (hεpos : 0 < ε) (hεone : ε ≤ 1)
    (hCRTbudget : 1 ≤ crtBudget) (hCRTinv : ε⁻¹ ≤ crtBudget)
    (hCRTtest : Ptest ∈ Set.Icc 0 crtBudget)
    (hCRTbad : s.Pbad ∈ Set.Icc 0 crtBudget)
    (hCRTpres : s.Ppres ∈ Set.Icc 0 crtBudget)
    {d₀ old removed : ℕ}
    (hm : m ≤ degree) (hprepared : (∑ j, (prep j).rank) ≤ m * removed)
    (hremoved : removed ≤ old) (hreturned : d ≤ d₀ + degree * (old - removed))
    {budget : ℝ}
    (hFinalBudget : 1 ≤ budget)
    (hRankBudget : ((d₀ + degree * old : ℕ) : ℝ) ≤ budget)
    (hDmodBudget : (Dmod : ℝ) ≤ budget)
    (hMatrixBudget : 2048 * crtBudget ^ 3 + (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget)
    (hPatchCostBudget : 2 * normBudget + 1 ≤ budget)
    (hcapLog : qnum.capLog ≤ budget) (hPnative : qnum.Pnative ≤ budget)
    (hScoreBudget : cost ≤ budget)
    (hFinalLarge : ∀ i, Real.exp (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) ≤
      (N i : ℝ)) :
    RelativePatchSliceConclusion degree N f ((1 - ε) * lam) (d₀ + degree * old)
      (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) := by
  classical
  let out := P.normalizedShearDegreeConclusion patch
    hchild hd hchildBudget hcenters hLip hgain hReady hregularityBudget
    hpGlobal hchartGlobal hscoreGlobal hmassGlobal hfGlobal hlam rule
  let pathOut := fun z : out.retained => path ⟨z.val, out.subset z.property⟩
  have hkeepOut (z : out.retained) (k) :
      (P.chart ⟨z.val, out.subset z.property⟩).keep k ↔ qnum.Hchild ≤ A.sides k :=
    hkeep ⟨z.val, out.subset z.property⟩ k
  have hNorm : 0 ≤ normBudget := hchild.trans hchildBudget
  have hRank : (d : ℝ) ≤ normBudget :=
    (Nat.cast_le.mpr (hd.trans (min_le_right _ _))).trans
      ((Nat.floor_le hchild).trans hchildBudget)
  have hPatchCost : relativePatchComplexity patch ≤ 2 * normBudget + 1 :=
    relativePatchComplexity_le_of_rank_lip patch hNorm hRank hLip
  obtain ⟨hδ, hcutoffPos, hsmall, haccuracy, hdiscount, _, _⟩ :=
    retainedPatchCutoffChoice_bounds hεpos hεone
  have hqLog := out.returned_modulus_le_exp_discount
    (prep := prep) (hprep := hprep) (s := s) (qnum := qnum)
    (patch := patch) (f := f) (lam := lam)
    (path := pathOut) (hkeep := hkeepOut) (hkernel := hkernel)
    (hcutoff := hcutoff) (hlate := hlate) (hdensity := hdensity)
    (hlog := hlog) (hprescribed := hprescribed) (hstride := hstride)
    hεpos hεone hCRTbudget hCRTinv hCRTtest hCRTbad hCRTpres
    (fun z => hexponent ⟨z.val, out.subset z.property⟩)
  exact out.relativePatchSliceConclusion_of_actual_prepared_candidate
    (prep := prep) (hprep := hprep) (hpPrep := hpPrep) (hRprep := hRprep)
    (s := s) (qnum := qnum) (qLate := qLate) (bW := bW) (ν := ν)
    (patch := patch) (f := f) (lam := lam) (path := pathOut)
    (hkeep := hkeepOut) (hkernel := hkernel) (hcutoff := hcutoff) (hlate := hlate)
    (hdensity := hdensity) (hlog := hlog) (hprescribed := hprescribed) (hstride := hstride)
    (scoreLog := cost) (massLogTransfer := cost)
    hδlate hHlate hvlate hTaillate hξone hmargin hu hp hbudget hSliceLog hC hCp hCap
    hAccuracy hPrecision hdirect hexcess hSlice hcostSlice hchartCost htest
    (fun x _ => hfGlobal x) hlam hσ1 e hcost le_rfl le_rfl hU hEcompare
    hcommonTest hσbound hκ hEprec hlarge hRrank hrank
    (fun z => sampleFn ⟨z.val, out.subset z.property⟩)
    (fun z => readFn ⟨z.val, out.subset z.property⟩)
    (fun z => hglobal ⟨z.val, out.subset z.property⟩)
    hcost hE hτ1 hfloor hξsmall hEdata hNgrid
    (fun z => hprimes ⟨z.val, out.subset z.property⟩)
    (fun z => hexponent ⟨z.val, out.subset z.property⟩)
    (fun z => hbase ⟨z.val, out.subset z.property⟩)
    (fun z => hnoise ⟨z.val, out.subset z.property⟩)
    (fun z => hsample ⟨z.val, out.subset z.property⟩)
    (fun z => hread ⟨z.val, out.subset z.property⟩)
    (fun z => hcenter ⟨z.val, out.subset z.property⟩)
    hcoord hbW (retainedPatchCutoff ε) hcutoffPos hsmall hqLog
    hm hprepared hremoved hreturned hPatchCost hδ haccuracy ⟨hεpos.le, hεone⟩ hdiscount
    hFinalBudget hRankBudget hDmodBudget hMatrixBudget hPatchCostBudget hcapLog hPnative
    hScoreBudget hFinalLarge

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m : ℕ} {G X J₀ : Type} [Fintype G] [Fintype X]
variable (prep : RankPreparationFamily X J₀ m)
variable {preparationP : ℝ} {Rprep : ℕ}
variable (hprep : prep.PreparedHeights preparationP Rprep)
variable (hpPrep : 0 ≤ preparationP) (hRprep : 1 ≤ Rprep)
variable {I Eout : Fin m → Type} [∀ j, Fintype (I j)]
  [∀ j, Fintype (Eout j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B (fun j : Fin m => (prep j).space) b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Dmod Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable (eSpatial : Fin 2 × X ↪ G)
variable {N : X → ℕ} {τ ξ cost : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B (fun j : Fin m => (prep j).space) b S Dmod (allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) τ (Real.exp (-cost) / 2))
variable (qnum qLate : ActualFixedSpatialSlicedForecastNumerics s)
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j))
  (euclideanSubspace ((fun j : Fin m => (prep j).space) j)))]
variable (ν : ∀ j, Measure (euclideanSubspace ((fun j : Fin m => (prep j).space) j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (EuclideanJetLayers (fun j : Fin m => (prep j).space) (fun _ : Fin m => Unit))]
variable {stride : X → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables G I n B) (fun j : Fin m => (prep j).space)}
variable {A : AllocatedExternalCandidateSampler B (fun j : Fin m => (prep j).space) b S hb o hR hσ N (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
  τ ξ stride cells center}

local instance : Nonempty A.Site := A.site_nonempty
variable {degree originalRank D E : ℕ}
variable (f : (X → ℤ) → ℝ) (lam : ℝ)
variable {chartCost childCost : ℝ} {productive : Finset A.Path}
variable {gainLog gain pGlobal : ℝ} {netExponent : ℕ}
variable (hchild : 0 ≤ childCost)
  (hgain : Real.exp (-gainLog) ≤ gain)
  (hReady : gain / 16 < A.law.mass productive)
  (hregularityBudget : ((((childCost + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 2) ^
    allocatedNormalizedShearObservableExponent degree ≤ pGlobal)
  (hpGlobal : 0 ≤ pGlobal) (hchartGlobal : chartCost ≤ pGlobal)
  (hscoreGlobal : (((childCost + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤ pGlobal)
  (hmassGlobal : gainLog + 16 + ((degree : ℝ) + 1) * childCost + (((childCost + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤ pGlobal)
  (hfGlobal : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
  (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
  (rule : A.DegreeGlobalizationAt (E := Eout) (fun x => ((f x - lam : ℝ) : ℂ))
    degree netExponent pGlobal cost)
variable (hkernel : Nonempty G) (hcutoff : qnum.Hchild ≤ S.value)
variable (hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ))
variable (hdensity : qnum.δ ≤ Real.exp (-cost)) (hlog : cost + 1 ≤ qnum.v)
variable (hprescribed : cost + 1 ≤ s.Ppres) (hstride : 2 * Real.exp cost ≤ qnum.Ptail)

include ν hpPrep hRprep hchild hgain hReady
  hregularityBudget hpGlobal hchartGlobal hscoreGlobal hmassGlobal hfGlobal hlam rule
  hkernel hcutoff hlate hdensity hlog hprescribed hstride in

theorem relativePatchSliceConclusion_of_normalized_ready

    (centerLift : ∀ j, (prep j).space) (Hinitial : ℕ)
    (hInitialCutoff : Hinitial = qnum.Hchild)
    (hinit : AllocatedNormalizedCandidateConclusion (E := Eout) (A := A)
      degree (fun k => Hinitial ≤ A.sides k) centerLift productive childCost chartCost
      (originalRank + degree * E) f lam)
    (hδlate : qnum.δ = qLate.δ) (hHlate : qnum.Hchild = qLate.Hchild)
    (hvlate : qnum.v = qLate.v) (hTaillate : qnum.Ptail = qLate.Ptail)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget precision C Ecompare Ptest Rrank Crecovered : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : qnum.capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ qnum.E)
    (hPrecision : actualForecastDataModelRequired localBudget qnum.Pnative qnum.massLog u p ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp qnum.capLog)))
    (hexcess : letI : Nonempty A.Site := A.site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcostSlice : cost ≤ pSlice) (hchartCost : chartCost ≤ pSlice)
    (htest : 2 ≤ pTest)
    (hσ1 : ∀ j, σ j ≤ 1)
    {tagCount : ℕ} (e : Fin tagCount ≃ prep.PreparedCoordinate)
    (hU : cost + cost + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * qnum.Pnative + 3))
        (2 * u + 4 * p + max 0 qnum.massLog + 20) + 2 +
      cost + cost + 8 ≤ Ecompare)
    (hcommonTest : max localBudget (3 * qnum.Pnative + 3) ≤ Ptest)
    (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      s.D (s.D + s.slicedComparisonSourceLog Ptest + 4) (cost + 1)
      (2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14) m))
    (hκ : s.κ = forecastGeometricJacobian (X := X) (I := I) (fun j : Fin m => (prep j).space) b R S.value
      (∏ a, (basisAxisScale (b ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).1)
        ((allocatedShortIntegerSelection (fun j : Fin m => (prep j).space) b S.value) a).2 : ℝ)) τ)
    (hEprec : 0 ≤ qLate.massLog + Ecompare + 8)
    (hlarge : ∀ i, Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (N i : ℝ))
    (hRrank : Real.exp ((max (max s.P (2 * max Ptest (3 * qLate.Pnative + 3) + 1))
      (qLate.massLog + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank ((fun j : Fin m => (prep j).space) j) ((fun j : Fin m => (prep j).poly) j))
    (sampleFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (readFn : (X → ℤ) → (Option (LayerSamplerVariables G I n B) × X → ℤ) →
      AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hglobal : ∀ base, AllocatedCenteredRecoveredSampleReadAt B (fun j : Fin m => (prep j).space)
      bW b hb o S hR hσ (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
      (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value)
      spatial kernel block Crecovered center centerLift base (sampleFn base) (readFn base))
    (hrecovered : ∀ z ∈ productive, AllocatedCenteredFramedRecoveredSampleAt
      B (fun j : Fin m => (prep j).space) b hb o S hR hσ
      (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
      centerLift z.1.val z.2.val (sampleFn z.1.val z.2.val)
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val)))
    (hgood : let primes := boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊
      letI := actualForecastPrimeNeZero primes (boundedPrimes_prime _)
      ∀ z ∈ productive,
      (∏ p ∈ primes, p ^ largestTestedBadDepth (fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
        (allocatedActualPrimeBad (allocatedShortAxis (I := I) (fun j : Fin m => (prep j).space) b S.value)
          spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val))) ≤
      (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
        quantitativeBadPrimeRadius (gainLog + 8)))
    (hdet : ∀ z ∈ productive, ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2 <
        |Matrix.det (fun i j : X => spatialMatrixNormalizedEntries eSpatial A.widths z.2.val (t,j,i))|)
    {Pdim Qstride : ℝ}
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hnX : 0 < Fintype.card X) (hgainLog : 0 ≤ gainLog) (hgainDim : gainLog ≤ Pdim)
    (hstrideSource : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hPmodel : preparedCenteredForecastSpatialLog Pdim ≤ s.P)
    (hPbad : 2 * Fintype.card X * Qstride +
      (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11 ≤ s.Pbad)
    (hcost : 0 ≤ cost) (hE : 0 ≤ Ecompare) (hτ1 : τ ≤ 1)
    (hfloor : ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s
      (Dmod + Fintype.card (Σ j, I j)) (s.slicedComparisonSourceLog Ptest) (2 * Ptest) Ecompare ≤ S.value)
    (hξsmall : ξ ≤ Real.exp (-(2 * s.slicedComparisonSourceLog Ptest + (Ecompare + 4) + 14)))
    (hEdata : Ecompare + 8 ≤ qLate.E)
    (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
      (Dmod + Fintype.card (Σ j, I j))
      (ActualFixedSpatialSlicedForecastPath.comparisonGridLog s (s.slicedComparisonSourceLog Ptest))
      (Ecompare + 4) (2 * Ptest) s.Pτ) ≤ (N i : ℝ))
    (hcoord : ∀ j, (Fintype.card (prep j).Coord : ℝ) ≤ preparationP)
    (hbW : ∀ j a, ‖(bW j a).val‖ ≤
      Real.exp ((preparationP + 2) ^ preparedIntegralBasisExponent m))
    {ε crtBudget : ℝ} (hεpos : 0 < ε) (hεone : ε ≤ 1)
    (hCRTbudget : 1 ≤ crtBudget) (hCRTinv : ε⁻¹ ≤ crtBudget)
    (hCRTtest : Ptest ∈ Set.Icc 0 crtBudget)
    (hCRTbad : s.Pbad ∈ Set.Icc 0 crtBudget)
    (hCRTpres : s.Ppres ∈ Set.Icc 0 crtBudget)
    (hm : m ≤ degree) (hprepared : (∑ j, (prep j).rank) ≤ m * D)
    {budget : ℝ}
    (hFinalBudget : 1 ≤ budget)
    (hRankBudget : childCost + (degree : ℝ) * D ≤ budget)
    (hDmodBudget : (Dmod : ℝ) ≤ budget)
    (hMatrixBudget : 2048 * crtBudget ^ 3 + (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget)
    (hPatchCostBudget : 2 * (((childCost + (Fintype.card (LayerSamplerVariables G I n B) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 1 ≤ budget)
    (hcapLog : qnum.capLog ≤ budget) (hPnative : qnum.Pnative ≤ budget)
    (hScoreBudget : cost ≤ budget)
    (hFinalLarge : ∀ i, Real.exp (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) ≤
      (N i : ℝ)) :
    RelativePatchSliceConclusion degree N f ((1 - ε) * lam) (originalRank + degree * (D + E))
      (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) := by
  classical
  obtain ⟨d, patch, hd, hreturned, hLip, hcenters, hP⟩ := hinit
  let := polynomialShearIndexFintype patch.weight (fun i => patch.weight_pos i)
  obtain ⟨P, hsub, hcenterP, hkeepP⟩ := hP
  obtain ⟨hchildBudget, _, _⟩ := allocatedNormalizedBudget_bounds degree
    (Fintype.card (LayerSamplerVariables G I n B)) hchild
  obtain ⟨path, hglobalPath, hprimes, hexponent, hbase, hnoise, hsample, hread, hcenterPath⟩ :=
    exists_allocatedRetainedActualForecastFactory (A := A) bW centerLift sampleFn readFn
      productive P.productive hsub Dmod spatial kernel block eSpatial Pdim gainLog Qstride
      Ptest Crecovered hglobal hrecovered hgood hdet hPdim hX hvars hnX hgainLog hgainDim
      hstrideSource s hPmodel hPbad
  have hkeep (z : P.productive) (k) :
      (P.chart z).keep k ↔ qnum.Hchild ≤ A.sides k := by
    rw [hkeepP z, hInitialCutoff]
  have hRank : ((d + degree * D : ℕ) : ℝ) ≤ budget :=
    (relative_actual_rank_reconstruction_budget hchild hd (le_refl (D : ℝ))).trans hRankBudget
  have hconclusion := P.relativePatchSliceConclusion_of_normalized_prepared_degreeRule
    (prep := prep) (hprep := hprep) (hpPrep := hpPrep) (hRprep := hRprep)
    (s := s) (qnum := qnum) (qLate := qLate) (bW := bW) (ν := ν)
    (patch := patch) (f := f) (lam := lam) (hchild := hchild) (hd := hd)
    (hchildBudget := hchildBudget) (hcenters := hcenters) (hLip := hLip)
    (hgain := hgain) (hReady := hReady) (hregularityBudget := hregularityBudget)
    (hpGlobal := hpGlobal) (hchartGlobal := hchartGlobal) (hscoreGlobal := hscoreGlobal)
    (hmassGlobal := hmassGlobal) (hfGlobal := hfGlobal) (hlam := hlam) (rule := rule)
    (path := path) (hkeep := hkeep) (hkernel := hkernel) (hcutoff := hcutoff)
    (hlate := hlate) (hdensity := hdensity) (hlog := hlog)
    (hprescribed := hprescribed) (hstride := hstride)
    hδlate hHlate hvlate hTaillate hξone hmargin hu hp hbudget hSliceLog hC hCp hCap
    hAccuracy hPrecision hdirect hexcess hSlice hcostSlice hchartCost htest hσ1 e
    hU hEcompare hcommonTest hσbound hκ hEprec hlarge hRrank hrank
    (fun z => sampleFn z.val.1.val) (fun z => readFn z.val.1.val) hglobalPath
    hcost hE hτ1 hfloor hξsmall hEdata hNgrid hprimes hexponent hbase hnoise hsample hread
    (fun z => (hcenterPath z).trans hcenterP.symm) hcoord hbW
    hεpos hεone hCRTbudget hCRTinv hCRTtest hCRTbad hCRTpres
    (d₀ := d) (old := D) (removed := D) hm hprepared le_rfl (by simp)
    hFinalBudget hRank hDmodBudget hMatrixBudget hPatchCostBudget hcapLog hPnative
    hScoreBudget hFinalLarge
  apply hconclusion.mono _ le_rfl
  apply relative_actual_rank_reconstruction_le (removed := D) (by omega)
  simpa using hreturned

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical NNReal Matrix TensorProduct

variable {m M nX Jalloc : ℕ} {J₀ : Type}
variable (prep : RankPreparationFamily (Fin nX) J₀ m)
variable {preparationP : ℝ} {Rprep : ℕ}
variable (hprep : prep.PreparedHeights preparationP Rprep)
variable (hpPrep : 0 ≤ preparationP) (hRprep : 1 ≤ Rprep)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {b : ∀ j, Basis (Fin ((preparedSamplerTransverse prep) j)) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := (EnlargedPreparedCommonKernel m Jalloc)) (EnlargedPreparedCommonSamplerBlock prep Jalloc) (fun j : Fin m => (prep j).space) b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Lrank : ℕ} {spatial : Fin Lrank ↪ (EnlargedPreparedCommonKernel m Jalloc)}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ (EnlargedPreparedCommonKernel m Jalloc)}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := (PreparedSamplerContinuous prep)) (fun j : Fin m => (prep j).space) b S.value) j, Fin Lrank ↪ (EnlargedPreparedCommonSamplerBlock prep Jalloc) ⟨j,a.val⟩}
variable (eSpatial : Fin 2 × (Fin nX) ↪ (EnlargedPreparedCommonKernel m Jalloc))
variable {gainLog : ℝ}
variable {N : (Fin nX) → ℕ} {ξ cost : ℝ}
variable {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable {o : ∀ j, OrthonormalBasis ((PreparedSamplerContinuous prep) j) ℝ (euclideanSubspace ((fun j : Fin m => (prep j).space) j))}
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j))
  (euclideanSubspace ((fun j : Fin m => (prep j).space) j)))]
variable (ν : ∀ j, Measure (euclideanSubspace ((fun j : Fin m => (prep j).space) j) ⧸
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => (prep j).Coord) j)) (euclideanSubspace ((fun j : Fin m => (prep j).space) j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [CompactSpace (EuclideanJetLayers (fun j : Fin m => (prep j).space) (fun _ : Fin m => Unit))]
variable {stride : (Fin nX) → ℕ}
variable {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc))) (Fin nX) stride)}
variable {center : CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) (fun j : Fin m => (prep j).space)}
variable {A : AllocatedExternalCandidateSampler (EnlargedPreparedCommonSamplerBlock prep Jalloc) (fun j : Fin m => (prep j).space) b S hb o hR hσ N (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
  (Real.exp (-(gainLog + (nX : ℝ) + 8))) ξ stride cells center}

local instance : Nonempty A.Site := A.site_nonempty
variable {degree originalRank D E : ℕ}
variable (f : ((Fin nX) → ℤ) → ℝ) (lam : ℝ)
variable {chartCost childCost : ℝ} {productive : Finset A.Path}
variable {gain pGlobal : ℝ} {netExponent : ℕ}
variable (hchild : 0 ≤ childCost)
  (hgain : Real.exp (-gainLog) ≤ gain)
  (hReady : gain / 16 < A.law.mass productive)
  (hregularityBudget : ((((childCost + (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 2) ^
    allocatedNormalizedShearObservableExponent degree ≤ pGlobal)
  (hpGlobal : 0 ≤ pGlobal) (hchartGlobal : chartCost ≤ pGlobal)
  (hscoreGlobal : (((childCost + (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤ pGlobal)
  (hmassGlobal : gainLog + 16 + ((degree : ℝ) + 1) * childCost + (((childCost + (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) ≤ pGlobal)
  (hfGlobal : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
  (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
  (rule : A.DegreeGlobalizationAt (E := Eout) (fun x => ((f x - lam : ℝ) : ℂ))
    degree netExponent pGlobal cost)
variable {pRadius Qstride PF Pchart childLog Pdim : ℝ}

include ν hpPrep hRprep hchild hgain hReady hregularityBudget
  hpGlobal hchartGlobal hscoreGlobal hmassGlobal hfGlobal hlam rule in

theorem relativePatchSliceConclusion_of_prepared_source_geometry

    (hmPositive : 0 < m) (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace ((prep j).space)) (b j) ≤ Real.exp Pchart)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (prep j)), ‖normalizedOrthogonalChart (euclideanSubspace ((prep j).space)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace ((prep j).space) × (Fin (preparedSamplerTransverse prep j) → ℝ)),
      ‖(normalizedOrthogonalChart (euclideanSubspace ((prep j).space)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    {Cdetect : ℕ} {Bstruct Pscale Dgeometry target Pk Prho pDetect aDetect detectionGain : ℝ}
    (hInverseBound : ∀ j, inverse j ≤ Real.exp Bstruct)
    (hgeometry : PreparedUniformDegreeGeometryAt
      (EnlargedPreparedCommonSamplerBlock prep Jalloc) (fun j : Fin m => (prep j).space) b S 0 Cdetect nX
      Bstruct Pscale Dgeometry target Pk Prho Qstride pDetect pRadius aDetect detectionGain)
    (hchildLog : 0 ≤ childLog)

    (centerLift : ∀ j, (prep j).space)
    (hinit : AllocatedNormalizedCandidateConclusion (E := Eout) (A := A)
      degree (fun k => (preparedSlicedForecastChildSize childLog) ≤ A.sides k) centerLift productive childCost chartCost
      (originalRank + degree * E) f lam)
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin (Real.exp (-(gainLog + (nX : ℝ) + 8))) N x ≤ N x)
    {u p pSlice pTest localBudget precision C Ecompare Ptest Rrank Crecovered : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : (preparedConcreteSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog) ≤ p)
    (hPrecision : actualForecastDataModelRequired localBudget (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (2 * u + 4 * p + 12)) (preparedConcreteSlicedForecastMassLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog (2 * u + 4 * p + 12)) u p ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)))) C (Real.exp (preparedConcreteSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog))))
    (hexcess : letI : DecidableEq (Fin nX) := Classical.decEq _
      letI : Nonempty A.Site := A.site_nonempty
      (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcostSlice : cost ≤ pSlice) (hchartCost : chartCost ≤ pSlice)
    (htest : 2 ≤ pTest)
    {tagCount : ℕ} (e : Fin tagCount ≃ prep.PreparedCoordinate)
    (hU : cost + cost + 6 ≤ u)
    (hEcompare : max (max localBudget (3 * (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (2 * u + 4 * p + 12)) + 3))
        (2 * u + 4 * p + max 0 (preparedConcreteSlicedForecastMassLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog (2 * u + 4 * p + 12)) + 20) + 2 +
      cost + cost + 8 ≤ Ecompare)
    (hcommonTest : max localBudget (3 * (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (2 * u + 4 * p + 12)) + 3) ≤ Ptest)
    (hσbound : ∀ j, |σ j| ≤ Real.exp (-fixedPathSlicedPerturbationLog
      (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)) ((allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)) + (preparedSlicedForecastSourceLog m M Jalloc Ptest) + 4) (cost + 1)
      (2 * (preparedSlicedForecastSourceLog m M Jalloc Ptest) + (Ecompare + 4) + 14) m))
    (hlarge : ∀ i, Real.exp ((max (max (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost) (2 * max Ptest (3 * (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (Ecompare + 8)) + 3) + 1))
      ((preparedConcreteSlicedForecastMassLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog (Ecompare + 8)) + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (N i : ℝ))
    (hRrank : Real.exp ((max (max (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost) (2 * max Ptest (3 * (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (Ecompare + 8)) + 3) + 1))
      ((preparedConcreteSlicedForecastMassLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog (Ecompare + 8)) + Ecompare + 8) + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank ((fun j : Fin m => (prep j).space) j) ((fun j : Fin m => (prep j).poly) j))
    (sampleFn : ((Fin nX) → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) × (Fin nX) → ℤ) →
      CoefficientSamplerArrays (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep))
    (readFn : ((Fin nX) → ℤ) → (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) × (Fin nX) → ℤ) →
      AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m Jalloc) (Fin nX) (PreparedSamplerContinuous prep) Eout (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc) → ℤ)
    (hglobal : ∀ base, AllocatedCenteredRecoveredSampleReadAt (EnlargedPreparedCommonSamplerBlock prep Jalloc) (fun j : Fin m => (prep j).space)
      bW b hb o S hR hσ (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
      (allocatedShortAxis (I := (PreparedSamplerContinuous prep)) (fun j : Fin m => (prep j).space) b S.value)
      spatial kernel block Crecovered center centerLift base (sampleFn base) (readFn base))
    (hrecovered : ∀ z ∈ productive, AllocatedCenteredFramedRecoveredSampleAt
      (EnlargedPreparedCommonSamplerBlock prep Jalloc) (fun j : Fin m => (prep j).space) b hb o S hR hσ
      (fun j : Fin m => (prep j).poly) (fun j => (hprep j).2.1)
      centerLift z.1.val z.2.val (sampleFn z.1.val z.2.val)
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val)))
    (hgood : let primes := boundedPrimes ⌈Real.exp (2 * Ptest)⌉₊
      letI := actualForecastPrimeNeZero primes (boundedPrimes_prime _)
      ∀ z ∈ productive,
      (∏ p ∈ primes, p ^ largestTestedBadDepth (fun p => Nat.log p ⌈Real.exp (2 * Ptest)⌉₊)
        (allocatedActualPrimeBad (allocatedShortAxis (I := (PreparedSamplerContinuous prep)) (fun j : Fin m => (prep j).space) b S.value)
          spatial kernel block primes (modularForecastRankConstant m (nX + m * M) : ℝ)) p
        (allocatedJointFrameRead z.1.val (readFn z.1.val z.2.val))) ≤
      (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
        quantitativeBadPrimeRadius (gainLog + 8)))
    (hdet : ∀ z ∈ productive, ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card (Fin nX)) (jointSpatialError gainLog) / 2 <
        |Matrix.det (fun i j : (Fin nX) => spatialMatrixNormalizedEntries eSpatial A.widths z.2.val (t,j,i))|)
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card (Fin nX) : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) : ℝ) ≤ Pdim)
    (hnX : 0 < Fintype.card (Fin nX)) (hgainDim : gainLog ≤ Pdim)
    (hstrideSource : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hE : 0 ≤ Ecompare)
    (hSourceFloor : preparedSlicedForecastCommonFloor 0
      childLog cost (preparedSlicedForecastComparisonFloorLog m M nX Jalloc
        ((nX + m * M) + Fintype.card (Σ j, (PreparedSamplerContinuous prep) j)) Pdim cost pRadius gainLog Qstride Ptest (2 * Ptest) Ecompare) ≤ S.value)
    (hξsmall : ξ ≤ Real.exp (-(2 * (preparedSlicedForecastSourceLog m M Jalloc Ptest) + (Ecompare + 4) + 14)))
    (hNgrid : ∀ i, Real.exp (forecastJointGridAmbientLog
      ((nX + m * M) + Fintype.card (Σ j, (PreparedSamplerContinuous prep) j))
      (preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest)
      (Ecompare + 4) (2 * Ptest) (gainLog + nX + 8)) ≤ (N i : ℝ))
    (hcoord : ∀ j, (Fintype.card (prep j).Coord : ℝ) ≤ preparationP)
    (hbW : ∀ j a, ‖(bW j a).val‖ ≤
      Real.exp ((preparationP + 2) ^ preparedIntegralBasisExponent m))
    {ε crtBudget : ℝ} (hεpos : 0 < ε) (hεone : ε ≤ 1)
    (hCRTbudget : 1 ≤ crtBudget) (hCRTinv : ε⁻¹ ≤ crtBudget)
    (hCRTtest : Ptest ∈ Set.Icc 0 crtBudget)
    (hCRTbad : (preparedSlicedForecastBadLog m nX Qstride gainLog) ∈ Set.Icc 0 crtBudget)
    (hCRTpres : (cost + 1) ∈ Set.Icc 0 crtBudget)
    (hm : m ≤ degree) (hprepared : (∑ j, (prep j).rank) ≤ m * D)
    {budget : ℝ}
    (hFinalBudget : 1 ≤ budget)
    (hRankBudget : childCost + (degree : ℝ) * D ≤ budget)
    (hDmodBudget : ((nX + m * M) : ℝ) ≤ budget)
    (hMatrixBudget : 2048 * crtBudget ^ 3 + (preparationP + 2) ^ (preparedIntegralBasisExponent m + 1) ≤ budget)
    (hPatchCostBudget : 2 * (((childCost + (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep Jalloc)) : ℝ) + 2) + 2) ^ (exists_relative_finite_returned_fiber_normalization.{0,0} degree).choose) + 1 ≤ budget)
    (hcapLog : (preparedConcreteSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart childLog) ≤ budget) (hPnative : (preparedConcreteSlicedForecastNativeLog m M nX Jalloc Pdim cost pRadius gainLog Qstride PF Pchart childLog (2 * u + 4 * p + 12)) ≤ budget)
    (hScoreBudget : cost ≤ budget)
    (hFinalLarge : ∀ i, Real.exp (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) ≤
      (N i : ℝ)) :
    RelativePatchSliceConclusion degree N f ((1 - ε) * lam) (originalRank + degree * (D + E))
      (spatialPatchExtractionCost (recoveredKernelScalarBudget budget)) := by
  classical
  let s := preparedActualSlicedForecastSetupOfSourceGeometry (nX := nX) prep Jalloc (fun j : Fin m => (prep j).space) b o S bW hb
    hmPositive hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound inverse hinverse hchart hInverseBound hgeometry
  obtain ⟨qnum, hqδ, hqH, hqv, hqTail, hqE, hqPN, hqMass, hqCap, hqCtail,
      hqT, hqMass0, hqCap0, hqPN0⟩ :=
    exists_preparedSourceSlicedForecastNumerics (nX := nX) prep Jalloc (fun j : Fin m => (prep j).space) b o S bW hb
    hmPositive hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound inverse hinverse hchart hInverseBound hgeometry
      childLog (2 * u + 4 * p + 12) hchildLog (by linarith)
  obtain ⟨qLate, hlδ, hlH, hlv, hlTail, hlE, hlPN, hlMass, hlCap, hlCtail,
      hlT, hlMass0, hlCap0, hlPN0⟩ :=
    exists_preparedSourceSlicedForecastNumerics (nX := nX) prep Jalloc (fun j : Fin m => (prep j).space) b o S bW hb
    hmPositive hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound inverse hinverse hchart hInverseBound hgeometry
      childLog (Ecompare + 8) hchildLog (by linarith)
  obtain ⟨hsP, hsScale, hsBad, hsPres, hsPκ, hsκ, hsCap, hsPτ, hsPK, hsPF, hsD⟩ :=
    preparedActualSlicedForecastSetupOfSourceGeometry_scalar_values (nX := nX) prep Jalloc (fun j : Fin m => (prep j).space) b o S bW hb
    hmPositive hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound inverse hinverse hchart hInverseBound hgeometry
  obtain ⟨hsPcap, hsPu, hsGrid, hsFloor, hsPerturb, hsCommon⟩ :=
    preparedActualSlicedForecastSetupOfSourceGeometry_comparison_data (nX := nX) prep Jalloc (fun j : Fin m => (prep j).space) b o S bW hb
    hmPositive hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound inverse hinverse hchart hInverseBound hgeometry
      ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
      Ptest (2 * Ptest) Ecompare (mul_nonneg (by norm_num) hCRTtest.1) hE
  change s.pcap = preparedSlicedForecastPrimitiveCap at hsPcap
  change s.P = preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost at hsP
  change s.Pbad = preparedSlicedForecastBadLog m nX Qstride gainLog at hsBad
  change s.Ppres = cost + 1 at hsPres
  change s.Pτ = gainLog + nX + 8 at hsPτ
  change s.D = allocatedComparisonDimension m
    (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) at hsD
  change s.κ = forecastGeometricJacobian (X := Fin nX)
    (I := PreparedSamplerContinuous prep) (fun j : Fin m => (prep j).space) b R S.value
    (preparedForecastGridVolume prep Jalloc (fun j : Fin m => (prep j).space) b S)
    (Real.exp (-(gainLog + (nX : ℝ) + 8))) at hsκ
  change s.slicedComparisonSourceLog Ptest =
    preparedSlicedForecastSourceLog m M Jalloc Ptest at hsPu
  change ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
    (s.slicedComparisonSourceLog Ptest) =
    preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest at hsGrid
  let periodLog : ℝ := 0
  let comparisonLog := preparedSlicedForecastComparisonFloorLog m M nX Jalloc
    ((nX + m * M) + Fintype.card (Σ j, PreparedSamplerContinuous prep j))
    Pdim cost pRadius gainLog Qstride Ptest (2 * Ptest) Ecompare
  have hSourceFloor' : preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog ≤ S.value :=
    hSourceFloor
  have hfloorBounds := preparedSlicedForecastCommonFloor_bounds periodLog childLog cost comparisonLog
  have hcutoff : qnum.Hchild ≤ S.value := by
    rw [hqH]
    exact hfloorBounds.2.2.2.1.trans hSourceFloor'
  have h2S : 2 * Real.exp cost ≤ (S.value : ℝ) :=
    hfloorBounds.2.2.2.2.1.trans (Nat.cast_le.mpr hSourceFloor')
  have hlate : 2 ≤ Real.exp (-cost) * (S.value : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h2S (Real.exp_nonneg (-cost))
    have heq : Real.exp (-cost) * (2 * Real.exp cost) = 2 := by
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact heq ▸ h
  have hdet' := hdet
  have hdecX : instDecidableEqFin nX =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hdecX] at hdet'
  have hdirect' := @hdirect
  rw [hdecX] at hdirect'
  exact relativePatchSliceConclusion_of_normalized_ready
    (prep := prep) (hprep := hprep) (hpPrep := hpPrep) (hRprep := hRprep)
    (eSpatial := eSpatial) (s := s) (qnum := qnum) (qLate := qLate) (bW := bW) (ν := ν)
    (f := f) (lam := lam) (hchild := hchild) (hgain := hgain) (hReady := hReady)
    (hregularityBudget := hregularityBudget) (hpGlobal := hpGlobal)
    (hchartGlobal := hchartGlobal) (hscoreGlobal := hscoreGlobal) (hmassGlobal := hmassGlobal)
    (hfGlobal := hfGlobal) (hlam := hlam) (rule := rule)
    (hkernel := ⟨enlargedPreparedCommonCanonicalSelection m Jalloc 0 (Nat.zero_le m) 0⟩)
    (hcutoff := hcutoff) (hlate := hlate)
    (hdensity := by rw [hqδ]; exact le_rfl)
    (hlog := hqv.symm.le) (hprescribed := hsPres.symm.le)
    (hstride := by rw [hqTail]; exact preparedSlicedForecastTailCap_stride_le cost)
    centerLift (preparedSlicedForecastChildSize childLog) hqH.symm hinit
    (hqδ.trans hlδ.symm) (hqH.trans hlH.symm) (hqv.trans hlv.symm) (hqTail.trans hlTail.symm)
    hξone hmargin hu hp hbudget hSliceLog hC hCp
    (by simpa only [hqCap] using hCap) hqE.symm.le
    (by simpa only [hqPN, hqMass] using hPrecision)
    (by rw [hqCap]; exact @hdirect') hexcess hSlice hcostSlice hchartCost htest hσone e
    hU (by simpa only [hqPN, hqMass] using hEcompare)
    (by simpa only [hqPN] using hcommonTest)
    (by simpa only [ActualFixedSpatialForecastSetup.slicedComparisonSourceLog, hsD, hsPcap,
      preparedSlicedForecastSourceLog, pow_two] using hσbound)
    (by
      apply hsκ.trans
      unfold preparedForecastGridVolume preparedActualForecastGridVolume
      congr 1)
    (by linarith [hlMass0])
    (by simpa only [hsP, hlPN, hlMass] using hlarge)
    (by simpa only [hsP, hlPN, hlMass] using hRrank) hrank
    sampleFn readFn hglobal hrecovered hgood hdet'
    hPdim hX hvars hnX hGain hgainDim hstrideSource
    (by rw [hsP]; exact (le_max_left _ _).trans (le_max_right _ _))
    (by simp only [hsBad, preparedSlicedForecastBadLog, Fintype.card_fin]; exact le_rfl)
    hcost hE (Real.exp_le_one_iff.mpr (by have := Nat.cast_nonneg (α := ℝ) nX; linarith))
    ((hsCommon periodLog childLog).trans hSourceFloor')
    (by simpa only [ActualFixedSpatialForecastSetup.slicedComparisonSourceLog, hsD, hsPcap,
      preparedSlicedForecastSourceLog, pow_two] using hξsmall) hlE.symm.le
    (by simpa only [ActualFixedSpatialSlicedForecastPath.comparisonGridLog,
      ActualFixedSpatialForecastSetup.slicedComparisonSourceLog, hsD, hsPcap, hsP, hsBad, hsPres,
      hsPτ, preparedSlicedForecastSourceLog, preparedSlicedForecastGridLog, Fintype.card_fin, pow_two] using hNgrid) hcoord hbW
    hεpos hεone hCRTbudget hCRTinv hCRTtest
    (by simpa only [hsBad] using hCRTbad) (by simpa only [hsPres] using hCRTpres)
    hm hprepared hFinalBudget hRankBudget
    (by simpa only [Nat.cast_add, Nat.cast_mul] using hDmodBudget) hMatrixBudget hPatchCostBudget
    (by simpa only [hqCap] using hcapLog) (by simpa only [hqPN] using hPnative)
    hScoreBudget hFinalLarge

end Erdos3.VectorPolynomial

end

end OAI
end

