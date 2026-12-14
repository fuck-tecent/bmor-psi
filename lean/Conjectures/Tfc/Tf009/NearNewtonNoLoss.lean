import Conjectures.Tfc.Tf009.NearNewtonFixedInteraction
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Both original endpoint moments are recovered by sharp equality

F043 / TF008, all-ground-state-compactness (4.3)-(4.5). The true original
normalization is independent of alpha. Its paid uniform interaction window
therefore identifies the fixed Newton quotient for EVERY ground sequence.
Positive common moments and actual quotient attainment give the limiting
sharp product identity. The fixed interaction limit then forces BOTH Fatou
bounds to be equalities. The proved variable-moment min argument supplies
strong L2/Lq. No endpoint equality, nonzero/ground limit or weighted entry
is an original-ground premise. No new existence producer is introduced.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonNoLoss

open TfcTf000.AlphaZero TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters
  TfcTf000.NearNewtonSharpConstant TfcTf000.NearNewtonGroundMoments

def commonMomentProduct (N : ℕ) (p q alpha : ℝ) : ℝ :=
  commonMass N p q alpha ^ massExponent (nearParameters N p q alpha) *
    commonLocal N p q alpha ^ localExponent (nearParameters N p q alpha)

/-- The physical two-moment normalization, never asserted to solve the
equation, converts the paid normalized window into actual fixed quotients. -/
theorem original_ground_fixed_quotient_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => quotient (nearParameters N p q 2) (u n))
      atTop (𝓝 (sharpConstant N p q 2)) := by
  have hp2 := newton_admissible hN hpLower hq
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  let U : ℕ → Profile N := fun n => normalizedProfile (nearParameters N p q 2) (u n)
  have hUad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (U n) :=
    normalizedProfile_admissible hp2 (huad n) (hunz n)
  have hU2 (n : ℕ) : massL2 (U n) = 1 :=
    normalizedProfile_massL2 hp2 (huad n) (hunz n)
  have hUq (n : ℕ) : localLq q (U n) = 1 :=
    normalizedProfile_localLq hp2 (huad n) (hunz n)
  have hQ2 (n : ℕ) : interaction (nearParameters N p q 2) (U n) =
      quotient (nearParameters N p q 2) (u n) :=
    normalizedProfile_interaction_eq_quotient hp2 (huad n) (hunz n)
  have hQa (n : ℕ) : interaction (nearParameters N p q (alpha n)) (U n) =
      sharpConstant N p q (alpha n) := by
    have hnorm : normalizedProfile (nearParameters N p q (alpha n)) (u n) = U n := rfl
    rw [← hnorm]
    exact (normalizedProfile_interaction_eq_quotient (hu n).isAdmissible
      (hu n).isPohozaevCompetitor.1 (hunz n)).trans (ground_quotient_eq_sharpConstant (hu n))
  obtain ⟨epsilon, L, hepsilon, hL, hadm, hbound⟩ :=
    NearNewtonInteraction.exists_normalized_interaction_lipschitz_window
      hN hpLower hpUpper hq
  have hnear : ∀ᶠ n in atTop, |alpha n - 2| < epsilon := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      halpha.eventually (Metric.ball_mem_nhds (2 : ℝ) hepsilon)
  have htwo : |(2 : ℝ) - 2| < epsilon := by simpa only [sub_self, abs_zero] using hepsilon
  have hestimate : ∀ᶠ n in atTop,
      |sharpConstant N p q (alpha n) - quotient (nearParameters N p q 2) (u n)| ≤
        L * |alpha n - 2| := by
    filter_upwards [hnear] with n hn
    have h := hbound (alpha n) 2 hn htwo (U n) (hUad n) (hU2 n) (hUq n)
    simpa only [hQa n, hQ2 n] using h
  have hmajor : Tendsto (fun n => L * |alpha n - 2|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).mul
        (halpha.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2))).abs
  have habs := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hestimate hmajor
  have hdiff : Tendsto (fun n => sharpConstant N p q (alpha n) -
      quotient (nearParameters N p q 2) (u n)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, sub_zero] using habs)
  have hC : Tendsto (fun n => sharpConstant N p q (alpha n)) atTop
      (𝓝 (sharpConstant N p q 2)) :=
    (sharpConstant_continuousAt_two hN hpLower hpUpper hq).tendsto.comp halpha
  simpa only [sub_zero, sub_sub_cancel] using hC.sub hdiff

private theorem ground_momentProducts_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => momentProduct (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) ∧
    Tendsto (fun n => momentProduct (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hApos, hBpos, hDpos⟩ := common_moments_pos hp2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hac : ContinuousAt (fun alpha : ℝ => massExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      (q * ((N : ℝ) + alpha) - 2 * (N : ℝ) * p) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hbc : ContinuousAt (fun alpha : ℝ => localExponent (nearParameters N p q alpha)) 2 := by
    change ContinuousAt (fun alpha : ℝ =>
      2 * ((N : ℝ) * (p-1) - alpha) / ((N : ℝ) * (q-2))) 2
    fun_prop
  have hprod : ContinuousAt (fun alpha : ℝ => commonMomentProduct N p q alpha) 2 :=
    (hAc.rpow hac (Or.inl hApos.ne')).mul (hBc.rpow hbc (Or.inl hBpos.ne'))
  have hvariable : Tendsto (fun n => momentProduct (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
    apply (hprod.tendsto.comp halpha).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_def, commonMomentProduct, momentProduct, nearParameters,
        (ground_moments_eq_common (hu n)).1, (ground_moments_eq_common (hu n)).2.1]
  have hMass : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    (hAc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hLocal : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    (hBc.tendsto.comp halpha).congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  have hfixed : Tendsto (fun n => momentProduct (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonMomentProduct N p q 2)) := by
    simpa only [momentProduct, commonMomentProduct, nearParameters] using
      (hMass.rpow_const (p := massExponent (nearParameters N p q 2)) (Or.inl hApos.ne')).mul
        (hLocal.rpow_const (p := localExponent (nearParameters N p q 2)) (Or.inl hBpos.ne'))
  exact ⟨hvariable, hfixed⟩

/-- The actual supplied ground sequence identifies the source common
product limit; no separate existence or common-product oracle is required. -/
theorem original_ground_fixed_interaction_tendsto {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n)) :
    Tendsto (fun n => interaction (nearParameters N p q 2) (u n))
      atTop (𝓝 (commonInteraction N p q 2)) ∧
    commonInteraction N p q 2 = sharpConstant N p q 2 * commonMomentProduct N p q 2 := by
  have hp2 := newton_admissible hN hpLower hq
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u n) :=
    (hu n).isPohozaevCompetitor.1
  have hunz (n : ℕ) : NonzeroAE (u n) := (hu n).isPohozaevCompetitor.2.1
  obtain ⟨hvariable, hfixed⟩ := ground_momentProducts_tendsto hN hpLower hpUpper hq halpha hu
  have hQfixed := original_ground_fixed_quotient_tendsto hN hpLower hpUpper hq halpha hu
  have hDfixed : Tendsto (fun n => interaction (nearParameters N p q 2) (u n)) atTop
      (𝓝 (sharpConstant N p q 2 * commonMomentProduct N p q 2)) := by
    apply (hQfixed.mul hfixed).congr'
    exact Eventually.of_forall fun n => by
      exact div_mul_cancel₀ _ (momentProduct_pos (huad n) hp2.q_pos (hunz n)).ne'
  have hC : Tendsto (fun n => sharpConstant N p q (alpha n)) atTop
      (𝓝 (sharpConstant N p q 2)) :=
    (sharpConstant_continuousAt_two hN hpLower hpUpper hq).tendsto.comp halpha
  have hDvariable : Tendsto (fun n => interaction (nearParameters N p q (alpha n)) (u n)) atTop
      (𝓝 (sharpConstant N p q 2 * commonMomentProduct N p q 2)) := by
    apply (hC.mul hvariable).congr'
    exact Eventually.of_forall fun n => by
      have hcancel : quotient (nearParameters N p q (alpha n)) (u n) *
          momentProduct (nearParameters N p q (alpha n)) (u n) =
            interaction (nearParameters N p q (alpha n)) (u n) :=
        div_mul_cancel₀ _ (momentProduct_pos (hu n).isPohozaevCompetitor.1
          (hu n).isAdmissible.q_pos (hunz n)).ne'
      have hidentity : sharpConstant N p q (alpha n) *
          momentProduct (nearParameters N p q (alpha n)) (u n) =
            interaction (nearParameters N p q (alpha n)) (u n) :=
        (congrArg (fun c : ℝ => c * momentProduct (nearParameters N p q (alpha n)) (u n))
          (ground_quotient_eq_sharpConstant (hu n))).symm.trans hcancel
      exact hidentity
  have hCommon : Tendsto (fun n => interaction (nearParameters N p q (alpha n)) (u n))
      atTop (𝓝 (commonInteraction N p q 2)) :=
    ((common_moments_continuousAt_two hN hpLower hpUpper hq).2.2.tendsto.comp halpha).congr
      (fun n => (ground_moments_eq_common (hu n)).2.2.symm)
  have hidentity : commonInteraction N p q 2 =
      sharpConstant N p q 2 * commonMomentProduct N p q 2 :=
    tendsto_nhds_unique hCommon hDvariable
  rw [← hidentity] at hDfixed
  exact ⟨hDfixed, hidentity⟩

private theorem both_endpoints_recovered {A B A0 B0 a b : ℝ}
    (hApos : 0 < A) (hBpos : 0 < B) (hA0pos : 0 < A0) (hB0pos : 0 < B0)
    (ha : 0 < a) (hb : 0 < b) (hA : A ≤ A0) (hB : B ≤ B0)
    (hproduct : A ^ a * B ^ b = A0 ^ a * B0 ^ b) : A = A0 ∧ B = B0 := by
  have hAEq : A = A0 := by
    by_contra hneq
    have hAlt : A < A0 := (Ne.le_iff_lt hneq).mp hA
    have hpowA := Real.rpow_lt_rpow hApos.le hAlt ha
    have hpowB := Real.rpow_le_rpow hBpos.le hB hb.le
    have hlt : A ^ a * B ^ b < A0 ^ a * B0 ^ b := by
      calc
        _ < A0 ^ a * B ^ b := mul_lt_mul_of_pos_right hpowA (Real.rpow_pos_of_pos hBpos _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpowB (Real.rpow_nonneg hA0pos.le _)
    exact (ne_of_lt hlt) hproduct
  refine ⟨hAEq, le_antisymm hB ?_⟩
  rw [hAEq] at hproduct
  have hpowEq : B ^ b = B0 ^ b :=
    mul_left_cancel₀ (Real.rpow_pos_of_pos hA0pos a).ne' hproduct
  exact (Real.rpow_le_rpow_iff hB0pos.le hBpos.le hb).mp hpowEq.ge

set_option maxHeartbeats 1000000 in
/-- Literal source(4.3)-(4.5) for EVERY original sequence, with no selected
ground branch and no endpoint/nonzero premise. All desired strong errors
are conclusions on the same strict subsequence. -/
theorem original_ground_no_loss_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧ NonzeroAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N p q 2) v ∧
        massL2 v = commonMass N p q 2 ∧ localLq q v = commonLocal N p q 2 ∧
        interaction (nearParameters N p q 2) v = commonInteraction N p q 2 ∧
        Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => localLq q (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (u (sigma n)-v) (ENNReal.ofReal q) (lebesgue N))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, hFixed⟩ :=
    NearNewtonFixedInteraction.original_ground_fixed_interaction_subsequence
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u) hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have halphaSub : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 (2 : ℝ)) :=
    halpha.comp hsigma.tendsto_atTop
  obtain ⟨hDseq, hcommonProduct⟩ := original_ground_fixed_interaction_tendsto (N := N) (p := p) (q := q)
    (alpha := fun n => alpha (sigma n)) (u := fun n => u (sigma n)) hN hpLower hpUpper hq halphaSub (fun n => hu (sigma n))
  have hDv : interaction (nearParameters N p q 2) v = commonInteraction N p q 2 :=
    tendsto_nhds_unique hFixed hDseq
  obtain ⟨hA0pos, hB0pos, hD0pos⟩ := common_moments_pos hp2
  have hvnz : NonzeroAE v := by
    intro hz
    have hzero := P2Mass.interaction_eq_zero_of_ae_zero (params := nearParameters N p q 2) (u := v) hp2.p_pos hz
    rw [hDv] at hzero
    exact hD0pos.ne' hzero
  have hAvPos : 0 < massL2 v := hvad.massL2_pos hvnz
  have hBvPos : 0 < localLq q v := P2Mass.localLq_pos (params := nearParameters N p q 2) (u := v) hvad hp2.q_pos hvnz
  have hprodUpper : momentProduct (nearParameters N p q 2) v ≤ commonMomentProduct N p q 2 :=
    mul_le_mul (Real.rpow_le_rpow hAvPos.le hvA (massExponent_pos hp2).le)
      (Real.rpow_le_rpow hBvPos.le hvB (localExponent_pos hp2).le)
      (Real.rpow_nonneg hBvPos.le _) (Real.rpow_nonneg hA0pos.le _)
  have hsharp := admissible_interaction_le_sharpConstant hp2 hvad
  rw [hDv, hcommonProduct] at hsharp
  have hprodEq : momentProduct (nearParameters N p q 2) v = commonMomentProduct N p q 2 :=
    le_antisymm hprodUpper ((mul_le_mul_iff_of_pos_left (sharpConstant_pos hp2)).mp hsharp)
  have hRecovered := both_endpoints_recovered hAvPos hBvPos hA0pos hB0pos
    (massExponent_pos hp2) (localExponent_pos hp2) hvA hvB hprodEq
  have hAeq : massL2 v = commonMass N p q 2 := hRecovered.1
  have hBeq : localLq q v = commonLocal N p q 2 := hRecovered.2
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hMass : Tendsto (fun n => massL2 (u (sigma n))) atTop (𝓝 (massL2 v)) := by
    rw [hAeq]
    exact (hAc.tendsto.comp halphaSub).congr
      (fun n => (ground_moments_eq_common (hu (sigma n))).1.symm)
  have hLocal : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 (localLq q v)) := by
    rw [hBeq]
    exact (hBc.tendsto.comp halphaSub).congr
      (fun n => (ground_moments_eq_common (hu (sigma n))).2.1.symm)
  have hMom2 : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 (localLq 2 v)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hMass
  have hU2 (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u (sigma n)) 2 (lebesgue N) := (hu (sigma n)).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hV2 : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp v 2 (lebesgue N) := hvad.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have hUq (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal q) (lebesgue N) :=
    (hu (sigma n)).isPohozaevCompetitor.1.2
  have hUn (n : ℕ) : NonnegativeAE (u (sigma n)) := (hu (sigma n)).isSolution.2.1
  have hPow2 := NearNewtonDensityConvergence.variable_power_error_tendsto (f := fun n => u (sigma n)) (v := v)
    (by norm_num : (1 : ℝ) ≤ 2) hUn hvn hU2 hV2 hMom2 hpoint
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans hp2.q_gt_two.le
  have hPowq := NearNewtonDensityConvergence.variable_power_error_tendsto (f := fun n => u (sigma n)) (v := v)
    hq1 hUn hvn hUq hvad.2 hLocal hpoint
  have hL2 : Tendsto (fun n => massL2 (u (sigma n)-v)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hPow2
  have hE2raw := CriticalProfile.eLpNorm_tendsto_zero_of_power_error (w := fun n => u (sigma n) - v) (by norm_num : (0 : ℝ) < 2)
    (Eventually.of_forall fun n => (hU2 n).sub hV2) hPow2
  have hE2 : Tendsto (fun n => eLpNorm (u (sigma n)-v) 2 (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) := by simpa only [ENNReal.ofReal_ofNat] using hE2raw
  have hEq := CriticalProfile.eLpNorm_tendsto_zero_of_power_error (w := fun n => u (sigma n) - v) hp2.q_pos
    (Eventually.of_forall fun n => (hUq n).sub hvad.2) hPowq
  exact ⟨sigma, hsigma, v, wv, hvn, hvnz, hvmeas, hpoint, hvad, hAeq, hBeq, hDv,
    hL2, hPowq, hE2, hEq⟩

end TfcTf000.NearNewtonNoLoss
