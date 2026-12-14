import Conjectures.Tfc.Tf004.SolutionRegularity
import Conjectures.Tfc.Tf010.NearNewtonFixedInteraction
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Parameter-uniform original solution regularity near the Newton parameter

F043 / TF008, source Section5 uniform potential and density cap. The frozen
original high-value equation test and strict finite power gains are reused.
Only the quantitative scalar majorants and parameter-uniform finite moments
are adapted. Constants precede every original alpha and every full-P ground.
No individual integrability, inverse/support proof or existence is replayed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace TfcTf000.NearNewtonUniformRegularity
open TfcTf000.SolutionRegularity TfcTf000.NearNewtonParameters

/-- Exact private-body reuse from SolutionRegularityYoung; no separate
mathematical credit attaches to this unchanged weighted arithmetic inequality. -/
private theorem weightedYoung_bound {r s t x y z : ℝ}
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hb : 1 / r + 1 / s + 1 / t = 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * z * y ≤ (1 - 1 / t) * (x ^ r * y ^ s) +
      (1 - 1 / s) * (x ^ r * z ^ t) +
      (1 - 1 / r) * (y ^ s * z ^ t) := by
  let A : ℝ := 1 - 1 / t
  let B : ℝ := 1 - 1 / s
  let C : ℝ := 1 - 1 / r
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hA : 0 ≤ A := by
    dsimp [A]; have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by linarith); linarith
  have hB : 0 ≤ B := by
    dsimp [B]; have hi : 1 / s ≤ 1 := (div_le_iff₀ hs0).2 (by linarith); linarith
  have hC : 0 ≤ C := by
    dsimp [C]; have hi : 1 / r ≤ 1 := (div_le_iff₀ hr0).2 (by linarith); linarith
  have hsum : A + B + C = 1 := by dsimp [A, B, C]; linarith [hb]
  have hxexp : r * A + r * B = 1 := by
    have h : A + B = 1 / r := by dsimp [A, B]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel hr0.ne']
  have hyexp : s * A + s * C = 1 := by
    have h : A + C = 1 / s := by dsimp [A, C]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel hs0.ne']
  have hzexp : t * B + t * C = 1 := by
    have h : B + C = 1 / t := by dsimp [B, C]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel ht0.ne']
  have hfactor :
      (x ^ r * y ^ s) ^ A * (x ^ r * z ^ t) ^ B * (y ^ s * z ^ t) ^ C =
        x * y * z := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy s),
      Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t),
      Real.mul_rpow (Real.rpow_nonneg hy s) (Real.rpow_nonneg hz t)]
    simp_rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz]
    calc
      x ^ (r * A) * y ^ (s * A) * (x ^ (r * B) * z ^ (t * B)) *
          (y ^ (s * C) * z ^ (t * C)) =
          (x ^ (r * A) * x ^ (r * B)) *
            (y ^ (s * A) * y ^ (s * C)) *
            (z ^ (t * B) * z ^ (t * C)) := by ring
      _ = x ^ (r * A + r * B) * y ^ (s * A + s * C) * z ^ (t * B + t * C) := by
        rw [← Real.rpow_add_of_nonneg hx (mul_nonneg hr0.le hA) (mul_nonneg hr0.le hB),
          ← Real.rpow_add_of_nonneg hy (mul_nonneg hs0.le hA) (mul_nonneg hs0.le hC),
          ← Real.rpow_add_of_nonneg hz (mul_nonneg ht0.le hB) (mul_nonneg ht0.le hC)]
      _ = x * y * z := by rw [hxexp, hyexp, hzexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean3_weighted hA hB hC
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy s))
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t))
    (mul_nonneg (Real.rpow_nonneg hy s) (Real.rpow_nonneg hz t)) hsum
  rw [hfactor] at hgm
  simpa only [A, B, C, mul_assoc, mul_left_comm, mul_comm] using hgm

/-- The existing three-product majorant with its actual power moments.
The unequal test and density exponents are retained. -/
theorem mixed_integral_power_bound {N : ℕ} {f g K : Profile N} {r s t : ℝ}
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hb : 1 / r + 1 / s + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal s) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    (∫ z, ‖f z.1 * K (z.1 - z.2) * g z.2‖
      ∂((lebesgue N).prod (lebesgue N))) ≤
      localLq r f * localLq s g + localLq r f * localLq t K +
        localLq s g * localLq t K := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hfI : Integrable (fun x => |f x| ^ r) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  have hgI : Integrable (fun x => |g x| ^ s) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hs0) ENNReal.ofReal_ne_top
  have hKI : Integrable (fun x => |K x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  let F : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |g z.2| ^ s
  let G : Space N × Space N → ℝ := fun z => |f z.1| ^ r * |K (z.1-z.2)| ^ t
  let H : Space N × Space N → ℝ := fun z => |g z.2| ^ s * |K (z.1-z.2)| ^ t
  have hFI : Integrable F ((lebesgue N).prod (lebesgue N)) := hfI.mul_prod hgI
  have hGI : Integrable G ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hfI hKI ⊢
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfI.mul_prod hKI.comp_neg)
    simpa only [Function.comp_def, G, neg_sub] using h
  have hHI : Integrable H ((lebesgue N).prod (lebesgue N)) := by
    dsimp only [lebesgue] at hgI hKI ⊢
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKI.mul_prod hgI)
    simpa only [Function.comp_def, H, mul_comm] using h
  have hFint : (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) =
      localLq r f * localLq s g :=
    integral_prod_mul (fun x : Space N => |f x| ^ r) (fun x : Space N => |g x| ^ s)
  have hGint : (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) =
      localLq r f * localLq t K := by
    rw [integral_prod _ hGI]
    simp only [G]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (fun x => |K x| ^ t) (lebesgue N)]
    rw [integral_mul_const] <;> rfl
  have hHint : (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) =
      localLq s g * localLq t K := by
    rw [integral_prod_symm _ hHI]
    simp only [H]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => |K x| ^ t)]
    rw [integral_mul_const] <;> rfl
  have hpoint : ∀ z : Space N × Space N,
      ‖f z.1 * K (z.1-z.2) * g z.2‖ ≤ F z + G z + H z := by
    intro z
    have h := weightedYoung_bound hr hs ht hb (abs_nonneg (f z.1))
      (abs_nonneg (g z.2)) (abs_nonneg (K (z.1-z.2)))
    have hF : 0 ≤ F z := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have hG : 0 ≤ G z := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have hH : 0 ≤ H z := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have h1 : 1-1/t ≤ 1 := by linarith [one_div_nonneg.mpr ht0.le]
    have h2 : 1-1/s ≤ 1 := by linarith [one_div_nonneg.mpr hs0.le]
    have h3 : 1-1/r ≤ 1 := by linarith [one_div_nonneg.mpr hr0.le]
    have hdrop := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right h1 hF)
        (mul_le_mul_of_nonneg_right h2 hG))
      (mul_le_mul_of_nonneg_right h3 hH)
    simpa only [F, G, H, one_mul, Real.norm_eq_abs, abs_mul] using h.trans hdrop
  have hi := trilinear_integrable hr hs ht hb hf hg hK
  calc
    _ ≤ ∫ z, F z + G z + H z ∂((lebesgue N).prod (lebesgue N)) :=
      integral_mono hi.norm ((hFI.add hGI).add hHI) hpoint
    _ = (∫ z, (F+G) z ∂((lebesgue N).prod (lebesgue N))) +
        (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) :=
      integral_add (hFI.add hGI) hHI
    _ = (∫ z, F z ∂((lebesgue N).prod (lebesgue N))) +
        (∫ z, G z ∂((lebesgue N).prod (lebesgue N))) +
        (∫ z, H z ∂((lebesgue N).prod (lebesgue N))) :=
      congrArg (fun c : ℝ => c + (∫ z, H z ∂((lebesgue N).prod (lebesgue N))))
        (integral_add hFI hGI)
    _ = _ := by rw [hFint, hGint, hHint]

private theorem integral_div_add_div {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f g : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (t r : ℝ) :
    (∫ x, f x / t + g x / r ∂μ) = (∫ x, f x ∂μ) / t + (∫ x, g x ∂μ) / r := by
  rw [integral_add (hf.div_const t) (hg.div_const r), integral_div, integral_div]

set_option maxHeartbeats 800000 in
/-- The exact constant in the frozen Holder row proof, made visible. -/
theorem convolution_row_power_bound {N : ℕ} {K rho : Profile N} {t r : ℝ}
    (ht : 1 < t) (hr : 1 < r) (hb : 1 / t + 1 / r = 1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    ∀ x : Space N,
      Integrable (fun y => K (x-y) * rho y) (lebesgue N) ∧
      |kernelPotential K rho x| ≤ localLq t K / t + localLq r rho / r := by
  dsimp only [lebesgue] at hK hrho ⊢
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconj : t.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hb⟩
  have hKP : Integrable (fun y => |K y| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hrP : Integrable (fun y => |rho y| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  intro x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hkx : Integrable (fun y => |K (x-y)| ^ t) volume := hmp.integrable_comp_of_integrable hKP
  have hmajorant : Integrable (fun y => |K (x-y)| ^ t / t + |rho y| ^ r / r) volume :=
    (hkx.div_const t).add (hrP.div_const r)
  have hprodMeas : AEStronglyMeasurable (fun y => K (x-y) * rho y) volume :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mul
      hrho.aestronglyMeasurable
  have hyoung : ∀ y, ‖K (x-y) * rho y‖ ≤ |K (x-y)| ^ t / t + |rho y| ^ r / r := by
    intro y
    simpa only [Real.norm_eq_abs, abs_mul] using
      Real.young_inequality_of_nonneg (abs_nonneg (K (x-y))) (abs_nonneg (rho y)) hconj
  have hi : Integrable (fun y => K (x-y) * rho y) volume :=
    hmajorant.mono' hprodMeas (Eventually.of_forall hyoung)
  refine ⟨hi, ?_⟩
  calc
    |kernelPotential K rho x| ≤ ∫ y, ‖K (x-y) * rho y‖ := by
      simpa only [kernelPotential, lebesgue, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => K (x-y) * rho y)
    _ ≤ ∫ y, |K (x-y)| ^ t / t + |rho y| ^ r / r := integral_mono hi.norm hmajorant hyoung
    _ = localLq t K / t + localLq r rho / r := by
      refine (integral_div_add_div hkx hrP t r).trans ?_
      rw [integral_sub_left_eq_self (fun y => |K y| ^ t) volume x] <;> rfl

private theorem coefficient_uniform_bound {N : ℕ} {a b : ℝ}
    (ha : 0 < a) (hbN : b < (N : ℝ)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ alpha ∈ Icc a b, |rieszConstant N alpha| ≤ G := by
  have hcont : ContinuousOn (rieszConstant N) (Icc a b) := by
    intro alpha halpha
    exact (NearNewtonRieszParameter.rieszConstant_contDiffAt
      (ha.trans_le halpha.1) (halpha.2.trans_lt hbN)).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max G 0, le_max_right _ _, fun alpha halpha => ?_⟩
  exact (show |rieszConstant N alpha| ≤ G by simpa only [Real.norm_eq_abs] using hG alpha halpha).trans
    (le_max_left _ _)

/-- Uniform true near-kernel power moment; the worst singular endpoint is a. -/
theorem exists_near_kernel_power_bound {N : ℕ} (hN : 1 ≤ N)
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (ht : 0 < t) (hnear : ((N : ℝ)-a)*t < (N : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ alpha ∈ Icc a b,
      MemLp (rieszNearKernel N alpha) (ENNReal.ofReal t) (lebesgue N) ∧
      localLq t (rieszNearKernel N alpha) ≤ M := by
  obtain ⟨G, hG, hcoef⟩ := coefficient_uniform_bound ha hbN
  have haN : a < (N : ℝ) := hab.trans_lt hbN
  have hca := rieszConstant_pos ha haN
  let D : ℝ := G / rieszConstant N a
  have hD : 0 ≤ D := div_nonneg hG hca.le
  have hbase := rieszNearKernel_memLp hN ha haN ht hnear
  have hbaseI : Integrable (fun x => |rieszNearKernel N a x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hbase.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  refine ⟨D ^ t * localLq t (rieszNearKernel N a),
    mul_nonneg (Real.rpow_nonneg hD _) (TfcTf000.localLq_nonneg _ _), ?_⟩
  intro alpha halpha
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hmargin : ((N : ℝ)-alpha)*t < (N : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left halpha.1 _) ht.le).trans_lt hnear
  have hmem := rieszNearKernel_memLp hN halpha0 halphaN ht hmargin
  have hi : Integrable (fun x => |rieszNearKernel N alpha x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hpoint : ∀ x : Space N, ‖rieszNearKernel N alpha x‖ ≤ D * ‖rieszNearKernel N a x‖ := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space N) 1
    · simp only [rieszNearKernel, indicator_of_mem hx]
      by_cases hx0 : x = 0
      · subst x
        rw [norm_rieszKernel halpha0 halphaN, norm_rieszKernel ha haN, norm_zero,
          Real.zero_rpow (by linarith : alpha-(N : ℝ) ≠ 0),
          Real.zero_rpow (by linarith : a-(N : ℝ) ≠ 0)]
        simp only [mul_zero, le_refl]
      · have hnorm0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hnormLt : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hnorm1 : ‖x‖ ≤ 1 := hnormLt.le
        have hpowers : ‖x‖ ^ (alpha-(N : ℝ)) ≤ ‖x‖ ^ (a-(N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hnorm0 hnorm1 (sub_le_sub_right halpha.1 _)
        rw [norm_rieszKernel halpha0 halphaN, norm_rieszKernel ha haN]
        calc
          _ ≤ G * ‖x‖ ^ (a-(N : ℝ)) := mul_le_mul
            ((le_abs_self _).trans (hcoef alpha halpha)) hpowers
            (Real.rpow_nonneg (norm_nonneg x) _) hG
          _ = _ := by dsimp only [D]; rw [← mul_assoc, div_mul_cancel₀ G hca.ne']
    · simp only [rieszNearKernel, indicator_of_notMem hx, norm_zero, mul_zero, le_refl]
  refine ⟨hmem, ?_⟩
  have hpow : ∀ x, |rieszNearKernel N alpha x| ^ t ≤ D ^ t * |rieszNearKernel N a x| ^ t := by
    intro x
    have h := Real.rpow_le_rpow (norm_nonneg _) (hpoint x) ht.le
    rw [Real.mul_rpow hD (norm_nonneg (rieszNearKernel N a x))] at h
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ ∫ x, D ^ t * |rieszNearKernel N a x| ^ t ∂lebesgue N :=
      integral_mono hi (hbaseI.const_mul (D ^ t)) hpow
    _ = _ := by rw [integral_const_mul] <;> rfl

/-- Uniform true far-kernel power moment; the worst tail endpoint is b. -/
theorem exists_far_kernel_power_bound {N : ℕ} (hN : 1 ≤ N)
    {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbN : b < (N : ℝ))
    (ht : 0 < t) (hfar : (N : ℝ) < ((N : ℝ)-b)*t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ alpha ∈ Icc a b,
      MemLp (rieszFarKernel N alpha) (ENNReal.ofReal t) (lebesgue N) ∧
      localLq t (rieszFarKernel N alpha) ≤ M := by
  obtain ⟨G, hG, hcoef⟩ := coefficient_uniform_bound ha hbN
  have hb : 0 < b := ha.trans_le hab
  have hcb := rieszConstant_pos hb hbN
  let D : ℝ := G / rieszConstant N b
  have hD : 0 ≤ D := div_nonneg hG hcb.le
  have hbase := rieszFarKernel_memLp hN hb hbN ht hfar
  have hbaseI : Integrable (fun x => |rieszFarKernel N b x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hbase.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  refine ⟨D ^ t * localLq t (rieszFarKernel N b),
    mul_nonneg (Real.rpow_nonneg hD _) (TfcTf000.localLq_nonneg _ _), ?_⟩
  intro alpha halpha
  have halpha0 : 0 < alpha := ha.trans_le halpha.1
  have halphaN : alpha < (N : ℝ) := halpha.2.trans_lt hbN
  have hmargin : (N : ℝ) < ((N : ℝ)-alpha)*t :=
    hfar.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left halpha.2 _) ht.le)
  have hmem := rieszFarKernel_memLp hN halpha0 halphaN ht hmargin
  have hi : Integrable (fun x => |rieszFarKernel N alpha x| ^ t) (lebesgue N) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top
  have hpoint : ∀ x : Space N, ‖rieszFarKernel N alpha x‖ ≤ D * ‖rieszFarKernel N b x‖ := by
    intro x
    by_cases hx : x ∈ (Metric.ball (0 : Space N) 1)ᶜ
    · simp only [rieszFarKernel, indicator_of_mem hx]
      have hnorm1 : 1 ≤ ‖x‖ := by
        have hx' : ¬ ‖x‖ < 1 := by simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx
        exact le_of_not_gt hx'
      have hpowers : ‖x‖ ^ (alpha-(N : ℝ)) ≤ ‖x‖ ^ (b-(N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hnorm1 (sub_le_sub_right halpha.2 _)
      rw [norm_rieszKernel halpha0 halphaN, norm_rieszKernel hb hbN]
      calc
        _ ≤ G * ‖x‖ ^ (b-(N : ℝ)) := mul_le_mul
          ((le_abs_self _).trans (hcoef alpha halpha)) hpowers
          (Real.rpow_nonneg (norm_nonneg x) _) hG
        _ = _ := by dsimp only [D]; rw [← mul_assoc, div_mul_cancel₀ G hcb.ne']
    · simp only [rieszFarKernel, indicator_of_notMem hx, norm_zero, mul_zero, le_refl]
  refine ⟨hmem, ?_⟩
  have hpow : ∀ x, |rieszFarKernel N alpha x| ^ t ≤ D ^ t * |rieszFarKernel N b x| ^ t := by
    intro x
    have h := Real.rpow_le_rpow (norm_nonneg _) (hpoint x) ht.le
    rw [Real.mul_rpow hD (norm_nonneg (rieszFarKernel N b x))] at h
    simpa only [Real.norm_eq_abs] using h
  calc
    _ ≤ ∫ x, D ^ t * |rieszFarKernel N b x| ^ t ∂lebesgue N :=
      integral_mono hi (hbaseI.const_mul (D ^ t)) hpow
    _ = _ := by rw [integral_const_mul] <;> rfl

/-- Quantitative whole-space interpolation, with no unit normalization. -/
theorem intermediate_power_le {N : ℕ} {u : Profile N} {s q : ℝ}
    (hu : MemLp u 2 (lebesgue N))
    (huq : MemLp u (ENNReal.ofReal q) (lebesgue N))
    (hs : 2 ≤ s) (hsq : s ≤ q) :
    localLq s u ≤ massL2 u + localLq q u := by
  have hq0 : 0 < q := (by norm_num : (0 : ℝ) < 2).trans_le (hs.trans hsq)
  have hi2 : Integrable (absPow 2 u) (lebesgue N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue N)
    simpa only [Real.rpow_two, Real.norm_eq_abs] using
      hu.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  have hiq : Integrable (absPow q u) (lebesgue N) := by
    change Integrable (fun x => |u x| ^ q) (lebesgue N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      huq.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have his := absPow_integrable_between hu.aestronglyMeasurable (by norm_num) hs hsq hi2 hiq
  have hpoint : ∀ x, absPow s u x ≤ absPow 2 u x + absPow q u x := by
    intro x
    by_cases hx : |u x| ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by norm_num) hs).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hsq).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
  have h := integral_mono his (hi2.add hiq) hpoint
  have hsum : (∫ x, (absPow 2 u + absPow q u) x ∂lebesgue N) =
      (∫ x, absPow 2 u x ∂lebesgue N) + (∫ x, absPow q u x ∂lebesgue N) :=
    integral_add hi2 hiq
  rw [hsum] at h
  simpa only [absPow, localLq, Real.rpow_two, massL2] using h

/-- The literal high-value equation test with a finite quantitative bound.
All near/far inputs are actual integrals; the next original consumer pays them. -/
theorem high_power_moment_bound {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u)
    {s a t C : ℝ} (ha : 0 < a) (has : a < s) (hps : params.p < s)
    (hd : 2 ≤ params.q-params.p+a)
    (ht : 1 < t) (hbal : 1/(s/a)+1/(s/params.p)+1/t=2)
    (hnear : ((params.N : ℝ)-params.alpha)*t < (params.N : ℝ))
    (hi : Integrable (absPow s u) (lebesgue params.N))
    (hC : 0 ≤ C)
    (hfar : ∀ x : Space params.N,
      Integrable (fun y => rieszFarKernel params.N params.alpha (x-y) *
        absPow params.p u y) (lebesgue params.N) ∧
      |kernelPotential (rieszFarKernel params.N params.alpha) (absPow params.p u) x| ≤ C) :
    Integrable (absPow (params.q-params.p+a) u) (lebesgue params.N) ∧
    localLq (params.q-params.p+a) u ≤
      localLq s u * localLq s u +
        2 * localLq t (rieszNearKernel params.N params.alpha) * localLq s u +
        C * localLq s u + massL2 u := by
  classical
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  have hout := high_power_gain hp hu ha has hps hd ht hbal hnear hi
  let S : Set (Space params.N) := {x | 1 < |u x|}
  let f : Profile params.N := S.indicator (absPow a u)
  have humeas := hu.1.1.aestronglyMeasurable
  have hS : NullMeasurableSet S (lebesgue params.N) :=
    stronglyMeasurable_const.aestronglyMeasurable.nullMeasurableSet_lt humeas.norm
  have hfmeas : AEStronglyMeasurable f (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (absPow a u) (lebesgue params.N) := by
      change AEStronglyMeasurable (fun x => |u x| ^ a) (lebesgue params.N)
      simpa only [Real.norm_eq_abs] using (humeas.norm.aemeasurable.pow_const a).aestronglyMeasurable
    exact hm.indicator₀ hS
  have hs0 : 0 < s := ha.trans has
  have hsr : 1 < s/a := (lt_div_iff₀ ha).2 (by linarith)
  have hpr : 1 < s/params.p := (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have heA : a*(s/a)=s := mul_div_cancel₀ s ha.ne'
  have heP : params.p*(s/params.p)=s := mul_div_cancel₀ s hp.p_pos.ne'
  have hia : Integrable (absPow (a*(s/a)) u) (lebesgue params.N) := by simpa only [heA] using hi
  have hf0 := absPow_memLp humeas (div_pos hs0 ha) hia
  have hf : MemLp f (ENNReal.ofReal (s/a)) (lebesgue params.N) := by
    apply hf0.mono' hfmeas
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simp only [f, indicator_of_mem hx, absPow, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), le_refl]
      · simp only [f, indicator_of_notMem hx, norm_zero, absPow]
        exact Real.rpow_nonneg (abs_nonneg _) _
  have hip : Integrable (absPow (params.p*(s/params.p)) u) (lebesgue params.N) := by
    simpa only [heP] using hi
  have hrho := absPow_memLp humeas (div_pos hs0 hp.p_pos) hip
  have hK := rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans ht) hnear
  have hiNear := trilinear_integrable hsr hpr ht hbal hf hrho hK
  have hin := tested_potential_integrable hiNear
  have hiF : Integrable f (lebesgue params.N) := by
    refine hi.mono' hfmeas (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · have hx1 : 1 ≤ |u x| := hx.le
      simp only [f, indicator_of_mem hx, Real.norm_eq_abs, absPow,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 has.le
    · simp only [f, indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hFle : ∀ x, f x ≤ absPow s u x := by
    intro x
    by_cases hx : x ∈ S
    · simpa only [f, indicator_of_mem hx, absPow] using
        Real.rpow_le_rpow_of_exponent_le (x := |u x|) (show 1 ≤ |u x| from hx.le) has.le
    · simpa only [f, indicator_of_notMem hx, absPow] using
        Real.rpow_nonneg (abs_nonneg (u x)) s
  have hFn : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ S
    · simpa only [f, indicator_of_mem hx, absPow] using Real.rpow_nonneg (abs_nonneg (u x)) a
    · simp only [f, indicator_of_notMem hx, le_refl]
  have hFint : (∫ x, f x ∂lebesgue params.N) ≤ localLq s u := integral_mono hiF hi hFle
  have hFpowI : Integrable (absPow (s/a) f) (lebesgue params.N) := by
    change Integrable (fun x => |f x| ^ (s/a)) (lebesgue params.N)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (div_pos hs0 ha).le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (div_pos hs0 ha)) ENNReal.ofReal_ne_top
  have hFmom : localLq (s/a) f ≤ localLq s u := by
    apply integral_mono hFpowI hi
    intro x
    by_cases hx : x ∈ S
    · simp only [absPow, f, indicator_of_mem hx,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg (u x)), heA, le_refl]
    · simp only [absPow, f, indicator_of_notMem hx, abs_zero,
        Real.zero_rpow (div_pos hs0 ha).ne']
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hRhomom : localLq (s/params.p) (absPow params.p u) = localLq s u := by
    simpa only [heP] using NearNewtonDensityConvergence.density_moment_eq params.p (s/params.p) u
  have hNbound : (∫ x, f x * kernelPotential
        (rieszNearKernel params.N params.alpha) (absPow params.p u) x ∂lebesgue params.N) ≤
      localLq s u * localLq s u +
        2 * localLq t (rieszNearKernel params.N params.alpha) * localLq s u := by
    have he : (∫ x, f x * kernelPotential
        (rieszNearKernel params.N params.alpha) (absPow params.p u) x ∂lebesgue params.N) =
        ∫ z, f z.1 * rieszNearKernel params.N params.alpha (z.1-z.2) *
          absPow params.p u z.2 ∂((lebesgue params.N).prod (lebesgue params.N)) := by
      rw [integral_prod _ hiNear]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [kernelPotential, mul_assoc, integral_const_mul]
    rw [he]
    have hNorm := mixed_integral_power_bound hsr hpr ht hbal hf hrho hK
    rw [hRhomom] at hNorm
    have hHs : 0 ≤ localLq s u := TfcTf000.localLq_nonneg _ _
    have hMk : 0 ≤ localLq t (rieszNearKernel params.N params.alpha) := TfcTf000.localLq_nonneg _ _
    calc
      _ ≤ |∫ z, f z.1 * rieszNearKernel params.N params.alpha (z.1-z.2) *
          absPow params.p u z.2 ∂((lebesgue params.N).prod (lebesgue params.N))| := le_abs_self _
      _ ≤ ∫ z, ‖f z.1 * rieszNearKernel params.N params.alpha (z.1-z.2) *
          absPow params.p u z.2‖ ∂((lebesgue params.N).prod (lebesgue params.N)) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := (lebesgue params.N).prod (lebesgue params.N))
          (fun z : Space params.N × Space params.N =>
            f z.1 * rieszNearKernel params.N params.alpha (z.1-z.2) *
              absPow params.p u z.2)
      _ ≤ _ := hNorm.trans (by
        have h1 := mul_le_mul_of_nonneg_right hFmom hHs
        have h2 := mul_le_mul_of_nonneg_right hFmom hMk
        nlinarith)
  have hfarmeas := kernelPotential_meas (rieszFarKernel_measurable params.N params.alpha).aestronglyMeasurable
    hrho.aestronglyMeasurable
  have hif : Integrable (fun x => f x * kernelPotential
      (rieszFarKernel params.N params.alpha) (absPow params.p u) x) (lebesgue params.N) :=
    hiF.mul_bdd hfarmeas (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using (hfar x).2)
  have hFbound : (∫ x, f x * kernelPotential
      (rieszFarKernel params.N params.alpha) (absPow params.p u) x ∂lebesgue params.N) ≤ C * localLq s u := by
    have hpoint : ∀ x, f x * kernelPotential
        (rieszFarKernel params.N params.alpha) (absPow params.p u) x ≤ C * f x := by
      intro x
      have hbnd := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hfar x).2) (hFn x)
      simpa only [mul_comm] using hbnd
    calc
      _ ≤ ∫ x, C * f x ∂lebesgue params.N := integral_mono hif (hiF.const_mul C) hpoint
      _ = C * ∫ x, f x ∂lebesgue params.N := integral_const_mul _ _
      _ ≤ C * localLq s u := mul_le_mul_of_nonneg_left hFint hC
  have hwhole : Integrable (fun x => f x * potential params u x) (lebesgue params.N) := by
    apply (hin.add hif).congr
    filter_upwards [hu.1.potential_integrable_ae hp] with x hx
    have hn := near_row_integrable_of_far hx (hfar x).1
    simp only [Pi.add_apply]
    rw [potential_eq_split hn (hfar x).1]
    ring
  have hwholeEq : (∫ x, f x * potential params u x ∂lebesgue params.N) =
      (∫ x, f x * kernelPotential (rieszNearKernel params.N params.alpha)
        (absPow params.p u) x ∂lebesgue params.N) +
      (∫ x, f x * kernelPotential (rieszFarKernel params.N params.alpha)
        (absPow params.p u) x ∂lebesgue params.N) := by
    rw [← integral_add hin hif]
    apply integral_congr_ae
    filter_upwards [hu.1.potential_integrable_ae hp] with x hx
    rw [potential_eq_split (near_row_integrable_of_far hx (hfar x).1) (hfar x).1]
    ring
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  have hpoint : ∀ᵐ x ∂lebesgue params.N,
      absPow (params.q-params.p+a) u x ≤ f x * potential params u x + absPow 2 u x := by
    filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
    by_cases hx : x ∈ S
    · have hux : 0 < u x := by
        have hx1 : 1 < |u x| := hx
        rw [abs_of_nonneg hxnn] at hx1
        linarith
      have hV := RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
      have hpbound : u x ^ (params.q-params.p) ≤ potential params u x := by
        rw [hV, BoundaryScalar.boundaryNonlinearity]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hux.le _)
      simp only [f, indicator_of_mem hx, absPow, abs_of_nonneg hxnn]
      calc
        _ = u x ^ a * u x ^ (params.q-params.p) := by
          rw [← Real.rpow_add hux]; congr 1; ring
        _ ≤ u x ^ a * potential params u x :=
          mul_le_mul_of_nonneg_left hpbound (Real.rpow_nonneg hux.le _)
        _ ≤ _ := le_add_of_nonneg_right (Real.rpow_nonneg hxnn _)
    · have hx1 : |u x| ≤ 1 := le_of_not_gt hx
      simp only [f, indicator_of_notMem hx, zero_mul, zero_add, absPow]
      exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx1 (by norm_num) hd
  have hI := integral_mono_ae hout (hwhole.add hmass) hpoint
  have hsum : (∫ x, ((fun x => f x * potential params u x) + absPow 2 u) x
        ∂lebesgue params.N) =
      (∫ x, f x * potential params u x ∂lebesgue params.N) +
        (∫ x, absPow 2 u x ∂lebesgue params.N) :=
    integral_add hwhole hmass
  rw [hsum] at hI
  have hmassEq : (∫ x, absPow 2 u x ∂lebesgue params.N) = massL2 u := by
    simp only [absPow, Real.rpow_two, massL2]
  rw [hwholeEq, hmassEq] at hI
  exact ⟨hout, hI.trans (by linarith [hNbound, hFbound])⟩

/-- A fixed supercritical power and its genuine common bound precede
all nearby parameters and every original ground state. -/
theorem exists_original_ground_supercritical_power_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon s M : ℝ, 0 < epsilon ∧ epsilon < 2 ∧ 0 ≤ M ∧
      (N : ℝ)*p/(2-epsilon) < s ∧
      ∀ alpha ∈ Icc (2-epsilon) (2+epsilon),
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          Integrable (absPow s u) (lebesgue N) ∧ localLq s u ≤ M := by
  obtain ⟨epsilon0, lower, U, hepsilon0, hlower, hU, hcommon⟩ :=
    NearNewtonGroundMoments.exists_ground_moment_bounds_window hN hpLower hpUpper hq
  let epsilon : ℝ := min (epsilon0/2) 1
  let a : ℝ := 2-epsilon
  let b : ℝ := 2+epsilon
  have hepsilon : 0 < epsilon := lt_min (half_pos hepsilon0) zero_lt_one
  have hepsilon2 : epsilon < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hepsilon0' : epsilon < epsilon0 :=
    (min_le_left _ _).trans_lt (by linarith)
  have halphaNear : ∀ alpha ∈ Icc a b, |alpha-2| < epsilon0 := by
    intro alpha halpha
    have habs : |alpha-2| ≤ epsilon := abs_le.mpr ⟨by dsimp [a] at halpha; linarith [halpha.1],
      by dsimp [b] at halpha; linarith [halpha.2]⟩
    exact habs.trans_lt hepsilon0'
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hpa : (nearParameters N p q a).IsAdmissible :=
    (hcommon a (halphaNear a ⟨le_rfl, hab⟩)).1
  have hpb : (nearParameters N p q b).IsAdmissible :=
    (hcommon b (halphaNear b ⟨hab, le_rfl⟩)).1
  have ha0 : 0 < a := hpa.alpha_pos
  have hbN : b < (N : ℝ) := hpb.alpha_lt_N
  have hN1 : 1 ≤ N := by omega
  have hdomain (alpha : ℝ) (halpha : alpha ∈ Icc a b) :
      (nearParameters N p q alpha).IsAdmissible := (hcommon alpha (halphaNear alpha halpha)).1
  have hmass (alpha : ℝ) (halpha : alpha ∈ Icc a b) (u : Profile N)
      (hu : IsGroundState (nearParameters N p q alpha) u) : massL2 u ≤ U :=
    ((hcommon alpha (halphaNear alpha halpha)).2 u hu).2.1
  have hlocal (alpha : ℝ) (halpha : alpha ∈ Icc a b) (u : Profile N)
      (hu : IsGroundState (nearParameters N p q alpha) u) : localLq q u ≤ U :=
    ((hcommon alpha (halphaNear alpha halpha)).2 u hu).2.2.2.1
  obtain ⟨rf, tf, hrf, htf, hbf, hlof, hhif, hfarMargin⟩ := exists_far_exponents hpb
  obtain ⟨Mf, hMf, hfarKernel⟩ := exists_far_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htf) hfarMargin
  let C : ℝ := Mf/tf + 2*U/rf
  have hC : 0 ≤ C := add_nonneg (div_nonneg hMf (zero_lt_one.trans htf).le)
    (div_nonneg (mul_nonneg (by norm_num) hU.le) (zero_lt_one.trans hrf).le)
  have hfar : ∀ alpha ∈ Icc a b, ∀ u : Profile N,
      IsGroundState (nearParameters N p q alpha) u →
      ∀ x : Space N, Integrable (fun y => rieszFarKernel N alpha (x-y)*absPow p u y) (lebesgue N) ∧
        |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| ≤ C := by
    intro alpha halpha u hu x
    have had : AdmissibleFunction (nearParameters N p q alpha) u := hu.isPohozaevCompetitor.1
    have hrho : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
      had.density_memLp (hdomain alpha halpha) (zero_lt_one.trans hrf) hlof hhif
    have hpower : localLq (p*rf) u ≤ massL2 u + localLq q u :=
      intermediate_power_le had.1 had.2 hlof hhif
    have hmoment : localLq (p*rf) u ≤ 2*U :=
      hpower.trans (by linarith [hmass alpha halpha u hu, hlocal alpha halpha u hu])
    have hRhoMoment : localLq rf (absPow p u) = localLq (p*rf) u :=
      NearNewtonDensityConvergence.density_moment_eq p rf u
    obtain ⟨hrow, hbound⟩ := convolution_row_power_bound htf hrf hbf
      (hfarKernel alpha halpha).1 hrho x
    refine ⟨hrow, hbound.trans ?_⟩
    rw [hRhoMoment]
    exact add_le_add
      (div_le_div_of_nonneg_right (hfarKernel alpha halpha).2 (zero_lt_one.trans htf).le)
      (div_le_div_of_nonneg_right hmoment (zero_lt_one.trans hrf).le)
  let P : ℝ → Prop := fun s => ∃ M : ℝ, 0 ≤ M ∧ ∀ alpha ∈ Icc a b,
    ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
      Integrable (absPow s u) (lebesgue N) ∧ localLq s u ≤ M
  have hPq : P q := by
    refine ⟨U, hU.le, fun alpha halpha u hu => ?_⟩
    exact ⟨hu.isPohozaevCompetitor.1.localLq_integrable (hdomain alpha halpha).q_pos,
      hlocal alpha halpha u hu⟩
  have hgain (s : ℝ) (hs : q ≤ s) (hsc : s ≤ (N : ℝ)*p/a) (hPs : P s) :
      ∃ snew : ℝ, s + upperIncrement (nearParameters N p q a) ≤ snew ∧ P snew := by
    obtain ⟨M, hM, hinput⟩ := hPs
    obtain ⟨test, t, htest, htests, hps, hd, ht, hb, hnear, hinc⟩ := upper_step_exponents hpa hs hsc
    obtain ⟨Mk, hMk, hkernel⟩ := exists_near_kernel_power_bound hN1 ha0 hab hbN (zero_lt_one.trans ht) hnear
    let Mnew : ℝ := M*M + 2*Mk*M + C*M + U
    have hMnew : 0 ≤ Mnew := by dsimp only [Mnew]; positivity
    refine ⟨q-p+test, hinc, Mnew, hMnew, ?_⟩
    intro alpha halpha u hu
    have hI := hinput alpha halpha u hu
    have hmargin : ((N : ℝ)-alpha)*t < (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left halpha.1 _) (zero_lt_one.trans ht).le).trans_lt hnear
    have hstep := high_power_moment_bound (hdomain alpha halpha) hu.isSolution
      htest htests hps hd ht hb hmargin hI.1 hC (hfar alpha halpha u hu)
    dsimp only [nearParameters] at hstep
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    have hMom0 : 0 ≤ localLq s u := TfcTf000.localLq_nonneg _ _
    have hsq := mul_le_mul hI.2 hI.2 hMom0 hM
    have hprod := mul_le_mul (hkernel alpha halpha).2 hI.2 hMom0 hMk
    have hCM := mul_le_mul_of_nonneg_left hI.2 hC
    dsimp only [Mnew]
    nlinarith [hmass alpha halpha u hu]
  have hex : ∃ s : ℝ, (N : ℝ)*p/a < s ∧ P s := by
    by_contra h
    have hbound : ∀ s : ℝ, P s → s ≤ (N : ℝ)*p/a := by
      intro s hPs
      by_contra hs
      exact h ⟨s, lt_of_not_ge hs, hPs⟩
    have hdelta := upperIncrement_pos hpa
    have hseq : ∀ n : ℕ, ∃ s : ℝ, q+(n : ℝ)*upperIncrement (nearParameters N p q a) ≤ s ∧ P s := by
      intro n
      induction n with
      | zero => exact ⟨q, by simp, hPq⟩
      | succ n ih =>
        obtain ⟨s, hs, hPs⟩ := ih
        have hqs : q ≤ s := by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        obtain ⟨snew, hinc, hPnew⟩ := hgain s hqs (hbound s hPs) hPs
        refine ⟨snew, ?_, hPnew⟩
        push_cast
        nlinarith
    obtain ⟨n, hn⟩ := exists_nat_gt (((N : ℝ)*p/a-q)/upperIncrement (nearParameters N p q a))
    obtain ⟨s, hs, hPs⟩ := hseq n
    have hlarge := (div_lt_iff₀ hdelta).1 hn
    linarith [hbound s hPs]
  obtain ⟨s, hs, M, hM, hinput⟩ := hex
  refine ⟨epsilon, s, M, hepsilon, hepsilon2, hM, hs, ?_⟩
  intro alpha halpha
  exact ⟨hdomain alpha halpha, hinput alpha halpha⟩

/-- Actual Section5 cap, with constants before every alpha and original ground.
No radiality, selected branch or pointwise-density cap is a premise. -/
theorem exists_original_ground_uniform_sup_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1+2/(N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2*(N : ℝ)*p/((N : ℝ)+2) < q) :
    ∃ epsilon CV Crho : ℝ, 0 < epsilon ∧ 0 ≤ CV ∧ 0 ≤ Crho ∧
      ∀ alpha : ℝ, |alpha-2| < epsilon →
        (nearParameters N p q alpha).IsAdmissible ∧
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          (∀ x : Space N, |potential (nearParameters N p q alpha) u x| ≤ CV) ∧
          (∀ᵐ x ∂lebesgue N, ‖absPow p u x‖ ≤ Crho) := by
  obtain ⟨epsilonS, s, Ms, hepsilonS, hepsilonS2, hMs, hs, hinput⟩ :=
    exists_original_ground_supercritical_power_window hN hpLower hpUpper hq
  obtain ⟨epsilonG, lower, U, hepsilonG, hlower, hU, hcommon⟩ :=
    NearNewtonGroundMoments.exists_ground_moment_bounds_window hN hpLower hpUpper hq
  let a : ℝ := 2-epsilonS
  let b : ℝ := 2+epsilonS
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hpa : (nearParameters N p q a).IsAdmissible := (hinput a ⟨le_rfl, hab⟩).1
  have hpb : (nearParameters N p q b).IsAdmissible := (hinput b ⟨hab, le_rfl⟩).1
  have ha0 : 0 < a := hpa.alpha_pos
  have hbN : b < (N : ℝ) := hpb.alpha_lt_N
  have hp0 : 0 < p := hpa.p_pos
  have hqmp : 0 < q-p := sub_pos.mpr hpa.q_gt_p
  have hcritp : p < (N : ℝ)*p/a := by
    apply (lt_div_iff₀ ha0).2
    nlinarith [hpa.alpha_lt_N]
  have hsp : p < s := hcritp.trans hs
  have hs0 : 0 < s := hp0.trans hsp
  have hden : 0 < s-p := sub_pos.mpr hsp
  let rn : ℝ := s/p
  let tn : ℝ := s/(s-p)
  have hrn : 1 < rn := by dsimp only [rn]; exact (lt_div_iff₀ hp0).2 (by linarith)
  have htn : 1 < tn := by dsimp only [tn]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hbn : 1/tn+1/rn=1 := by
    dsimp only [tn, rn]
    field_simp [hs0.ne', hp0.ne', hden.ne'] <;> ring
  have hnear : ((N : ℝ)-a)*tn < (N : ℝ) := by
    dsimp only [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    have hstrict := (div_lt_iff₀ ha0).1 hs
    nlinarith
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Mn, hMn, hnearKernel⟩ := exists_near_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htn) hnear
  obtain ⟨rf, tf, hrf, htf, hbf, hlof, hhif, hfarMargin⟩ := exists_far_exponents hpb
  obtain ⟨Mf, hMf, hfarKernel⟩ := exists_far_kernel_power_bound
    hN1 ha0 hab hbN (zero_lt_one.trans htf) hfarMargin
  let epsilon : ℝ := min epsilonS epsilonG
  have hepsilon : 0 < epsilon := lt_min hepsilonS hepsilonG
  let CV : ℝ := Mn/tn + Ms/rn + (Mf/tf+2*U/rf)
  have hCV : 0 ≤ CV := add_nonneg
    (add_nonneg (div_nonneg hMn (zero_lt_one.trans htn).le)
      (div_nonneg hMs (zero_lt_one.trans hrn).le))
    (add_nonneg (div_nonneg hMf (zero_lt_one.trans htf).le)
      (div_nonneg (mul_nonneg (by norm_num) hU.le) (zero_lt_one.trans hrf).le))
  let Crho : ℝ := CV ^ (p/(q-p))
  have hCrho : 0 ≤ Crho := Real.rpow_nonneg hCV _
  refine ⟨epsilon, CV, Crho, hepsilon, hCV, hCrho, ?_⟩
  intro alpha halpha
  have hsmallS : |alpha-2| < epsilonS := halpha.trans_le (min_le_left _ _)
  have hsmallG : |alpha-2| < epsilonG := halpha.trans_le (min_le_right _ _)
  have halphaI : alpha ∈ Icc a b := by
    have ha := (abs_lt.mp hsmallS).1
    have hb := (abs_lt.mp hsmallS).2
    dsimp only [a, b]
    exact ⟨by linarith, by linarith⟩
  have had := (hinput alpha halphaI).1
  refine ⟨had, ?_⟩
  intro u hu
  have huad : AdmissibleFunction (nearParameters N p q alpha) u := hu.isPohozaevCompetitor.1
  have hI := (hinput alpha halphaI).2 u hu
  have hcommonU := (hcommon alpha hsmallG).2 u hu
  have hAu : massL2 u ≤ U := hcommonU.2.1
  have hBu : localLq q u ≤ U := hcommonU.2.2.2.1
  have heP : p*rn=s := by dsimp only [rn]; exact mul_div_cancel₀ s hp0.ne'
  have hIn : Integrable (absPow (p*rn) u) (lebesgue N) := by simpa only [heP] using hI.1
  have hRhon := absPow_memLp huad.1.aestronglyMeasurable (zero_lt_one.trans hrn) hIn
  have hRhoN : localLq rn (absPow p u)=localLq s u := by
    simpa only [heP] using NearNewtonDensityConvergence.density_moment_eq p rn u
  have hRhof : MemLp (absPow p u) (ENNReal.ofReal rf) (lebesgue N) :=
    huad.density_memLp had (zero_lt_one.trans hrf) hlof hhif
  have hRhoF : localLq rf (absPow p u)=localLq (p*rf) u :=
    NearNewtonDensityConvergence.density_moment_eq p rf u
  have hPowerF : localLq (p*rf) u ≤ massL2 u + localLq q u :=
    intermediate_power_le huad.1 huad.2 hlof hhif
  have hMomentF : localLq (p*rf) u ≤ 2*U := hPowerF.trans (by linarith)
  have hVbound : ∀ x : Space N, |potential (nearParameters N p q alpha) u x| ≤ CV := by
    intro x
    obtain ⟨hn, hnBound⟩ := convolution_row_power_bound htn hrn hbn
      (hnearKernel alpha halphaI).1 hRhon x
    obtain ⟨hf, hfBound⟩ := convolution_row_power_bound htf hrf hbf
      (hfarKernel alpha halphaI).1 hRhof x
    rw [hRhoN] at hnBound
    rw [hRhoF] at hfBound
    have hnCap : |kernelPotential (rieszNearKernel N alpha) (absPow p u) x| ≤ Mn/tn+Ms/rn :=
      hnBound.trans (add_le_add
        (div_le_div_of_nonneg_right (hnearKernel alpha halphaI).2 (zero_lt_one.trans htn).le)
        (div_le_div_of_nonneg_right hI.2 (zero_lt_one.trans hrn).le))
    have hfCap : |kernelPotential (rieszFarKernel N alpha) (absPow p u) x| ≤ Mf/tf+2*U/rf :=
      hfBound.trans (add_le_add
        (div_le_div_of_nonneg_right (hfarKernel alpha halphaI).2 (zero_lt_one.trans htf).le)
        (div_le_div_of_nonneg_right hMomentF (zero_lt_one.trans hrf).le))
    rw [potential_eq_split (params := nearParameters N p q alpha) (u := u) hn hf]
    exact (abs_add_le _ _).trans (add_le_add hnCap hfCap)
  refine ⟨hVbound, ?_⟩
  filter_upwards [hu.isSolution.2.1, hu.isSolution.2.2.2] with x hxnn hxeq
  change 0 ≤ u x at hxnn
  by_cases hx0 : u x = 0
  · simpa only [absPow, hx0, abs_zero, Real.zero_rpow hp0.ne', norm_zero] using hCrho
  · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
    have hV := RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
    have hpower : u x ^ (q-p) ≤ CV := by
      have hbnd : u x ^ (q-p) ≤ potential (nearParameters N p q alpha) u x := by
        rw [hV, BoundaryScalar.boundaryNonlinearity]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hux.le _)
      exact hbnd.trans ((le_abs_self _).trans (hVbound x))
    have hExp : 0 ≤ p/(q-p) := (div_pos hp0 hqmp).le
    have he : (q-p)*(p/(q-p))=p := mul_div_cancel₀ p hqmp.ne'
    have hbnd := Real.rpow_le_rpow (Real.rpow_nonneg hux.le _) hpower hExp
    simpa only [Crho, absPow, Real.norm_eq_abs, abs_of_nonneg hxnn,
      abs_of_nonneg (Real.rpow_nonneg hxnn _), ← Real.rpow_mul hxnn, he] using hbnd

end TfcTf000.NearNewtonUniformRegularity
end
end
