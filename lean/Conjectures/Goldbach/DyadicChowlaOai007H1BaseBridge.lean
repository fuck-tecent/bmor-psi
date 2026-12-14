import Mathlib
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai32
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedSpectral
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedDeletion
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.StridedCentering
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.PrimeInputs

/-!
Formalization of `L-goldbach-dyadic-chowla-oai007-h1-base-bridge`:
Uniform 2^s-strided reduction of ordinary dyadic Liouville two-point correlations
to the L^(-31/100) uniform 2^s-strided short exponential sum hypothesis.

Ported and adapted from OpenAI Math Family 007 (`openai/math` commit `231fff3d`,
Apache License 2.0): Braverman depth-22 (`Oai01`–`Oai32`), rough Fourier sieve,
finite-law comparison, padding/prohibited-word/forest/spectral machinery
(`Oai33`–`Oai39`), adapted to uniform `2^s`-strided blocks (`OddPrimeBijection`,
`StridedDeletion`, `StridedSpectral`, `StridedCentering`) with prime inputs
discharged from GRH (`Main`) and verified Goldbach modules (`GmUnsmoothPsiAp`,
`ExplicitPsiSubTheta`, `MertensAbelBridge`) in `PrimeInputs`.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

private lemma progressionLiouvilleMean_one_zero_eq (s : ℕ) (X : ℝ) :
    progressionLiouvilleMean (2 ^ s) 1 0 X =
      (Finset.sum (Finset.Icc 1 ⌊X⌋₊) (fun n : ℕ =>
        ((ArithmeticFunction.liouville n : ℤ) : ℂ) *
        ((ArithmeticFunction.liouville (n + 2 ^ s) : ℤ) : ℂ))) / (X : ℂ) := by
  unfold progressionLiouvilleMean positivePrefix
  congr 1
  simp only [Nat.cast_zero, progressionSequence_mod_one]
  have hshift := sum_Icc_shift (fun n => liouville n * liouville (n + 2 ^ s)) 0 ⌊X⌋₊
  simp only [Nat.zero_add] at hshift
  rw [← hshift]
  apply sum_congr rfl
  intro n _
  rfl

private theorem strided_fixed_scale (hP : ModFiveThetaInput)
    (hBr : BravermanDepth22Input) (hM : PrimeReciprocalInput)
    (hExpAll : ∀ (A : ℕ), 1000 ≤ A → ∃ C_exp L₀ : ℝ, 0 < C_exp ∧ 100 ≤ L₀ ∧
      StridedExpHypothesis A C_exp L₀) :
    ∃ (A : ℕ) (W C : ℝ), 1000 ≤ A ∧ 10 ≤ W ∧ 0 < C ∧
      ∀ᶠ L : ℝ in atTop,
        ∀ X : ℝ, L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) → Real.exp (L ^ A) ≤ X →
        ∀ s : ℕ, ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
          ‖progressionLiouvilleMean (2 ^ s) 1 0 X‖ ≤
            C * Real.exp (-(primeSupplyCount W L : ℝ)) := by
  obtain ⟨As, W, hAs, hW, hs⟩ :=
    hP.eventually_strided_retained_weighted_saving hBr
  obtain ⟨Ad, hAd, hd⟩ := hBr.eventually_strided_shifted_source_deletion_uniform hP
  let A := As + Ad
  have hA : 1000 ≤ A := by dsimp only [A]; omega
  have hWone : 1 ≤ W := by linarith
  obtain ⟨C_exp, L₀, hCexp, hL₀, hExp⟩ := hExpAll A hA
  obtain ⟨Cd, hCd, hd⟩ := hd W 3 hW (by norm_num)
  obtain ⟨Cc, hCc, hc⟩ :=
    strided_centering_assembly hP hM A hA W hWone C_exp L₀ hCexp hL₀ hExp
  let Cs : ℝ := 1212 * Real.exp 1 + 606
  refine ⟨A, W, Cs + 4 * Cd + 2 * Cc + 19, hA, hW, by dsimp only [Cs]; positivity, ?_⟩
  let E : Finset ℕ := {2}
  filter_upwards [hs, hd, hc,
    hP.eventually_canonical_retained_mass E W hWone,
    eventually_quantitative_final_windows W (by linarith),
    eventually_rare_error_saving W hWone,
    eventually_ge_atTop (101 : ℝ)] with L hs hd hc hm hw hr hlarge
  intro X hLeq hX s hsX
  have hL : 1 ≤ L := by linarith
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Q := paddingPrimeSupply E L
  let S := paddingTiltNormalizer Q
  let V := ∏ i, primeHarmonicMass (P i)
  let M := S * V
  let S₀ := totalPaddingBinMass (primeTupleDivisors P) Q L η
  let bins := paddingBinIndices L η
  let eligible := numericalBinEligible L η
  let T := fun j : ℤ => X * Real.exp ((j : ℝ) * η)
  let N := fun j : ℤ => ⌊T j⌋₊
  let v := fun j : ℤ => (N j : ℂ) / (T j : ℂ)
  let raw := ∑ j ∈ bins, v j * canonicalUncutPrefix (2 ^ s) 1 0 E W L (eligible j) (N j)
  let retained := ∑ j ∈ bins,
    v j * canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL hWone
      (dyadicExcluded_dvd s) (N j)
  let cost := fun site => canonicalShiftedSourceDeletion (2 ^ s) E W L η (Real.exp (4 * J))
    hL hWone (dyadicExcluded_dvd s) bins (fun d => Real.log d) eligible site (fun _ => 1) N
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hLA : 2 ≤ L ^ A := by
    have hpow := le_self_pow₀ hL (show A ≠ 0 by omega)
    linarith
  have hX2 : 2 ≤ X := by
    have he2 : (2 : ℝ) ≤ Real.exp (L ^ A) := by
      linarith [Real.add_one_le_exp (L ^ A)]
    exact he2.trans hX
  have hwindow := hw.2.2.2.2 A hA X hX
  have hN (A' : ℕ) (hA' : A' ≤ A) (j : ℤ) (hj : j ∈ bins) :
      Real.exp (L ^ A' / 2) ≤ (N j : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL hA') (by norm_num))).trans (hwindow.2 j hj)
  have hNX (j : ℤ) (hj : j ∈ bins) : X / 2 ≤ (N j : ℝ) := by
    have hTj : X ≤ T j := bin_cutoff_ge L η X hη hXpos.le j hj
    have hlt := Nat.lt_floor_add_one (T j)
    dsimp only [N]
    linarith
  have hv : ∀ j ∈ bins, ‖v j‖ ≤ 1 := by
    intro j _
    exact floor_cutoff_weight_norm_le (T j) (mul_pos hXpos (Real.exp_pos _))
  have he : ∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q := by
    intro j hj d q hdq
    exact numericalBinEligible_pair L η hη j hj d q hdq
  have hb : ∀ j ∈ bins, ∀ d q, eligible j d q →
      actualPaddingBin η (Real.log d) j q := by
    intro j _ d q hdq
    exact numericalBinEligible_bin L η j d q hdq
  have hbins : (bins.card : ℝ) ≤ Real.exp (3 * Real.log L) :=
    paddingBinIndices_card_polynomial L W hlarge hWone
  have hm' := hm hL η hη
  have hV : 1 ≤ V := (one_le_pow₀ hWone).trans hm'.1
  have hM : 0 < M := mul_pos (paddingTiltNormalizer_pos Q) (by linarith)
  have hmass : M / 2 ≤ S₀ := hm'.2
  have hS₀ : 0 < S₀ := (half_pos hM).trans_le hmass
  have hret : ‖retained‖ / S₀ ≤ Cs * η :=
    hs hL s X hXpos hsX eligible he N v (hN As (by dsimp only [A]; omega)) hNX hv
  have hdelete : ‖raw - retained‖ ≤ cost (fun _ _ _ => 0) +
      cost (fun _ d q => (2 ^ s * q * d : ℕ)) :=
    canonical_weighted_correlation_deletion (2 ^ s) 1 0 E W L η hL hWone
      (dyadicExcluded_dvd s) bins (fun d => Real.log d) eligible N v hb hv
  have hd' (site : ℤ → ℕ → ℕ → ℤ) : cost site / M ≤ (Cd + 4) * η := by
    have hx := hd s hL η (Real.exp (4 * J)) hη hηone (Real.exp_pos _) bins
      (fun d => Real.log d) eligible hbins he hb site (fun _ => 1) N
      (hN Ad (by dsimp only [A]; omega))
    exact hx.trans (quantitative_deletion_small L W Cd J hL hWone hCd.le
      (primeSupplyCount_final_budget L W hL hWone) hr)
  have hdel : ‖raw - retained‖ ≤ 2 * M * ((Cd + 4) * η) := by
    have h₁ := (div_le_iff₀ hM).mp (hd' (fun _ _ _ => 0))
    have h₂ := (div_le_iff₀ hM).mp (hd' (fun _ d q => (2 ^ s * q * d : ℕ)))
    nlinarith
  have hcenter : ‖raw - (S₀ : ℂ) * progressionLiouvilleMean (2 ^ s) 1 0 X‖ ≤
      Cc * η * M + S₀ * (2 * η + 1 / X) := by
    have hx := hc hL X hLeq hX η hη hw.2.2.2.1 s hsX
    change ‖raw - (S₀ : ℂ) * progressionLiouvilleMean (2 ^ s) 1 0 X‖ ≤ _ at hx
    have hsmall := (quantitative_small_terms L W J hL hWone
      (primeSupplyCount_final_budget L W hL hWone)).1
    have hinv : η⁻¹ = Real.exp (J : ℝ) := by
      dsimp only [η]
      rw [Real.exp_neg, inv_inv]
    rw [← hinv] at hsmall
    have hcsmall := mul_le_mul_of_nonneg_left hsmall hCc.le
    have hcsmall' := mul_le_mul_of_nonneg_right hcsmall hM.le
    dsimp only [M] at hcsmall'
    nlinarith
  exact correlation_normalized_bound raw retained (progressionLiouvilleMean (2 ^ s) 1 0 X)
    S₀ M η Cs Cd Cc (1 / X) hS₀ hM.le hη.le (by dsimp only [Cs]; positivity)
    hCd.le hCc.le hmass (reciprocal_cutoff_saving L W X A hL hWone (by omega) hX)
    hret hdel hcenter

end TwoPointCorrelations
end DyadicChowlaOai007

theorem Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge :
  ((∀ (A : ℕ), 1000 ≤ A → ∃ C_exp L₀ : ℝ, 0 < C_exp ∧ 100 ≤ L₀ ∧
    ∀ (X L Y : ℝ) (D s : ℕ), L₀ ≤ L → L = (Real.log X) ^ ((1 : ℝ) / (A : ℝ)) →
      Real.exp (L ^ A) ≤ X → X / 2 ≤ Y → Y ≤ X * Real.exp (200 * L) →
      Real.exp (L ^ ((199 : ℝ) / 200)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2 * L) →
      ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) → ∀ (θ : ℝ),
      Finset.sum (Finset.Icc 1 ⌊Y⌋₊) (fun v : ℕ =>
        ‖Finset.sum (Finset.Icc 1 D) (fun m : ℕ =>
          ((ArithmeticFunction.liouville (v + 2 ^ s * m) : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * θ * (m : ℝ) : ℝ) : ℂ) * Complex.I))‖) ≤
        C_exp * Y * (D : ℝ) * L ^ (-((31 : ℝ) / 100))) →
    ∃ A : ℕ, 1000 ≤ A ∧ ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧
      ∀ (X : ℝ), X₀ ≤ X → ∀ (s : ℕ),
        ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * (Real.log X) ^ ((1 : ℝ) / (A : ℝ))) →
        ‖(Finset.sum (Finset.Icc 1 ⌊X⌋₊) (fun n : ℕ =>
          ((ArithmeticFunction.liouville n : ℤ) : ℂ) *
          ((ArithmeticFunction.liouville (n + 2 ^ s) : ℤ) : ℂ))) / (X : ℂ)‖ ≤
          C * (Real.log X) ^ (-c)) := by
  intro hExpAll
  obtain ⟨A, W, C_raw, hA, hW, hCraw, hfixed⟩ :=
    DyadicChowlaOai007.TwoPointCorrelations.strided_fixed_scale
      DyadicChowlaOai007.TwoPointCorrelations.modFiveThetaInput_grh
      DyadicChowlaOai007.TwoPointCorrelations.bravermanDepth22Input
      DyadicChowlaOai007.TwoPointCorrelations.primeReciprocalInput_grh
      hExpAll
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp hfixed
  have hApos : 0 < A := by omega
  have hWpos : 0 < W := by linarith
  have htend := (DyadicChowlaOai007.TwoPointCorrelations.final_log_scale_tendsto A hApos).eventually
    (Filter.eventually_ge_atTop L₁)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp htend
  let c : ℝ := 1 / (1200 * W * (A : ℝ))
  let C : ℝ := C_raw * Real.exp 1
  let X₀ : ℝ := max 3 (max (Real.exp 1) X₁)
  refine ⟨A, hA, c, C, X₀, by dsimp only [c]; positivity, by dsimp only [C]; positivity,
    le_max_left _ _, ?_⟩
  intro X hX s hsX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hXe : Real.exp 1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXX₁ : X₁ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  let L : ℝ := (Real.log X) ^ ((1 : ℝ) / (A : ℝ))
  have hLge : L₁ ≤ L := hX₁ X hXX₁
  have hXexp : Real.exp (L ^ A) ≤ X :=
    le_of_eq (DyadicChowlaOai007.TwoPointCorrelations.final_log_scale_exact X A (by linarith) (by omega))
  have hbound := hL₁ L hLge X rfl hXexp s hsX
  rw [DyadicChowlaOai007.TwoPointCorrelations.progressionLiouvilleMean_one_zero_eq] at hbound
  have hsav := DyadicChowlaOai007.TwoPointCorrelations.primeSupplyCount_log_saving
    X W A hXe hWpos hApos
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hneg : Real.exp 1 / (Real.log X) ^ c = Real.exp 1 * (Real.log X) ^ (-c) := by
    rw [Real.rpow_neg hlog_nn, div_eq_mul_inv]
  have hsav' : Real.exp (-(DyadicChowlaOai007.TwoPointCorrelations.primeSupplyCount W L : ℝ)) ≤
      Real.exp 1 * (Real.log X) ^ (-c) := by
    simpa only [L, c, hneg] using hsav
  apply hbound.trans
  calc
    C_raw * Real.exp (-(DyadicChowlaOai007.TwoPointCorrelations.primeSupplyCount W L : ℝ)) ≤
        C_raw * (Real.exp 1 * (Real.log X) ^ (-c)) :=
      mul_le_mul_of_nonneg_left hsav' hCraw.le
    _ = C * (Real.log X) ^ (-c) := by dsimp only [C]; ring
