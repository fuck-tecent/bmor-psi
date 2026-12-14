import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack50

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 54 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/ExcCoercive.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set
open scoped ComplexConjugate
open Erdos287.BesselTransform (LogTest)
open Erdos287.MaassPoincare (surfaceSpectralMeasure surfaceSpectralProjection)
open Erdos287.SpectralProbe (bandCoefficientVector scaledProbe)

lemma exc_cpa_smul (c : ℂ) (g : ℝ → ℂ) (k : ℝ → ℝ) :
    Erdos287.SpectralProbe.complexProbeAverage (fun s => c * g s) k =
      c * Erdos287.SpectralProbe.complexProbeAverage g k := by
  unfold Erdos287.SpectralProbe.complexProbeAverage
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [Complex.real_smul]
  ring

lemma exc_profile {K : Type*} [TopologicalSpace K] [CompactSpace K] (p : C(K, ℝ)) {r : K}
    (hr : p r ≤ 1 / 4) {u : ℝ} (hu : 0 < u) :
    Erdos287.KuznetsovRadial.nAtiveProbeProfile p (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s) r =
      ((3 / 5 : ℝ) : ℂ) * (Erdos287.SpectralProbe.besselAverage (Real.sqrt (1 / 4 - p r)) u : ℂ) := by
  have hcut : ∀ s, scaledProbe u s ≠ 0 → u ≤ s ∧ s ≤ 2 * u :=
    fun s hs => Erdos287.SpectralProbe.scaledProbe_support hu hs
  have hcut' : ∀ s, ((3 / 5 : ℝ) : ℂ) * scaledProbe u s ≠ 0 → u ≤ s ∧ s ≤ 2 * u :=
    fun s hs => hcut s (right_ne_zero_of_mul hs)
  have hc : Continuous (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s) :=
    continuous_const.mul (Erdos287.SpectralProbe.scaledProbe_continuous u)
  rw [Erdos287.KuznetsovRadial.nAtiveProbeProfile_apply p hc hu hcut' r,
    exc_cpa_smul, ← Erdos287.KuznetsovRadial.nAtiveProbeProfile_apply p
      (Erdos287.SpectralProbe.scaledProbe_continuous u) hu hcut r,
    Erdos287.SpectralProbe.nAtiveProbeProfile_exceptional p hr hu]

lemma exc_weight_le {X u θ : ℝ} (hX : 1 ≤ X) (hu : 0 < u) (hu' : u ≤ 1 / 100) (hXu : X ≤ 1 / u)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 4) :
    X ^ (2 * θ) ≤ 62500 * (25 / 9) *
      ‖((3 / 5 : ℝ) : ℂ) * (Erdos287.SpectralProbe.besselAverage θ u : ℂ)‖ ^ 2 := by
  have hb := Erdos287.ClassicalDI.Bessel.besselAverage_lower hθ0 hθ1 hu hu'
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hpow : X ^ θ ≤ u ^ (-θ) := by
    have h1 := Real.rpow_le_rpow hX0 hXu hθ0
    rwa [one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h1
  have hm : X ^ θ ≤ 250 * Erdos287.SpectralProbe.besselAverage θ u := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 250)).mp hb
    linarith
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hm 2
  have heq : X ^ (2 * θ) = (X ^ θ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hX0]
    congr 1
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), mul_pow, sq_abs]
  nlinarith [hs]

set_option maxHeartbeats 800000 in
lemma exc_main {R : ℕ} (hR : 0 < R) (n : ℤ) (U : ℕ) {X u : ℝ} (hX : 1 ≤ X)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hXu : X ≤ 1 / u)
    (hP : (0 : ℝ) < n.natAbs) (hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0)
    (hnP : ∀ m ∈ ({n} : Finset ℤ), (m.natAbs : ℝ) ≤ 2 * n.natAbs)
    (hψc : Continuous (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s))
    (hψcut : ∀ y, ((3 / 5 : ℝ) : ℂ) * scaledProbe u y ≠ 0 → u ≤ y ∧ y ≤ 2 * u) :
    (∫ r in excBand, excW X r
      ∂surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0)) ≤
      62500 * (25 / 9) * ‖Erdos287.PoincareBound.scaledCombinationL2 hR {n} FI.one
        (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s) hψc hu hP hψcut hn0 hnP‖ ^ 2 := by
  have hB : MeasurableSet excBand := measurableSet_Icc
  rcases Nat.eq_zero_or_pos U with hU | hU
  · subst hU
    rw [← jside_band_restrict hR ((0 : ℕ) : ℝ), Measure.restrict_restrict hB]
    have hempty : excBand ∩ Icc (0 : ℝ) ((0 : ℕ) : ℝ) = ∅ := by
      ext r
      simp only [excBand, mem_inter_iff, mem_Icc, Nat.cast_zero, mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.1, h.2.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hT : (1 / 4 : ℝ) ≤ (U : ℝ) := by
    have : (1 : ℝ) ≤ U := by exact_mod_cast hU
    linarith
  have hBT : excBand ⊆ Icc 0 (U : ℝ) := fun r hr => ⟨by linarith [hr.1], hr.2.trans hT⟩
  let M := Erdos287.KuznetsovRadial.bandLaplacian hR (U : ℝ)
  let hM := Erdos287.KuznetsovRadial.bandLaplacian_isSelfAdjoint hR (U : ℝ)
  let v0 := bandCoefficientVector hR (U : ℝ) {n} FI.one hn0
  let v := surfaceSpectralProjection hR excBand hB v0
  let A := Erdos287.KuznetsovRadial.nAtiveProbeProfile (Erdos287.KuznetsovRadial.operatorCoordinate M)
    (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s)
  have hK : CompactSpace (spectrum ℝ M) := isCompact_iff_compactSpace.mp (spectrum.isCompact (𝕜 := ℝ) M)
  have hX0 : X ≠ 0 := by linarith
  have hwc : Continuous (fun r : ℝ => excW X r) :=
    (Real.continuous_const_rpow hX0).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  let w : C(spectrum ℝ M, ℝ) := ⟨fun r => excW X r.val, hwc.comp continuous_subtype_val⟩
  have he : (∫ r, w r ∂Erdos287.SpectralResolution.scalarMeasure M hM v) =
      ∫ r in excBand, excW X r ∂surfaceSpectralMeasure hR v0 :=
    Erdos287.SpectralProbe.integral_band_scalarMeasure_projection hR (U : ℝ) hM excBand hB hBT v0
      (fun r => excW X r) hwc.stronglyMeasurable
  have hmem := Erdos287.SpectralProbe.bandScalarMeasure_fixed_projection_ae hR (U : ℝ) hM v
    (Erdos287.SpectralProbe.surfaceSubband_fixed_band hR (U : ℝ) excBand hB hBT _) excBand hB
      (Erdos287.SpectralProbe.surfaceSpectralProjection_idempotent hR excBand hB _)
  have hcoercive : (∫ r, w r ∂Erdos287.SpectralResolution.scalarMeasure M hM v) ≤
      62500 * (25 / 9) * ‖Erdos287.SpectralResolution.complexContinuousCalculus M hM A v‖ ^ 2 := by
    rw [← Erdos287.SpectralResolution.spectrumComplexBorelCalculus_continuous]
    apply Erdos287.SpectralResolution.spectrumComplexBorelCalculus_weighted_bound M hM (@Erdos287.SpectralResolution.ComplexBoundedBorelFunction.ofContinuous _ _ hK _ _ A)
      (@Erdos287.SpectralResolution.BoundedBorelFunction.ofContinuous _ _ hK _ _ w)
    filter_upwards [hmem] with r hr
    have hpar := Erdos287.ClassicalDI.Selberg.exceptionalSpectralBand_parameter hr
    have hA : A r = ((3 / 5 : ℝ) : ℂ) *
        (Erdos287.SpectralProbe.besselAverage (Real.sqrt (1 / 4 - r.val)) u : ℂ) :=
      exc_profile (Erdos287.KuznetsovRadial.operatorCoordinate M) hr.2 hu
    change excW X r.val ≤ 62500 * (25 / 9) * ‖A r‖ ^ 2
    rw [hA]
    exact exc_weight_le hX hu hu' hXu hpar.1 hpar.2
  have hprobe : Erdos287.SpectralResolution.complexContinuousCalculus M hM A v =
      surfaceSpectralProjection hR excBand hB
        (Erdos287.PoincareBound.scaledCombinationL2 hR {n} FI.one
          (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe u s) hψc hu hP hψcut hn0 hnP) :=
    Erdos287.SpectralProbe.subband_project_scaledCombination_eq_nAtive_calculus hR (U : ℝ) excBand hB hBT
      {n} FI.one _ hψc hP hu hψcut hn0 hnP
  calc
    _ = ∫ r, w r ∂Erdos287.SpectralResolution.scalarMeasure M hM v := he.symm
    _ ≤ _ := hcoercive
    _ ≤ _ := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (Erdos287.SpectralProbe.surfaceSpectralProjection_norm_le hR _ _ _) 2) (by norm_num)

theorem b_excCoercive : ExcCoercive repoSpecData := by
  refine ⟨62500 * (25 / 9), by norm_num, ?_⟩
  intro R n U X hR hn hX
  have hmax : (100 : ℝ) ≤ max 100 X := le_max_left _ _
  have hu : 0 < 1 / max 100 X := by positivity
  have hu' : 1 / max 100 X ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hmax
  have hXu : X ≤ 1 / (1 / max 100 X) := by rw [one_div_one_div]; exact le_max_right _ _
  have hψc : Continuous (fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe (1 / max 100 X) s) :=
    continuous_const.mul (Erdos287.SpectralProbe.scaledProbe_continuous _)
  have hψcut : ∀ y, ((3 / 5 : ℝ) : ℂ) * scaledProbe (1 / max 100 X) y ≠ 0 →
      1 / max 100 X ≤ y ∧ y ≤ 2 * (1 / max 100 X) :=
    fun y hy => Erdos287.SpectralProbe.scaledProbe_support hu (right_ne_zero_of_mul hy)
  refine ⟨fun s => ((3 / 5 : ℝ) : ℂ) * scaledProbe (1 / max 100 X) s, isProbe_scaledProbe hu, ?_⟩
  have hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hnP : ∀ m ∈ ({n} : Finset ℤ), (m.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith
  have hμ : repoSpecData.μ R n U =
      surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0) := by
    show FI.repoMu R {n} FI.one (U : ℝ) = _
    unfold FI.repoMu
    rw [dite_eq_left_of_eq_true (eq_true ⟨hR, hn0⟩)]
  rw [hμ]
  have h1 := exc_main hR n U hX hu hu' hXu hP hn0 hnP hψc hψcut
  have h2 := scaledSingle_norm_sq_eq_norm_gramM hR n hn hu hP _ hψc hψcut hn0 hnP
  exact h1.trans_eq (congrArg (fun t => 62500 * (25 / 9) * t) h2)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/PetDiag.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

open scoped ComplexConjugate

lemma pd_besselJ_le_one (n : ℕ) (x : ℝ) : ‖Complex.besselJ (n : ℂ) (x : ℂ)‖ ≤ 1 := by
  have h := BlueMod.FI.PLBessel.besselJ_int_eq_integral (n : ℤ) (x : ℂ)
  rw [Int.cast_natCast] at h
  have h2 : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hpi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [h, norm_mul, h2]
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_) (by positivity)) ?_
  · intro θ _
    rw [show Complex.I * ((x : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * (θ : ℂ)) =
        ((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [hpi, one_mul, inv_mul_cancel₀ (by positivity)]

noncomputable def pdCb : ℝ := 2 * Real.pi * Real.exp (2 * Real.pi + 4 * Real.pi ^ 2)

lemma one_le_pdCb : 1 ≤ pdCb := by
  unfold pdCb
  have h1 : 1 ≤ Real.exp (2 * Real.pi + 4 * Real.pi ^ 2) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith

lemma pd_besselJ_min {ν : ℕ} (hν : 1 ≤ ν) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ‖Complex.besselJ (ν : ℂ) ((4 * Real.pi * m / c : ℝ) : ℂ)‖ ≤ pdCb * min 1 (m / c) := by
  rcases le_or_gt 1 (m / c) with h | h
  · rw [min_eq_left h, mul_one]
    exact (pd_besselJ_le_one ν _).trans one_le_pdCb
  · rw [min_eq_right h.le]
    have hb := BlueMod.FI.PLBessel.norm_besselJ_natCast_le ν ((4 * Real.pi * m / c : ℝ) : ℂ)
    have hmc : 0 < m / c := div_pos hm hc
    have hz : ‖((4 * Real.pi * m / c : ℝ) : ℂ)‖ / 2 = 2 * Real.pi * (m / c) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
    rw [hz] at hb
    set a : ℝ := 2 * Real.pi * (m / c) with ha
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 2 * Real.pi := by
      rw [ha]; have := Real.pi_pos; nlinarith
    have hfac : a ^ ν / (ν.factorial : ℝ) ≤ a * Real.exp a := by
      obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
      have h1 := Real.pow_div_factorial_le_exp (x := a) ha0 k
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hk : (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * k.factorial := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith
        nlinarith
      calc a ^ k * a / (((k + 1 : ℕ) : ℝ) * k.factorial) ≤ a ^ k * a / k.factorial :=
            div_le_div_of_nonneg_left (by positivity) hkf hk
        _ = a * (a ^ k / k.factorial) := by ring
        _ ≤ a * Real.exp a := mul_le_mul_of_nonneg_left h1 ha0
    have hexp : Real.exp (a ^ 2 / ((ν : ℝ) + 1)) ≤ Real.exp (4 * Real.pi ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h4 : a ^ 2 ≤ 4 * Real.pi ^ 2 := by nlinarith
      have hν1 : (1 : ℝ) ≤ (ν : ℝ) + 1 := by have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν; linarith
      calc a ^ 2 / ((ν : ℝ) + 1) ≤ a ^ 2 := div_le_self (by positivity) hν1
        _ ≤ _ := h4
    calc _ ≤ a ^ ν / (ν.factorial : ℝ) * Real.exp (a ^ 2 / ((ν : ℝ) + 1)) := hb
      _ ≤ (a * Real.exp (2 * Real.pi)) * Real.exp (4 * Real.pi ^ 2) := by
          apply mul_le_mul (hfac.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha1) ha0))
            hexp (by positivity) (by positivity)
      _ = pdCb * (m / c) := by rw [ha, pdCb, Real.exp_add]; ring

lemma pd_traceKernel_le {w : ℕ} (hw : 1 ≤ w) {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ‖Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m c‖ ≤
      2 * Real.pi / c * (pdCb * min 1 (m / c)) := by
  unfold Erdos287.HolomorphicPoincare.traceKernel
  have hs : Real.sqrt (m * m) = m := Real.sqrt_mul_self hm.le
  rw [hs, div_self hm.ne']
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  simp only [Complex.ofReal_one, norm_one, one_pow, mul_one, norm_neg, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pd_besselJ_min (by omega) hm hc

theorem pet_upper : ∃ K : ℝ, 0 < K ∧ ∀ (R m w : ℕ) (B : ℝ), 0 < R → 0 < m → 1 ≤ w →
    (∀ L : ℕ, petSumL R m L ≤ B) → specPet R m w ≤ K * (1 + B) := by
  have hCb := one_le_pdCb
  refine ⟨1 + 2 * Real.pi * pdCb, by positivity, ?_⟩
  intro R m w B hR hm hw hB
  have : NeZero R := ⟨hR.ne'⟩
  have hB0 : 0 ≤ B := by simpa [petSumL] using hB 0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set F : ℕ → ℝ := fun i => if R ∣ i + 1 then
      ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) *
        min 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ)) else 0 with hF
  have hF0 : ∀ i, 0 ≤ F i := by
    intro i; simp only [hF]; split_ifs
    · exact mul_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
        (le_min zero_le_one (by positivity))
    · exact le_rfl
  have hFsum : ∀ L, ∑ i ∈ Finset.range L, F i ≤ B := hB
  have hFs : Summable F := summable_of_sum_range_le hF0 hFsum
  have hFt : ∑' i, F i ≤ B := Real.tsum_le_of_sum_range_le hF0 hFsum
  set C : ℝ := 2 * Real.pi * pdCb with hC
  have hC0 : 0 ≤ C := by positivity
  have htr := Erdos287.HolomorphicPoincare.holomorphic_petersson_spectral_trace (N := R) hw hm hm

  set e : Erdos287.MaassPoincare.Modulus R → ℕ := fun q => q.val - 1 with he
  have he_inj : Function.Injective e := by
    rintro ⟨q, hq0, hq⟩ ⟨q', hq0', hq'⟩ h
    simp only [he] at h
    exact Subtype.ext (by simp only; omega)
  have hkt : ∀ q : Erdos287.MaassPoincare.Modulus R,
      ‖Erdos287.MaassPoincare.kloostermanSum q.val m m *
        Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m q.val‖ ≤ C * F (e q) := by
    rintro ⟨q, hq0, hRq⟩
    obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
    have hei : e ⟨i + 1, hq0, hRq⟩ = i := by simp [he]
    rw [hei]
    simp only [hF, if_pos hRq]
    have hK : Erdos287.MaassPoincare.kloostermanSum (i + 1) (m : ℤ) (m : ℤ) =
        S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1)) := by
      simp [Erdos287.MaassPoincare.kloostermanSum, S]
    have hc : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hk := pd_traceKernel_le hw hmR hc
    change ‖Erdos287.MaassPoincare.kloostermanSum (i + 1) (m : ℤ) (m : ℤ) *
        Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m ((i + 1 : ℕ) : ℝ)‖ ≤ _
    rw [hK, norm_mul]
    calc _ ≤ ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ *
          (2 * Real.pi / ((i + 1 : ℕ) : ℝ) * (pdCb * min 1 ((m : ℝ) / ((i + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = _ := by rw [hC]; ring
  have hCF : Summable (fun i => C * F i) := hFs.mul_left C
  have hsn : Summable (fun q : Erdos287.MaassPoincare.Modulus R =>
      ‖Erdos287.MaassPoincare.kloostermanSum q.val m m *
        Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m q.val‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hkt (hCF.comp_injective he_inj)
  have hT : ‖∑' q : Erdos287.MaassPoincare.Modulus R,
      Erdos287.MaassPoincare.kloostermanSum q.val m m *
        Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m q.val‖ ≤ C * B := by
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine (Summable.tsum_le_tsum_of_inj e he_inj
      (fun c _ => mul_nonneg hC0 (hF0 c)) hkt hsn hCF).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hFt hC0

  have hpet : specPet R m w = ((if m = m then (1 : ℂ) else 0) +
      ∑' q : Erdos287.MaassPoincare.Modulus R, Erdos287.MaassPoincare.kloostermanSum q.val m m *
        Erdos287.HolomorphicPoincare.traceKernel (2 * w) m m q.val).re := by
    rw [← (Complex.hasSum_re htr).tsum_eq]
    unfold specPet
    rw [dif_pos hR]
    congr 1
    funext i
    rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rfl
  rw [hpet, if_pos rfl]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  have := mul_nonneg hC0 hB0
  nlinarith

theorem b_petDiag : PeterssonDiag repoSpecData := by
  obtain ⟨K, hK, h⟩ := pet_upper
  exact ⟨K, hK, fun R m w B hR hm hw hB => ⟨specPet_nonneg R m w, h R m w B hR hm hw hB⟩⟩

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/GramBound.lean (this project)
section
namespace BlueMod.Exc

theorem weil_count (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m L : ℕ), 0 < R → 0 < m →
    ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
        ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) ≤
      K * ((R : ℝ) * m * (L + 1)) ^ δ * Real.sqrt (gR R m * L) / R :=
  weil_count' δ hδ

theorem gramM_bound_wide (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (u : ℝ) (ψ : ℝ → ℂ),
    0 < R → 0 < m → 1 ≤ u → IsProbe u ψ →
    ‖GramM R m u ψ‖ ≤ K * ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) := by
  obtain ⟨K2, hK2, hW⟩ := weil_count' (δ / 2) (by positivity)
  refine ⟨Real.log 2 + 2 * K2 * (2 : ℝ) ^ (δ / 2), by positivity, ?_⟩
  intro R m u ψ hR hm hu1 hψ
  have hu : 0 < u := lt_of_lt_of_le one_pos hu1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set L : ℕ := ⌊(m : ℝ) / u⌋₊ with hLdef
  have hL : (L : ℝ) ≤ m := by
    rw [hLdef]
    refine (Nat.floor_le (by positivity)).trans ?_
    exact div_le_self (by positivity) hu1
  set Sg : ℝ := ∑ i ∈ Finset.range L, (if R ∣ i + 1 then
      ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0) with hSg
  have hsum : ‖∑ i ∈ Finset.range L, (if R ∣ i + 1 then
      (starRingEnd ℂ) (S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))) *
        (((1 : ℝ) / ((i+1 : ℕ) : ℝ) : ℝ) : ℂ) * geoProfile ψ ψ 1 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ))
      else 0)‖ ≤ 2 * Sg := by
    refine (norm_sum_le _ _).trans ?_
    rw [hSg, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => LeafGramAux.gram_term_le hu hψ R m i)
  have hlog : ‖(logMass ψ : ℂ)‖ ≤ Real.log 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (LeafGramAux.logMass_nonneg ψ)]
    exact LeafGramAux.logMass_le hu hψ
  have hGram : ‖GramM R m u ψ‖ ≤ Real.log 2 + 2 * Sg := by
    unfold GramM
    exact (norm_add_le _ _).trans (add_le_add hlog hsum)
  have hW' : Sg ≤ K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * Real.sqrt (gR R m * L) / R :=
    hW R m L hR hm
  set P : ℝ := ((R : ℝ) * m) ^ δ with hP
  set Q : ℝ := Real.sqrt (gR R m * m) / R with hQ
  have hRm1 : (1 : ℝ) ≤ R * m := one_le_mul_of_one_le_of_one_le hR1 hm1
  have hP1 : 1 ≤ P := Real.one_le_rpow hRm1 hδ.le
  have hQ0 : 0 ≤ Q := by positivity
  have hX : ((R : ℝ) * m * (L + 1)) ^ (δ / 2) ≤ (2 : ℝ) ^ (δ / 2) * P := by
    have hbase : (R : ℝ) * m * (L + 1) ≤ 2 * ((R : ℝ) * m) ^ 2 := by
      have h1 : (L : ℝ) + 1 ≤ 2 * m := by linarith
      have hRm : 0 ≤ (R : ℝ) * m := by positivity
      calc (R : ℝ) * m * (L + 1) ≤ (R : ℝ) * m * (2 * m) := mul_le_mul_of_nonneg_left h1 hRm
        _ = 2 * (R * m) * m * 1 := by ring
        _ ≤ 2 * (R * m) * m * R := by apply mul_le_mul_of_nonneg_left hR1; positivity
        _ = 2 * ((R : ℝ) * m) ^ 2 := by ring
    calc ((R : ℝ) * m * (L + 1)) ^ (δ / 2) ≤ (2 * ((R : ℝ) * m) ^ 2) ^ (δ / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (2 : ℝ) ^ (δ / 2) * P := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hP,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [show ((2 : ℕ) : ℝ) * (δ / 2) = δ by push_cast; ring]
  have hY : Real.sqrt (gR R m * L) / R ≤ Q := by
    rw [hQ]
    apply div_le_div_of_nonneg_right _ hR0.le
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL hg0)
  have hW'' : Sg ≤ K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q := by
    calc Sg ≤ K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * Real.sqrt (gR R m * L) / R := hW'
      _ = K2 * ((R : ℝ) * m * (L + 1)) ^ (δ / 2) * (Real.sqrt (gR R m * L) / R) := by ring
      _ ≤ K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hX hK2.le) hY (by positivity) (by positivity)
  have h2d : 0 < (2 : ℝ) ^ (δ / 2) := by positivity
  have hlog0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc ‖GramM R m u ψ‖ ≤ Real.log 2 + 2 * Sg := hGram
    _ ≤ Real.log 2 + 2 * (K2 * ((2 : ℝ) ^ (δ / 2) * P) * Q) := by linarith
    _ ≤ (Real.log 2 + 2 * K2 * (2 : ℝ) ^ (δ / 2)) * P * (1 + Q) := by
        have hA : Real.log 2 ≤ Real.log 2 * P * (1 + Q) := by
          have : 1 ≤ P * (1 + Q) := by nlinarith
          nlinarith
        have hB : 0 ≤ 2 * K2 * (2 : ℝ) ^ (δ / 2) * P := by positivity
        nlinarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/LeafPet.lean (this project)
section
namespace BlueMod.Exc

namespace LeafPet

lemma min_le_dyadic (m : ℕ) (q : ℕ) (hq : 0 < q) :
    ∀ N : ℕ, q ≤ 4 ^ N * m →
      min 1 ((m : ℝ) / q) ≤ 4 * ∑ k ∈ Finset.range (N + 1),
        (1/4 : ℝ) ^ k * (if q ≤ 4 ^ k * m then 1 else 0) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hnn : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, (1/4 : ℝ) ^ k * (if q ≤ 4 ^ k * m then 1 else 0) := by
    intro n
    apply Finset.sum_nonneg
    intro k _
    split_ifs <;> positivity
  intro N
  induction N with
  | zero =>
    intro h
    simp only [pow_zero, one_mul] at h
    simp [h]
  | succ N ih =>
    intro h
    rw [Finset.sum_range_succ]
    by_cases h' : q ≤ 4 ^ N * m
    · have h1 := ih h'
      have h2 : 0 ≤ (1/4 : ℝ) ^ (N + 1) * (if q ≤ 4 ^ (N + 1) * m then 1 else 0) := by
        simp only [h, ↓reduceIte, mul_one]; positivity
      linarith
    · push Not at h'
      have h2 : (1/4 : ℝ) ^ (N + 1) * (if q ≤ 4 ^ (N + 1) * m then 1 else 0) = (1/4 : ℝ) ^ (N + 1) := by
        simp [h]
      rw [h2]
      have h3 := hnn (N + 1)
      have h4 : (m : ℝ) / q ≤ 4 * (1/4 : ℝ) ^ (N + 1) := by
        have hlt : ((4 ^ N * m : ℕ) : ℝ) < q := by exact_mod_cast h'
        push_cast at hlt
        have h4N : (0 : ℝ) < 4 ^ N := by positivity
        rw [div_le_iff₀ hq0]
        have : 4 * (1/4 : ℝ) ^ (N + 1) * 4 ^ N = 1 := by
          calc 4 * (1/4 : ℝ) ^ (N + 1) * 4 ^ N = (1/4 : ℝ) ^ (N + 1) * 4 ^ (N + 1) := by ring
            _ = 1 := by rw [← mul_pow]; norm_num
        nlinarith
      calc min 1 ((m : ℝ) / q) ≤ (m : ℝ) / q := min_le_right _ _
        _ ≤ 4 * (1/4 : ℝ) ^ (N + 1) := h4
        _ ≤ _ := by nlinarith

lemma sum_ind_le (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (L M : ℕ) :
    ∑ i ∈ Finset.range L, a i * (if i + 1 ≤ M then 1 else 0) ≤ ∑ i ∈ Finset.range M, a i := by
  have e : ∑ i ∈ Finset.range L, a i * (if i + 1 ≤ M then 1 else 0) =
      ∑ i ∈ (Finset.range L).filter (fun i => i + 1 ≤ M), a i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [e]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i _ _; exact ha i

lemma block_le {K₂ δ δ' : ℝ} (hK₂ : 0 < K₂) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1) (h2δ : 2 * δ' ≤ δ)
    {R m : ℕ} (hR : 0 < R) (hm : 0 < m) {g : ℝ} (_hg : 0 ≤ g) (k : ℕ) :
    (1/4 : ℝ) ^ k * (K₂ * ((R : ℝ) * m * (((4 ^ k * m : ℕ) : ℝ) + 1)) ^ δ' *
        Real.sqrt (g * ((4 ^ k * m : ℕ) : ℝ)) / R) ≤
      2 * K₂ * ((R : ℝ) * m) ^ δ * (Real.sqrt (g * m) / R) * ((4 : ℝ) ^ δ' / 2) ^ k := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set x : ℝ := (R : ℝ) * m with hx
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hR1 hm1
  have hmx : (m : ℝ) ≤ x := by rw [hx]; nlinarith
  have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  push_cast

  have hP : (x * ((4 : ℝ) ^ k * m + 1)) ^ δ' ≤ 2 * x ^ δ * ((4 : ℝ) ^ δ') ^ k := by
    have hb : x * ((4 : ℝ) ^ k * m + 1) ≤ (2 * x ^ 2) * (4 : ℝ) ^ k := by
      have : (4 : ℝ) ^ k * m + 1 ≤ 2 * ((4 : ℝ) ^ k * x) := by nlinarith
      nlinarith
    calc (x * ((4 : ℝ) ^ k * m + 1)) ^ δ' ≤ ((2 * x ^ 2) * (4 : ℝ) ^ k) ^ δ' :=
          Real.rpow_le_rpow (by positivity) hb hδ'0.le
      _ = (2 : ℝ) ^ δ' * (x ^ 2) ^ δ' * ((4 : ℝ) ^ δ') ^ k := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
            Real.rpow_pow_comm (by norm_num)]
      _ ≤ 2 * x ^ δ * ((4 : ℝ) ^ δ') ^ k := by
          have e1 : (2 : ℝ) ^ δ' ≤ 2 := by
            calc (2 : ℝ) ^ δ' ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ'1
              _ = 2 := Real.rpow_one 2
          have e2 : (x ^ 2) ^ δ' ≤ x ^ δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
          have e3 : 0 ≤ ((4 : ℝ) ^ δ') ^ k := by positivity
          have e4 : 0 ≤ (x ^ 2) ^ δ' := by positivity
          gcongr

  have hS : Real.sqrt (g * ((4 : ℝ) ^ k * m)) = 2 ^ k * Real.sqrt (g * m) := by
    have : g * ((4 : ℝ) ^ k * m) = ((2 : ℝ) ^ k) ^ 2 * (g * m) := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hS]
  have hsq : 0 ≤ Real.sqrt (g * m) := Real.sqrt_nonneg _
  have hR0 : (0 : ℝ) < R := by linarith
  calc (1/4 : ℝ) ^ k * (K₂ * (x * ((4 : ℝ) ^ k * m + 1)) ^ δ' * (2 ^ k * Real.sqrt (g * m)) / R)
      ≤ (1/4 : ℝ) ^ k * (K₂ * (2 * x ^ δ * ((4 : ℝ) ^ δ') ^ k) * (2 ^ k * Real.sqrt (g * m)) / R) := by
        gcongr
    _ = 2 * K₂ * x ^ δ * (Real.sqrt (g * m) / R) * ((1/4 : ℝ) ^ k * 2 ^ k * ((4 : ℝ) ^ δ') ^ k) := by
        ring
    _ = 2 * K₂ * x ^ δ * (Real.sqrt (g * m) / R) * ((4 : ℝ) ^ δ' / 2) ^ k := by
        rw [← mul_pow, ← mul_pow]; congr 2; ring

end LeafPet

open LeafPet in

theorem petSum_bound' (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m L : ℕ), 0 < R → 0 < m →
    petSumL R m L ≤ K * ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) := by
  set δ' : ℝ := min δ (1/4) / 2 with hδ'def
  have hmin0 : 0 < min δ (1/4) := lt_min hδ (by norm_num)
  have hδ'0 : 0 < δ' := by rw [hδ'def]; linarith
  have hδ'1 : δ' ≤ 1/8 := by have := min_le_right δ (1/4); rw [hδ'def]; linarith
  have h2δ : 2 * δ' ≤ δ := by have := min_le_left δ (1/4); rw [hδ'def]; linarith
  obtain ⟨K₂, hK₂, hW⟩ := weil_count δ' hδ'0
  set c : ℝ := (4 : ℝ) ^ δ' with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c < 2 := by
    have h1 : (4 : ℝ) ^ δ' < (4 : ℝ) ^ (1/2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have h42 : (4 : ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set ρ : ℝ := c / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  refine ⟨8 * K₂ / (1 - ρ), div_pos (by positivity) (by linarith), ?_⟩
  intro R m L hR hm
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR0 : (0 : ℝ) < R := by linarith
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set x : ℝ := (R : ℝ) * m with hx
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hR1 hm1
  set B : ℝ := 2 * K₂ * x ^ δ * (Real.sqrt (gR R m * m) / R) with hB
  have hB0 : 0 ≤ B := by positivity
  set a : ℕ → ℝ := fun i => if R ∣ i + 1 then
      ‖S (i+1) (m : ZMod (i+1)) (m : ZMod (i+1))‖ / ((i+1 : ℕ) : ℝ) else 0 with ha
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i; simp only [ha]; split_ifs <;> positivity

  have hA : ∀ k : ℕ, (1/4 : ℝ) ^ k * ∑ i ∈ Finset.range (4 ^ k * m), a i ≤ B * ρ ^ k := by
    intro k
    have h1 := hW R m (4 ^ k * m) hR hm
    have h2 := block_le hK₂ hδ'0 (by linarith) h2δ hR hm hg0 k
    calc (1/4 : ℝ) ^ k * ∑ i ∈ Finset.range (4 ^ k * m), a i
        ≤ (1/4 : ℝ) ^ k * (K₂ * ((R : ℝ) * m * (((4 ^ k * m : ℕ) : ℝ) + 1)) ^ δ' *
            Real.sqrt (gR R m * ((4 ^ k * m : ℕ) : ℝ)) / R) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ B * ρ ^ k := h2

  have hptw : ∀ i ∈ Finset.range L, min 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ)) ≤
      4 * ∑ k ∈ Finset.range (L + 1), (1/4 : ℝ) ^ k * (if i + 1 ≤ 4 ^ k * m then 1 else 0) := by
    intro i hi
    apply min_le_dyadic m (i+1) (Nat.succ_pos i) L
    have hi' : i < L := Finset.mem_range.mp hi
    have h1 : L < 4 ^ L := Nat.lt_pow_self (by norm_num)
    have h2 : 4 ^ L ≤ 4 ^ L * m := Nat.le_mul_of_pos_right _ hm
    omega
  have hgeo : ∑ k ∈ Finset.range (L + 1), ρ ^ k ≤ (1 - ρ)⁻¹ :=
    by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := L + 1) hρ0.le hρ1
      rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h
  calc petSumL R m L
      = ∑ i ∈ Finset.range L, a i * min 1 ((m : ℝ) / ((i+1 : ℕ) : ℝ)) := by
        unfold petSumL
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ha]
        split_ifs <;> simp
    _ ≤ ∑ i ∈ Finset.range L, a i *
          (4 * ∑ k ∈ Finset.range (L + 1), (1/4 : ℝ) ^ k * (if i + 1 ≤ 4 ^ k * m then 1 else 0)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hptw i hi) (ha0 i)
    _ = 4 * ∑ k ∈ Finset.range (L + 1), (1/4 : ℝ) ^ k *
          ∑ i ∈ Finset.range L, a i * (if i + 1 ≤ 4 ^ k * m then 1 else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ 4 * ∑ k ∈ Finset.range (L + 1), (1/4 : ℝ) ^ k * ∑ i ∈ Finset.range (4 ^ k * m), a i := by
        gcongr with k hk
        exact sum_ind_le a ha0 L (4 ^ k * m)
    _ ≤ 4 * ∑ k ∈ Finset.range (L + 1), B * ρ ^ k := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hA k) (by norm_num)
    _ = 4 * B * ∑ k ∈ Finset.range (L + 1), ρ ^ k := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 4 * B * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ ≤ 8 * K₂ / (1 - ρ) * x ^ δ * (1 + Real.sqrt (gR R m * m) / R) := by
        have h1ρ : 0 < 1 - ρ := by linarith
        have hxd : 0 ≤ x ^ δ := by positivity
        calc 4 * B * (1 - ρ)⁻¹ = 8 * K₂ / (1 - ρ) * x ^ δ * (Real.sqrt (gR R m * m) / R) := by
              rw [hB]; ring
          _ ≤ 8 * K₂ / (1 - ρ) * x ^ δ * (1 + Real.sqrt (gR R m * m) / R) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Petersson.lean (this project)
section
namespace BlueMod.Exc

theorem petSum_bound (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧ ∀ (R m L : ℕ), 0 < R → 0 < m →
    petSumL R m L ≤ K * ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) :=
  petSum_bound' δ hδ

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/FixedIndexMass.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory

section Generic

variable {ι : Type*}

def ExcGram (μ : ℕ → ℤ → ι → Measure ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (n : ℤ) (U : ι) (X : ℝ), 0 < R → n ≠ 0 → 1 ≤ X →
    ∃ ψ : ℝ → ℂ, IsProbe (1 / max 100 X) ψ ∧
      ∫ r in excBand, excW X r ∂μ R n U ≤ K * ‖GramM R n.natAbs (1 / max 100 X) ψ‖

def RegGram (μ : ℕ → ℤ → ι → Measure ℝ) : Prop :=
  ∃ K u₀ : ℝ, 0 < K ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ (R : ℕ) (n : ℤ) (U : ι) (T B : ℝ), 0 < R → n ≠ 0 → 1 ≤ T →
      (∀ (u : ℝ) (ψ : ℝ → ℂ), u₀ ≤ u → u ≤ 1 / u₀ → IsProbe u ψ → ‖GramM R n.natAbs u ψ‖ ≤ B) →
        ∫ r in regBand, regW T r ∂μ R n U ≤ K * (1 + T) ^ 2 * B

def PetDiagFor (pet : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m w : ℕ) (B : ℝ), 0 < R → 0 < m → 1 ≤ w →
    (∀ L : ℕ, petSumL R m L ≤ B) → 0 ≤ pet R m w ∧ pet R m w ≤ K * (1 + B)

end Generic

private lemma pk59bcd7_gram_rescale (R k : ℕ) (X δ K7 u c : ℝ) (hR : 0 < R) (hX : 1 ≤ X) (hδ : 0 < δ)
    (hK7 : 0 < K7) (hu : 0 < u) (hc : 1 ≤ c) (huc : u⁻¹ ≤ c * X) :
    K7 * ((R : ℝ) * k / u) ^ δ * (1 + Real.sqrt (gR R k * k / u) / R) ≤
      K7 * (c ^ δ * c ^ (1/2 : ℝ)) *
        (((R : ℝ) * k * X) ^ δ * (1 + Real.sqrt (gR R k * k * X) / R)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hg0 : 0 ≤ gR R k := by unfold gR; positivity
  have h1 : ((R : ℝ) * k / u) ^ δ ≤ c ^ δ * ((R : ℝ) * k * X) ^ δ := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    rw [div_eq_mul_inv]
    calc (R : ℝ) * k * u⁻¹ ≤ (R : ℝ) * k * (c * X) := mul_le_mul_of_nonneg_left huc (by positivity)
      _ = c * ((R : ℝ) * k * X) := by ring
  have h2 : Real.sqrt (gR R k * k / u) ≤ c ^ (1/2 : ℝ) * Real.sqrt (gR R k * k * X) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    rw [div_eq_mul_inv]
    calc gR R k * k * u⁻¹ ≤ gR R k * k * (c * X) := mul_le_mul_of_nonneg_left huc (by positivity)
      _ = c * (gR R k * k * X) := by ring
  have hc1 : 1 ≤ c ^ (1/2 : ℝ) := Real.one_le_rpow hc (by norm_num)
  have h2' : Real.sqrt (gR R k * k / u) / R ≤ c ^ (1/2 : ℝ) * (Real.sqrt (gR R k * k * X) / R) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h2 hR0.le
  have ha : 0 ≤ Real.sqrt (gR R k * k * X) / R := by positivity
  have h3 : 1 + Real.sqrt (gR R k * k / u) / R ≤
      c ^ (1/2 : ℝ) * (1 + Real.sqrt (gR R k * k * X) / R) := by
    nlinarith
  calc K7 * ((R : ℝ) * k / u) ^ δ * (1 + Real.sqrt (gR R k * k / u) / R)
      ≤ K7 * (c ^ δ * ((R : ℝ) * k * X) ^ δ) *
          (c ^ (1/2 : ℝ) * (1 + Real.sqrt (gR R k * k * X) / R)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hK7.le) h3 (by positivity) (by positivity)
    _ = K7 * (c ^ δ * c ^ (1/2 : ℝ)) *
          (((R : ℝ) * k * X) ^ δ * (1 + Real.sqrt (gR R k * k * X) / R)) := by ring

theorem fixedIndexMassFor {ι : Type*} (μ : ℕ → ℤ → ι → Measure ℝ) (hE : ExcGram μ) (hW : RegGram μ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (n : ℤ) (U : ι) (X T : ℝ), 0 < R → n ≠ 0 → 1 ≤ X → 1 ≤ T →
      ∫ r in excBand, excW X r ∂μ R n U + ∫ r in regBand, regW T r ∂μ R n U ≤
        K * (1 + T) ^ 2 *
          (((R : ℝ) * n.natAbs * X) ^ δ * (1 + Real.sqrt (gR R n.natAbs * n.natAbs * X) / R)) := by
  obtain ⟨KE, hKE, hE'⟩ := hE
  obtain ⟨KW, u₀, hKW, hu₀, hu₀1, hW'⟩ := hW
  obtain ⟨K7, hK7, h7⟩ := gramM_bound' δ hδ
  obtain ⟨Kw, hKw, hw⟩ := gramM_bound_wide δ hδ
  refine ⟨KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ))) +
    KW * (K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) + Kw), by positivity, ?_⟩
  intro R n U X T hR hn hX hT
  have hk : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  set F : ℝ := ((R : ℝ) * n.natAbs * X) ^ δ * (1 + Real.sqrt (gR R n.natAbs * n.natAbs * X) / R)
    with hFdef
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hF0 : 0 ≤ F := by
    have : 0 ≤ gR R n.natAbs := by unfold gR; positivity
    positivity

  obtain ⟨ψ, hψ, hexc⟩ := hE' R n U X hR hn hX
  have hu : 0 < 1 / max 100 X := by positivity
  have hu1 : 1 / max 100 X ≤ 1 := by
    rw [div_le_one (by positivity)]; exact le_trans (by norm_num) (le_max_left _ _)
  have hinv : (1 / max 100 X)⁻¹ ≤ 100 * X := by
    rw [one_div, inv_inv]; exact max_le (by linarith) (by linarith)
  have hG1 := (h7 R n.natAbs _ ψ hR hk hu hu1 hψ).trans
    (pk59bcd7_gram_rescale R n.natAbs X δ K7 _ 100 hR hX hδ hK7 hu (by norm_num) hinv)
  have hE2 : ∫ r in excBand, excW X r ∂μ R n U ≤
      KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ)) * F) :=
    hexc.trans (mul_le_mul_of_nonneg_left hG1 hKE.le)

  have hFw : ((R : ℝ) * n.natAbs) ^ δ * (1 + Real.sqrt (gR R n.natAbs * n.natAbs) / R) ≤ F := by
    have hg0 : 0 ≤ gR R n.natAbs := by unfold gR; positivity
    have hRk : (0 : ℝ) ≤ (R : ℝ) * n.natAbs := by positivity
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow hRk (le_mul_of_one_le_right hRk hX) hδ.le
    · have h1 : Real.sqrt (gR R n.natAbs * n.natAbs) ≤ Real.sqrt (gR R n.natAbs * n.natAbs * X) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hX)
      have h2 := div_le_div_of_nonneg_right h1 hR0.le
      linarith
  have hB : ∀ (u : ℝ) (φ : ℝ → ℂ), u₀ ≤ u → u ≤ 1 / u₀ → IsProbe u φ →
      ‖GramM R n.natAbs u φ‖ ≤ (K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) + Kw) * F := by
    intro u φ hu₀u _ hφ
    have hupos : 0 < u := lt_of_lt_of_le hu₀ hu₀u
    have hK7c : 0 ≤ K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) := by positivity
    rcases le_or_gt u 1 with hu1' | hu1'
    swap
    · calc ‖GramM R n.natAbs u φ‖
          ≤ Kw * ((R : ℝ) * n.natAbs) ^ δ * (1 + Real.sqrt (gR R n.natAbs * n.natAbs) / R) :=
            hw R n.natAbs u φ hR hk hu1'.le hφ
        _ ≤ Kw * F := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFw hKw.le
        _ ≤ (K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) + Kw) * F := by nlinarith
    have hc : 1 ≤ u₀⁻¹ := one_le_inv₀ hu₀ |>.mpr hu₀1
    have hinv' : u⁻¹ ≤ u₀⁻¹ * X := by
      calc u⁻¹ ≤ u₀⁻¹ := inv_anti₀ hu₀ hu₀u
        _ = u₀⁻¹ * 1 := (mul_one _).symm
        _ ≤ u₀⁻¹ * X := mul_le_mul_of_nonneg_left hX (by positivity)
    refine ((h7 R n.natAbs u φ hR hk hupos hu1' hφ).trans
      (pk59bcd7_gram_rescale R n.natAbs X δ K7 u u₀⁻¹ hR hX hδ hK7 hupos hc hinv')).trans ?_
    nlinarith
  have hR2 := hW' R n U T _ hR hn hT hB
  have hT2 : 1 ≤ (1 + T) ^ 2 := one_le_pow₀ (by linarith)
  have hA0 : 0 ≤ KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ))) := by positivity
  calc ∫ r in excBand, excW X r ∂μ R n U + ∫ r in regBand, regW T r ∂μ R n U
      ≤ KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ)) * F) +
          KW * (1 + T) ^ 2 * ((K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) + Kw) * F) := add_le_add hE2 hR2
    _ ≤ KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ))) * ((1 + T) ^ 2 * F) +
          KW * (K7 * (u₀⁻¹ ^ δ * u₀⁻¹ ^ (1/2 : ℝ)) + Kw) * ((1 + T) ^ 2 * F) := by
        have : KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ)) * F) ≤
            KE * (K7 * ((100 : ℝ) ^ δ * (100 : ℝ) ^ (1/2 : ℝ))) * ((1 + T) ^ 2 * F) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hF0 hT2) hA0
        nlinarith
    _ = _ := by ring

theorem fixedIndexHoloFor (pet : ℕ → ℕ → ℕ → ℝ) (hP : PetDiagFor pet) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R m w : ℕ), 0 < R → 0 < m → 1 ≤ w →
      0 ≤ pet R m w ∧ pet R m w ≤ K * (((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R)) := by
  obtain ⟨KP, hKP, hP'⟩ := hP
  obtain ⟨K9, hK9, h9⟩ := petSum_bound δ hδ
  refine ⟨KP * (1 + K9), by positivity, ?_⟩
  intro R m w hR hm hw
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set F : ℝ := ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) with hFdef
  have hF1 : 1 ≤ F := by
    have h1 : 1 ≤ ((R : ℝ) * m) ^ δ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hR1 hm1) hδ.le
    have h2 : 1 ≤ 1 + Real.sqrt (gR R m * m) / R := by
      have : 0 ≤ Real.sqrt (gR R m * m) / R := by positivity
      linarith
    nlinarith
  obtain ⟨h0, h1⟩ := hP' R m w (K9 * F) hR hm hw (fun L => by
    have := h9 R m L hR hm
    rw [hFdef]; linarith [this, show K9 * ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) =
      K9 * (((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R)) by ring])
  refine ⟨h0, h1.trans ?_⟩
  nlinarith

theorem fixedIndexMass (D : SpecData) (hE : ExcCoercive D) (hW : RegWindows D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (n : ℤ) (U : ℕ) (X T : ℝ), 0 < R → n ≠ 0 → 1 ≤ X → 1 ≤ T →
      ∫ r in excBand, excW X r ∂D.μ R n U + ∫ r in regBand, regW T r ∂D.μ R n U ≤
        K * (1 + T) ^ 2 *
          (((R : ℝ) * n.natAbs * X) ^ δ * (1 + Real.sqrt (gR R n.natAbs * n.natAbs * X) / R)) :=
  fixedIndexMassFor D.μ hE hW δ hδ

theorem fixedIndexHolo (D : SpecData) (hP : PeterssonDiag D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R m w : ℕ), 0 < R → 0 < m → 1 ≤ w →
      0 ≤ D.pet R m w ∧ D.pet R m w ≤ K * (((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R)) :=
  fixedIndexHoloFor D.pet hP δ hδ

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Profile.lean (this project)
section
namespace BlueMod.CRK

open BlueMod.Exc
open Erdos287.BesselTransform (sameSignTransform oppositeSignTransform)

lemma specParam_reg {e : ℝ} (he : 1 / 4 ≤ e) : specParam e = (Real.sqrt (e - 1 / 4) : ℂ) := by
  unfold specParam; rw [ite_eq_left he]

lemma specParam_exc {e : ℝ} (he : e < 1 / 4) :
    specParam e = (Real.sqrt (1 / 4 - e) : ℂ) * Complex.I := by
  unfold specParam; rw [ite_eq_right (not_le.mpr he)]

lemma norm_cosh_real (t : ℝ) :
    ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.cosh (Real.pi * t) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _)]

lemma norm_cosh_imag (θ : ℝ) :
    ‖Complex.cosh ((Real.pi : ℂ) * ((θ : ℂ) * Complex.I))‖ = |Real.cos (Real.pi * θ)| := by
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.norm_real,
    Real.norm_eq_abs]

lemma half_le_cos_pi_mul {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) : 1 / 2 ≤ Real.cos (Real.pi * θ) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * θ)
  have hπ := Real.pi_le_four
  have hπ0 := Real.pi_pos
  have h2 : Real.pi * θ ≤ 1 := by nlinarith
  have h3 : 0 ≤ Real.pi * θ := by positivity
  nlinarith

lemma sqrt_quarter_sub_le {e : ℝ} (he : 3 / 16 ≤ e) : Real.sqrt (1 / 4 - e) ≤ 1 / 4 := by
  rw [show (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

theorem crkMult_profile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : ∃ K : ℝ, 0 < K ∧
    ∀ (s : ℤ) (g : WinTest a b) (e : ℝ), (s = 1 ∨ s = -1) →
      (3 / 16 ≤ e → e < 1 / 4 → ‖crkMult s g.physical e‖ ≤ K * budget g) ∧
      (1 / 4 ≤ e → ‖crkMult s g.physical e‖ ≤ K * budget g * regW 1 e) := by
  obtain ⟨K1, hK1, h1⟩ := oppTransform_reg_bound ha hab
  obtain ⟨K2, hK2, h2⟩ := oppTransform_exc_bound ha hab
  obtain ⟨K3, hK3, h3⟩ := sameTransform_reg_bound ha hab
  obtain ⟨K4, hK4, h4⟩ := sameTransform_exc_bound ha hab
  set KS : ℝ := K1 + K2 + K3 + K4 with hKS
  have hKS0 : 0 < KS := by positivity
  refine ⟨2 * KS, by positivity, ?_⟩
  intro s g e _hs
  have hb := budget_nonneg g
  have hKb : 0 ≤ KS * budget g := mul_nonneg hKS0.le hb
  constructor
  · intro he1 he2
    set θ : ℝ := Real.sqrt (1 / 4 - e) with hθ
    have hθ0 : 0 < θ := Real.sqrt_pos.mpr (by linarith)
    have hθ1 : θ ≤ 1 / 4 := sqrt_quarter_sub_le he1
    have hc := half_le_cos_pi_mul hθ0.le hθ1
    have hT : ‖(if s = 1 then sameSignTransform g.physical ((θ : ℂ) * Complex.I)
        else oppositeSignTransform g.physical ((θ : ℂ) * Complex.I))‖ ≤ KS * budget g := by
      split_ifs
      · exact (h4 g θ hθ0 hθ1).trans (mul_le_mul_of_nonneg_right (by linarith) hb)
      · exact (h2 g θ hθ0 hθ1).trans (mul_le_mul_of_nonneg_right (by linarith) hb)
    simp only [crkMult, specParam_exc he2]
    rw [norm_div, norm_cosh_imag, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hKb]
  · intro he
    set t : ℝ := Real.sqrt (e - 1 / 4) with ht
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hch : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
    have hp : 0 < (1 + t) ^ 4 := by positivity
    have hT : ‖(if s = 1 then sameSignTransform g.physical (t : ℂ)
        else oppositeSignTransform g.physical (t : ℂ))‖ ≤ KS * budget g / (1 + t) ^ 4 := by
      split_ifs
      · exact (h3 g t ht0).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hb) hp.le)
      · exact (h1 g t ht0).trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hb) hp.le)
    simp only [crkMult, specParam_reg he]
    rw [norm_div, norm_cosh_real]
    have hW : regW 1 e = 1 / Real.cosh (Real.pi * t) / (1 + t) ^ 4 := by
      simp only [regW, ← ht, div_one]
    rw [hW]
    calc _ ≤ KS * budget g / (1 + t) ^ 4 / Real.cosh (Real.pi * t) :=
          div_le_div_of_nonneg_right hT hch.le
      _ = KS * budget g * (1 / Real.cosh (Real.pi * t) / (1 + t) ^ 4) := by
          field_simp
      _ ≤ 2 * KS * budget g * (1 / Real.cosh (Real.pi * t) / (1 + t) ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Spectral.lean (this project)
section
namespace BlueMod.CRK

open MeasureTheory Filter Topology
open BlueMod.Exc

lemma one_le_excW {X : ℝ} (hX : 1 ≤ X) (r : ℝ) : 1 ≤ excW X r :=
  Real.one_le_rpow hX (by positivity)

lemma continuous_excW {X : ℝ} (hX : 0 < X) : Continuous (excW X) := by
  unfold excW
  exact continuous_const.rpow (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub continuous_id))) (fun _ => Or.inl hX.ne')

lemma regW_one_nonneg (r : ℝ) : 0 ≤ regW 1 r := by
  unfold regW; positivity

lemma regW_one_le_one (r : ℝ) : regW 1 r ≤ 1 := by
  unfold regW
  have hc : 1 ≤ Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) := Real.one_le_cosh _
  have hp : 1 ≤ (1 + Real.sqrt (r - 1 / 4) / 1) ^ 4 :=
    one_le_pow₀ (by have := Real.sqrt_nonneg (r - 1 / 4); simp only [div_one]; linarith)
  calc 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) / (1 + Real.sqrt (r - 1 / 4) / 1) ^ 4
      ≤ 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4)) / 1 :=
        div_le_div_of_nonneg_left (by positivity) one_pos hp
    _ ≤ 1 := by rw [div_one]; exact (div_le_one (by positivity)).mpr hc

lemma continuous_regW_one : Continuous (regW 1) := by
  unfold regW
  have hs : Continuous fun r : ℝ => Real.sqrt (r - 1 / 4) :=
    Real.continuous_sqrt.comp (continuous_id.sub continuous_const)
  refine (continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul hs))
    (fun r => (Real.cosh_pos _).ne')).div ((continuous_const.add (hs.div_const 1)).pow 4)
    (fun r => ?_)
  have := Real.sqrt_nonneg (r - 1 / 4)
  positivity

lemma mass_le (μ : Measure ℝ) [IsFiniteMeasure μ] (U : ℕ) (hs : μ (Set.Icc (3 / 16) (U : ℝ))ᶜ = 0)
    (f : ℝ → ℝ) (hf0 : ∀ e, 0 ≤ f e) (C X : ℝ) (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hexc : ∀ e, 3 / 16 ≤ e → e < 1 / 4 → f e ≤ C)
    (hreg : ∀ e, 1 / 4 ≤ e → f e ≤ C * regW 1 e) :
    ∫ e, f e ∂μ ≤ C * (∫ r in excBand, excW X r ∂μ + ∫ r in regBand, regW 1 r ∂μ) := by
  have hmE : MeasurableSet excBand := measurableSet_Icc
  have hmR : MeasurableSet regBand := measurableSet_Ici
  have hiE : IntegrableOn (excW X) excBand μ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _)
      (continuous_excW (by linarith)).aestronglyMeasurable X ?_
    refine (ae_restrict_iff' hmE).mpr (Eventually.of_forall fun r hr => ?_)
    have hr' : r ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ excW X r from Real.rpow_nonneg (by linarith) _)]
    have hexp : 2 * Real.sqrt (1 / 4 - r) ≤ 1 := by
      have := sqrt_quarter_sub_le hr'.1
      linarith
    calc excW X r ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hexp
      _ = X := Real.rpow_one X
  have hiR : IntegrableOn (regW 1) regBand μ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) continuous_regW_one.aestronglyMeasurable 1
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (regW_one_nonneg r)]
    exact regW_one_le_one r
  set g : ℝ → ℝ := fun e => C * (excBand.indicator (excW X) e + regBand.indicator (regW 1) e) with hg
  have hgi : Integrable g μ :=
    ((hiE.integrable_indicator hmE).add (hiR.integrable_indicator hmR)).const_mul C
  have hae : ∀ᵐ e ∂μ, f e ≤ g e := by
    have hmem : Set.Icc (3 / 16) (U : ℝ) ∈ ae μ := mem_ae_iff.mpr hs
    filter_upwards [hmem] with e he
    have hIE : 0 ≤ excBand.indicator (excW X) e :=
      Set.indicator_nonneg (fun r _ => Real.rpow_nonneg (by linarith) _) e
    rcases lt_or_ge e (1 / 4) with h1 | h1
    · have hin : e ∈ excBand := ⟨he.1, h1.le⟩
      have hout : e ∉ regBand := fun h => (not_le.mpr h1) h
      simp only [hg, Set.indicator_of_mem hin, Set.indicator_of_notMem hout, add_zero]
      calc f e ≤ C := hexc e he.1 h1
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * excW X e := mul_le_mul_of_nonneg_left (one_le_excW hX e) hC
    · have hin : e ∈ regBand := h1
      simp only [hg, Set.indicator_of_mem hin]
      calc f e ≤ C * regW 1 e := hreg e h1
        _ ≤ C * (excBand.indicator (excW X) e + regW 1 e) :=
          mul_le_mul_of_nonneg_left (by linarith) hC
  calc ∫ e, f e ∂μ ≤ ∫ e, g e ∂μ := integral_mono_of_nonneg (Eventually.of_forall hf0) hgi hae
    _ = C * (∫ r in excBand, excW X r ∂μ + ∫ r in regBand, regW 1 r ∂μ) := by
      rw [hg, integral_const_mul, integral_add (hiE.integrable_indicator hmE)
        (hiR.integrable_indicator hmR), integral_indicator hmE, integral_indicator hmR]

lemma half_le_norm_sgnC' (s : ℤ) (hs : s = 1 ∨ s = -1) : (1 / 2 : ℝ) ≤ ‖sgnC s‖ := by
  rcases hs with rfl | rfl
  · simp [sgnC]; norm_num
  · have h : sgnC (-1) = ((2 / Real.pi : ℝ) : ℂ) := by simp [sgnC]
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]

theorem crk_geom_bound (D : CRKData) (h0 : BaseOK D.base) (h : CRKOK D) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (g : WinTest a b), TracePtW R m s J →
      ‖geomSumL R m s J a g.physical β‖ ≤ K * budget g *
        Real.sqrt (((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R)) *
        Real.sqrt (1 + J / R) * Anorm J β := by
  obtain ⟨Kp, hKp, hp⟩ := crkMult_profile ha hab
  obtain ⟨KM, hKM, hM⟩ := fixedIndexMass D.base h0.excCoercive h0.regWindows δ hδ
  obtain ⟨KH, hKH, hHol⟩ := fixedIndexHolo D.base h0.petDiag δ hδ
  obtain ⟨Kj, hKj, hj⟩ := h0.jSide
  obtain ⟨Kh, hKh, hh⟩ := h.holo a b ha hab
  refine ⟨2 * (Kh * Real.sqrt (1 + KH) + Kp * Real.sqrt (4 * KM) * Real.sqrt Kj), by positivity, ?_⟩
  intro R m s J β g hpt
  obtain ⟨hR, hm, hJ, hs⟩ := hpt
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := budget_nonneg g
  set F : ℝ := ((R : ℝ) * m) ^ δ * (1 + Real.sqrt (gR R m * m) / R) with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  set A : ℝ := Anorm J β with hAdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hJR : 0 ≤ 1 + J / (R : ℝ) := by
    have : 0 ≤ J / (R : ℝ) := div_nonneg (by linarith) (by linarith)
    linarith
  have hF1 : 1 ≤ F := by
    have h1 : 1 ≤ ((R : ℝ) * m) ^ δ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hR1 hm1) hδ.le
    have h2 : 1 ≤ 1 + Real.sqrt (gR R m * m) / R := by
      have : 0 ≤ Real.sqrt (gR R m * m) / R := by positivity
      linarith
    nlinarith
  set P : ℝ := Kp * budget g with hPdef
  have hP0 : 0 ≤ P := mul_nonneg hKp.le hb

  have hmaass : ∀ U : ℕ, ‖D.maass R m s J β a b g U‖ ≤
      P * (Real.sqrt (4 * KM) * Real.sqrt F) * (Real.sqrt Kj * W * A) := by
    intro U
    have hc := h.cauchy R m s J β a b g U ⟨hR, hm, hJ, hs⟩ ha
    obtain ⟨hfinμ, hsuppμ⟩ := h0.support.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')
    obtain ⟨hfinν, hsuppν⟩ := h0.support.2 R s J β U hR hJ hs
    have i1 := mass_le (D.base.μ R m U) U hsuppμ (fun e => ‖crkMult s g.physical e‖)
      (fun _ => norm_nonneg _) P 1 hP0 le_rfl (fun e h1 h2 => (hp s g e hs).1 h1 h2)
      (fun e h1 => (hp s g e hs).2 h1)
    have i2 := mass_le (D.base.ν R s J β U) U hsuppν (fun e => ‖crkMult s g.physical e‖)
      (fun _ => norm_nonneg _) P (XJ R J) hP0 (le_max_left _ _)
      (fun e h1 h2 => (hp s g e hs).1 h1 h2) (fun e h1 => (hp s g e hs).2 h1)
    have hMm := hM R (m : ℤ) U 1 1 hR (by exact_mod_cast hm.ne') le_rfl le_rfl
    simp only [Int.natAbs_natCast, mul_one] at hMm
    have hMm' : ∫ r in excBand, excW 1 r ∂D.base.μ R m U + ∫ r in regBand, regW 1 r ∂D.base.μ R m U ≤
        4 * KM * F := by
      refine hMm.trans (le_of_eq ?_)
      rw [hFdef]; ring
    have hJs := hj R s J β U hR hJ hs
    have s1 : Real.sqrt (∫ r, ‖crkMult s g.physical r‖ ∂D.base.μ R m U) ≤
        Real.sqrt P * (Real.sqrt (4 * KM) * Real.sqrt F) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hP0]
      exact Real.sqrt_le_sqrt (i1.trans (mul_le_mul_of_nonneg_left hMm' hP0))
    have s2 : Real.sqrt (∫ r, ‖crkMult s g.physical r‖ ∂D.base.ν R s J β U) ≤
        Real.sqrt P * (Real.sqrt Kj * W * A) := by
      have hsq : Real.sqrt Kj * W * A = Real.sqrt (Kj * (1 + J / R) * A ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKj.le, Real.sqrt_sq hA0]
      rw [hsq, ← Real.sqrt_mul hP0]
      exact Real.sqrt_le_sqrt (i2.trans (mul_le_mul_of_nonneg_left hJs hP0))
    refine hc.trans ((mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_))
    have hPP : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP0
    calc Real.sqrt P * (Real.sqrt (4 * KM) * Real.sqrt F) * (Real.sqrt P * (Real.sqrt Kj * W * A))
        = (Real.sqrt P * Real.sqrt P) * (Real.sqrt (4 * KM) * Real.sqrt F) * (Real.sqrt Kj * W * A) := by
          ring
      _ = P * (Real.sqrt (4 * KM) * Real.sqrt F) * (Real.sqrt Kj * W * A) := by rw [hPP]

  have hpetB : ∀ w : ℕ, 1 ≤ w → D.base.pet R m w ≤ KH * F := fun w hw => (hHol R m w hR hm hw).2
  have hholo := hh R m s J β g (KH * F) ⟨hR, hm, hJ, hs⟩ (by positivity) hpetB
  have hsq : Real.sqrt (1 + KH * F) ≤ Real.sqrt (1 + KH) * Real.sqrt F := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hholo' : ‖D.holo R m s J β a b g‖ ≤
      Kh * budget g * (Real.sqrt (1 + KH) * Real.sqrt F) * W * A := by
    refine hholo.trans ?_
    have h0' : 0 ≤ Kh * budget g := mul_nonneg hKh.le hb
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq h0') le_rfl hW0
      (mul_nonneg h0' (by positivity))) le_rfl hA0 (by positivity)

  set V : ℝ := Kh * budget g * (Real.sqrt (1 + KH) * Real.sqrt F) * W * A +
    P * (Real.sqrt (4 * KM) * Real.sqrt F) * (Real.sqrt Kj * W * A) with hVdef
  have hV : ∀ U : ℕ, ‖D.holo R m s J β a b g - D.maass R m s J β a b g U‖ ≤ V := fun U =>
    (norm_sub_le _ _).trans (add_le_add hholo' (hmaass U))
  have hle : ‖sgnC s * geomSumL R m s J a g.physical β‖ ≤ V :=
    le_of_tendsto' (h.trace R m s J β a b g ⟨hR, hm, hJ, hs⟩ ha).norm hV
  rw [norm_mul] at hle
  have hsg := half_le_norm_sgnC' s hs
  have hgeo : ‖geomSumL R m s J a g.physical β‖ ≤ 2 * V := by
    nlinarith [norm_nonneg (geomSumL R m s J a g.physical β)]
  refine hgeo.trans (le_of_eq ?_)
  rw [hVdef, hPdef]
  ring

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveCoherent.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI
open scoped ContDiff

noncomputable def Dw (w : ℝ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (3 * K + 1), if Even k ∧ 2 ≤ k then ((k - 1 : ℕ) : ℝ) * w ((k : ℝ) / K) else 0

def HolPeterssonCoherent (Mo : SpecModel) : Prop :=
  ∀ (w : ℝ → ℝ), Function.support w ⊆ Icc (1 / 2) (5 / 2) →
    ∀ (M : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (K : ℕ), 0 < M → 5 ≤ K → (∀ n ∈ I, 0 < n) →
      ∑ k ∈ Finset.range (3 * K + 1), w ((k : ℝ) / K) * Mo.hol M I a k =
        Dw w K * l2 I a +
          (2 * (Real.pi : ℂ) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) *
            ∑' c : ℕ, if 0 < c ∧ M ∣ c then
              klS m n c / (c : ℂ) * psiK w K (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c)
            else 0).re

theorem psiK_large (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hsupp : Function.support w ⊆ Icc (1 / 2) (5 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 5 ≤ K → ∀ x : ℝ, 0 < x →
      ‖psiK w K x‖ ≤ C * (K : ℝ) ^ 2 / Real.sqrt x := by
  obtain ⟨C₁, hC₁, h₁⟩ := psiK_bound w hw hsupp 1
  exact psiK_large_of_small w hw hsupp ⟨C₁, hC₁, fun K hK x hx => h₁ K (by omega) x hx⟩

def HolPerWeightFixed (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (R m k : ℕ), 0 < R → 0 < m →
    Mo.hol R {(m : ℤ)} one k ≤
      C * ((k : ℝ) + 1) * ((R : ℝ) * m) ^ δ * (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R)

lemma norm_S_le_card (c : ℕ) [NeZero c] (a b : ZMod c) : ‖S c a b‖ ≤ c := by
  unfold S
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : (ZMod c)ˣ, ‖(ZMod.stdAddChar (a * (x : ZMod c) + b * (↑x⁻¹ : ZMod c)) : ℂ)‖
      = ∑ x : (ZMod c)ˣ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    _ = Fintype.card (ZMod c)ˣ := by simp
    _ ≤ c := by
        rw [ZMod.card_units_eq_totient]
        exact_mod_cast Nat.totient_le c

lemma norm_klS_le (m n : ℤ) (c : ℕ) : ‖klS m n c‖ ≤ c := by
  unfold klS
  split_ifs with h
  · simp
  · exact @norm_S_le_card c ⟨h⟩ _ _

lemma klS_succ_eq (m i : ℕ) :
    klS (m : ℤ) (m : ℤ) (i + 1) = S (i + 1) (m : ZMod (i + 1)) (m : ZMod (i + 1)) := by
  unfold klS
  rw [dif_neg (Nat.succ_ne_zero i)]
  simp only [Int.cast_natCast]

noncomputable def bB : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def wB : ℝ → ℝ := bB

lemma wB_smooth : ContDiff ℝ ∞ wB := bB.contDiff

lemma wB_nonneg (x : ℝ) : 0 ≤ wB x := bB.nonneg

lemma wB_le_one (x : ℝ) : wB x ≤ 1 := bB.le_one

lemma wB_supp : Function.support wB ⊆ Icc (1 / 2) (5 / 2) := by
  intro x hx
  have h : x ∈ Metric.ball (3 / 2 : ℝ) bB.rOut := by rw [← bB.support_eq]; exact hx
  rw [Metric.mem_ball, Real.dist_eq, show bB.rOut = 1 from rfl, abs_lt] at h
  constructor <;> linarith [h.1, h.2]

lemma wB_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : wB x = 1 := by
  apply bB.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, show bB.rIn = 1 / 2 from rfl, abs_le]
  constructor <;> linarith

lemma sum_Ico_le_weighted (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico K (2 * K), f k ≤
      ∑ k ∈ Finset.range (3 * K + 1), wB ((k : ℝ) / K) * f k := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  calc ∑ k ∈ Finset.Ico K (2 * K), f k = ∑ k ∈ Finset.Ico K (2 * K), wB ((k : ℝ) / K) * f k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        have hk1 : (K : ℝ) ≤ k := by exact_mod_cast hk.1
        have hk2' : k ≤ 2 * K := hk.2.le
        have hk2 : (k : ℝ) ≤ 2 * K := by exact_mod_cast hk2'
        rw [wB_one, one_mul]
        · rw [le_div_iff₀ hKr]; linarith
        · rw [div_le_iff₀ hKr]; linarith
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_Ico] at hk
          rw [Finset.mem_range]
          omega
        · intro k _ _
          exact mul_nonneg (wB_nonneg _) (hf k)

lemma Dw_wB_le (K : ℕ) (hK : 1 ≤ K) : Dw wB K ≤ 12 * (K : ℝ) ^ 2 := by
  unfold Dw
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc ∑ k ∈ Finset.range (3 * K + 1),
        (if Even k ∧ 2 ≤ k then ((k - 1 : ℕ) : ℝ) * wB ((k : ℝ) / K) else 0)
      ≤ ∑ k ∈ Finset.range (3 * K + 1), (3 * (K : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hk' : k - 1 ≤ 3 * K := by omega
        have hk'' : ((k - 1 : ℕ) : ℝ) ≤ 3 * K := by exact_mod_cast hk'
        split_ifs
        · calc ((k - 1 : ℕ) : ℝ) * wB ((k : ℝ) / K) ≤ ((k - 1 : ℕ) : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (wB_le_one _) (Nat.cast_nonneg _)
            _ ≤ 3 * K := by linarith
        · positivity
    _ = ((3 * K + 1 : ℕ) : ℝ) * (3 * (K : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 12 * (K : ℝ) ^ 2 := by push_cast; nlinarith

noncomputable def cSer (w : ℝ → ℝ) (M K : ℕ) (m n : ℤ) : ℂ :=
  ∑' c : ℕ, if 0 < c ∧ M ∣ c then
    klS m n c / (c : ℂ) * psiK w K (4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c) else 0

lemma norm_two_pi : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
  rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma block_le_cSer (Mo : SpecModel) (hP : HolPeterssonCoherent Mo) (M : ℕ) (I : Finset ℤ)
    (a : ℤ → ℂ) (K : ℕ) (hM : 0 < M) (hK : 5 ≤ K) (hI : ∀ n ∈ I, 0 < n) (B : ℝ)
    (hB : ∀ m ∈ I, ∀ n ∈ I, ‖cSer wB M K m n‖ ≤ B) :
    ∑ k ∈ Finset.Ico K (2 * K), Mo.hol M I a k ≤
      12 * (K : ℝ) ^ 2 * l2 I a + 2 * Real.pi * B * (∑ n ∈ I, ‖a n‖) ^ 2 := by
  have h1 := sum_Ico_le_weighted (fun k => Mo.hol M I a k) (fun k => Mo.hol_nonneg M I a k) K
    (by omega)
  have h2 : ∑ k ∈ Finset.range (3 * K + 1), wB ((k : ℝ) / K) * Mo.hol M I a k =
      Dw wB K * l2 I a +
        (2 * (Real.pi : ℂ) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * cSer wB M K m n).re :=
    hP wB wB_supp M I a K hM hK hI
  have hl2 := l2_nonneg I a
  have hD : Dw wB K * l2 I a ≤ 12 * (K : ℝ) ^ 2 * l2 I a :=
    mul_le_mul_of_nonneg_right (Dw_wB_le K (by omega)) hl2
  have hz : ‖∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * cSer wB M K m n‖ ≤
      B * (∑ n ∈ I, ‖a n‖) ^ 2 := by
    calc ‖∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * cSer wB M K m n‖
        ≤ ∑ m ∈ I, ‖∑ n ∈ I, a m * star (a n) * cSer wB M K m n‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ I, ∑ n ∈ I, ‖a m * star (a n) * cSer wB M K m n‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ m ∈ I, ∑ n ∈ I, B * (‖a m‖ * ‖a n‖) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_mul, norm_star]
          calc ‖a m‖ * ‖a n‖ * ‖cSer wB M K m n‖ ≤ ‖a m‖ * ‖a n‖ * B :=
                mul_le_mul_of_nonneg_left (hB m hm n hn) (by positivity)
            _ = B * (‖a m‖ * ‖a n‖) := by ring
      _ = B * (∑ n ∈ I, ‖a n‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
  have h3 : (2 * (Real.pi : ℂ) * ∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * cSer wB M K m n).re ≤
      2 * Real.pi * B * (∑ n ∈ I, ‖a n‖) ^ 2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_two_pi]
    calc 2 * Real.pi * ‖∑ m ∈ I, ∑ n ∈ I, a m * star (a n) * cSer wB M K m n‖
        ≤ 2 * Real.pi * (B * (∑ n ∈ I, ‖a n‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = 2 * Real.pi * B * (∑ n ∈ I, ‖a n‖) ^ 2 := by ring
  calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol M I a k
      ≤ ∑ k ∈ Finset.range (3 * K + 1), wB ((k : ℝ) / K) * Mo.hol M I a k := h1
    _ = _ := h2
    _ ≤ _ := add_le_add hD h3

lemma hasSum_mult (M A : ℕ) (hM : 0 < M) (hA : 2 ≤ A) :
    HasSum (fun c : ℕ => if 0 < c ∧ M ∣ c then ((M : ℝ) / c) ^ A else 0)
      (∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ A) := by
  set h : ℕ → ℝ := fun c => if 0 < c ∧ M ∣ c then ((M : ℝ) / c) ^ A else 0 with hh
  set g : ℕ → ℕ := fun j => M * (j + 1) with hg
  have hginj : Function.Injective g := by
    intro i j hij
    simp only [hg] at hij
    have := Nat.eq_of_mul_eq_mul_left hM hij
    omega
  have hcomp : ∀ j, h (g j) = (1 / ((j : ℝ) + 1)) ^ A := by
    intro j
    simp only [hh, hg]
    rw [if_pos ⟨Nat.mul_pos hM (Nat.succ_pos j), dvd_mul_right M _⟩]
    congr 1
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    push_cast
    field_simp
  have hsupp : ∀ x ∉ Set.range g, h x = 0 := by
    intro x hx
    simp only [hh]
    rw [if_neg]
    rintro ⟨hx0, k, rfl⟩
    apply hx
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; simp at hx0
      · exact hk
    refine ⟨k - 1, ?_⟩
    simp only [hg]
    congr 1
    omega
  have hsum1 : Summable (fun j : ℕ => (1 / ((j : ℝ) + 1)) ^ A) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < A))
    refine this.congr fun j => ?_
    push_cast
    rw [one_div_pow]
  have hsumh : Summable h := by
    rw [← hginj.summable_iff hsupp]
    exact hsum1.congr fun j => (hcomp j).symm
  have : ∑' c, h c = ∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ A := by
    rw [← hginj.tsum_eq (fun x hx => by_contra fun hc => hx (hsupp x hc))]
    exact tsum_congr hcomp
  rw [← this]
  exact hsumh.hasSum

lemma card_le_of_holIdx {P : ℝ} {I : Finset ℤ} (hP : 0 < P) (hI : HolIdx P I) :
    (I.card : ℝ) ≤ 2 * P := by
  have hsub : I ⊆ Finset.Icc 1 ⌊2 * P⌋ := by
    intro n hn
    obtain ⟨h0, h2⟩ := hI n hn
    rw [Finset.mem_Icc]
    exact ⟨h0, Int.le_floor.mpr (by exact_mod_cast h2)⟩
  have h1 := Finset.card_le_card hsub
  rw [Int.card_Icc, show ⌊2 * P⌋ + 1 - 1 = ⌊2 * P⌋ by ring] at h1
  have hfl : 0 ≤ ⌊2 * P⌋ := Int.floor_nonneg.mpr (by linarith)
  have h2 : ((⌊2 * P⌋.toNat : ℕ) : ℝ) ≤ 2 * P := by
    have e : ((⌊2 * P⌋.toNat : ℕ) : ℝ) = ((⌊2 * P⌋.toNat : ℤ) : ℝ) := by push_cast; rfl
    rw [e, Int.toNat_of_nonneg hfl]
    exact Int.floor_le _
  calc (I.card : ℝ) ≤ ((⌊2 * P⌋.toNat : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ 2 * P := h2

lemma cSer_coh_bound (M K A : ℕ) (hM : 0 < M) (hA : 2 ≤ A) (CA : ℝ) (hCA : 0 < CA)
    (hpsi : ∀ x : ℝ, 0 < x → ‖psiK wB K x‖ ≤ CA * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A)
    (u : ℝ) (hu : 0 < u) (hK : 0 < K) (m n : ℤ) (hm : 0 < m) (hn : 0 < n)
    (hx : 4 * Real.pi * Real.sqrt ((m : ℝ) * n) ≤ M * (K : ℝ) ^ 2 / u) :
    ‖cSer wB M K m n‖ ≤ CA * (K : ℝ) ^ 2 / u ^ A * ∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ A := by
  have hS := (hasSum_mult M A hM hA).mul_left (CA * (K : ℝ) ^ 2 / u ^ A)
  refine tsum_of_norm_bounded hS fun c => ?_
  split_ifs with hc
  · obtain ⟨hc0, _⟩ := hc
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc0
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn : 0 < Real.sqrt ((m : ℝ) * n) := Real.sqrt_pos.mpr (by positivity)
    set x := 4 * Real.pi * Real.sqrt ((m : ℝ) * n) / c with hxdef
    have hx0 : 0 < x := by positivity
    have hxK : x / (K : ℝ) ^ 2 ≤ (M : ℝ) / c / u := by
      have e1 : x / (K : ℝ) ^ 2 = (4 * Real.pi * Real.sqrt ((m : ℝ) * n)) / (c * (K : ℝ) ^ 2) := by
        rw [hxdef, div_div]
      have e2 : (M : ℝ) / c / u = (M * (K : ℝ) ^ 2 / u) / (c * (K : ℝ) ^ 2) := by
        field_simp
      rw [e1, e2]
      exact div_le_div_of_nonneg_right hx (by positivity)
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hkl : ‖klS m n c‖ / c ≤ 1 := by rw [div_le_one hcr]; exact norm_klS_le m n c
    calc ‖klS m n c‖ / c * ‖psiK wB K x‖ ≤ 1 * (CA * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A) :=
          mul_le_mul hkl (hpsi x hx0) (norm_nonneg _) zero_le_one
      _ ≤ CA * (K : ℝ) ^ 2 * (((M : ℝ) / c / u) ^ A) := by
          rw [one_mul]
          have : 0 ≤ x / (K : ℝ) ^ 2 := by positivity
          gcongr
      _ = CA * (K : ℝ) ^ 2 / u ^ A * ((M : ℝ) / c) ^ A := by rw [div_pow]; ring
  · simp

lemma summable_inv_sq : Summable (fun c : ℕ => (1 / (c : ℝ)) ^ 2) :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).congr fun c => by rw [one_div_pow]

lemma cSer_mass_bound (R K A L m : ℕ) (hm : 0 < m) (hK : 0 < K) (hA : 2 ≤ A)
    (C₁ CA : ℝ) (hC₁ : 0 < C₁) (hCA : 0 < CA)
    (hlarge : ∀ x : ℝ, 0 < x → ‖psiK wB K x‖ ≤ C₁ * (K : ℝ) ^ 2 / Real.sqrt x)
    (hpsi : ∀ x : ℝ, 0 < x → ‖psiK wB K x‖ ≤ CA * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A)
    (u : ℝ) (hu : 0 < u) (hL : 4 * Real.pi * m / (K : ℝ) ^ 2 * u ≤ L) :
    ‖cSer wB R K m m‖ ≤
      C₁ * (K : ℝ) ^ 2 * Real.sqrt L / Real.sqrt (4 * Real.pi * m) * WS R m L +
        CA * (K : ℝ) ^ 2 * (4 * Real.pi * m / (K : ℝ) ^ 2) ^ 2 * (1 / u) ^ (A - 2) *
          ∑' c : ℕ, (1 / (c : ℝ)) ^ 2 := by
  set X : ℝ := 4 * Real.pi * m / (K : ℝ) ^ 2 with hX
  set s : ℝ := Real.sqrt (4 * Real.pi * m) with hs
  set E : ℝ := C₁ * (K : ℝ) ^ 2 * Real.sqrt L / s with hE
  set D : ℝ := CA * (K : ℝ) ^ 2 * X ^ 2 * (1 / u) ^ (A - 2) with hD
  set g₁ : ℕ → ℝ := fun c => if 0 < c ∧ c ≤ L ∧ R ∣ c then E * (‖klS m m c‖ / c) else 0
    with hg₁
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hE0 : 0 ≤ E := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hfin : HasSum g₁ (∑ c ∈ Finset.range (L + 1), g₁ c) := by
    apply hasSum_sum_of_ne_finset_zero
    intro c hc
    rw [Finset.mem_range] at hc
    simp only [hg₁]
    rw [if_neg]
    omega
  have hfin_eq : ∑ c ∈ Finset.range (L + 1), g₁ c = E * WS R m L := by
    rw [Finset.sum_range_succ']
    simp only [hg₁]
    rw [if_neg (by omega), add_zero, WS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hRi : R ∣ i + 1
    · rw [if_pos ⟨Nat.succ_pos i, by omega, hRi⟩, if_pos hRi, klS_succ_eq]
    · rw [if_neg (fun h => hRi h.2.2), if_neg hRi, mul_zero]
  have hS := hfin.add (summable_inv_sq.hasSum.mul_left D)
  unfold cSer
  refine (tsum_of_norm_bounded hS fun c => ?_).trans_eq (by rw [hfin_eq])
  have hg1nn : 0 ≤ g₁ c := by
    simp only [hg₁]
    split_ifs
    · positivity
    · exact le_rfl
  have hg2nn : 0 ≤ D * (1 / (c : ℝ)) ^ 2 := by positivity
  by_cases hc : 0 < c ∧ R ∣ c
  · rw [if_pos hc]
    obtain ⟨hc0, hRc⟩ := hc
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc0
    have hsq : Real.sqrt (((m : ℤ) : ℝ) * ((m : ℤ) : ℝ)) = m := by
      rw [Int.cast_natCast]; exact Real.sqrt_mul_self hmr.le
    rw [hsq]
    set x : ℝ := 4 * Real.pi * m / c with hx
    have hx0 : 0 < x := by positivity
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hkl0 : 0 ≤ ‖klS m m c‖ / c := by positivity
    by_cases hcL : c ≤ L
    · have hg₁c : g₁ c = E * (‖klS m m c‖ / c) := by
        simp only [hg₁]; rw [if_pos ⟨hc0, hcL, hRc⟩]
      have hpsi_c : ‖psiK wB K x‖ ≤ E := by
        refine (hlarge x hx0).trans ?_
        have hsx : Real.sqrt x = s / Real.sqrt c := by
          rw [hx, Real.sqrt_div' _ hcr.le]
        have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcr
        rw [hsx, hE, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hs0.le
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hcL)) (by positivity)
      calc ‖klS m m c‖ / c * ‖psiK wB K x‖ ≤ ‖klS m m c‖ / c * E :=
            mul_le_mul_of_nonneg_left hpsi_c hkl0
        _ = g₁ c := by rw [hg₁c]; ring
        _ ≤ g₁ c + D * (1 / (c : ℝ)) ^ 2 := le_add_of_nonneg_right hg2nn
    · push Not at hcL
      have hkl1 : ‖klS m m c‖ / c ≤ 1 := by rw [div_le_one hcr]; exact norm_klS_le _ _ _
      have hxK : x / (K : ℝ) ^ 2 = X / c := by rw [hx, hX]; field_simp
      have hXc : X / c ≤ 1 / u := by
        rw [div_le_div_iff₀ hcr hu, one_mul]
        have : (L : ℝ) < c := by exact_mod_cast hcL
        linarith
      have hpow : (X / c) ^ A ≤ X ^ 2 * (1 / u) ^ (A - 2) * (1 / (c : ℝ)) ^ 2 := by
        have e : (X / c) ^ A = (X / c) ^ 2 * (X / c) ^ (A - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [e]
        have h1 : (X / c) ^ (A - 2) ≤ (1 / u) ^ (A - 2) :=
          pow_le_pow_left₀ (by positivity) hXc _
        have h2 : (X / c) ^ 2 = X ^ 2 * (1 / (c : ℝ)) ^ 2 := by
          rw [div_eq_mul_one_div, mul_pow]
        rw [h2]
        calc X ^ 2 * (1 / (c : ℝ)) ^ 2 * (X / c) ^ (A - 2)
            ≤ X ^ 2 * (1 / (c : ℝ)) ^ 2 * (1 / u) ^ (A - 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = X ^ 2 * (1 / u) ^ (A - 2) * (1 / (c : ℝ)) ^ 2 := by ring
      calc ‖klS m m c‖ / c * ‖psiK wB K x‖ ≤ 1 * (CA * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A) :=
            mul_le_mul hkl1 (hpsi x hx0) (norm_nonneg _) zero_le_one
        _ = CA * (K : ℝ) ^ 2 * (X / c) ^ A := by rw [one_mul, hxK]
        _ ≤ CA * (K : ℝ) ^ 2 * (X ^ 2 * (1 / u) ^ (A - 2) * (1 / (c : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = D * (1 / (c : ℝ)) ^ 2 := by rw [hD]; ring
        _ ≤ g₁ c + D * (1 / (c : ℝ)) ^ 2 := le_add_of_nonneg_left hg1nn
  · rw [if_neg hc, norm_zero]
    exact add_nonneg hg1nn hg2nn

lemma small_aux {R m K : ℕ} {d : ℝ} (hR : 0 < R) (hm : 0 < m) (hK : 1 ≤ K) (hd0 : 0 < d)
    (hd1 : d ≤ 1 / 4) : ((m : ℝ) + 1) ^ (2 * d) ≤ 2 * (((R : ℝ) * m * K) ^ d) ^ 2 := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (m : ℝ) + 1 ≤ 2 * ((R : ℝ) * m * K) := by
    have hRK : 1 ≤ (R : ℝ) * K := one_le_mul_of_one_le_of_one_le hRr hKr
    have : (m : ℝ) ≤ R * m * K := by
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * ((R : ℝ) * K) := mul_le_mul_of_nonneg_left hRK (by linarith)
        _ = R * m * K := by ring
    linarith
  calc ((m : ℝ) + 1) ^ (2 * d) ≤ (2 * ((R : ℝ) * m * K)) ^ (2 * d) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (2 : ℝ) ^ (2 * d) * (((R : ℝ) * m * K) ^ d) ^ 2 := by
        have e : ((R : ℝ) * m * K) ^ (2 * d) = (((R : ℝ) * m * K) ^ d) ^ 2 := by
          rw [show 2 * d = d * ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul_natCast (by positivity) d 2]
        rw [Real.mul_rpow (by norm_num) (by positivity), e]
    _ ≤ 2 * (((R : ℝ) * m * K) ^ d) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2 : ℝ) ^ (2 * d) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2

lemma fixed_small (Mo : SpecModel) {d CW N₀ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 4) (hCW : 0 < CW)
    (hW' : ∀ (R m k : ℕ), 0 < R → 0 < m → Mo.hol R {(m : ℤ)} one k ≤
      CW * ((k : ℝ) + 1) * ((R : ℝ) * m) ^ d * (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R))
    (hN₀ : 1 ≤ N₀) (R m K : ℕ) (hR : 0 < R) (hm : 0 < m) (hK : 1 ≤ K)
    (hsmall : (K : ℝ) ^ 2 ≤ N₀ * ((m : ℝ) + 1) ^ (2 * d)) :
    ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k ≤
      4 * CW * N₀ * ((K : ℝ) ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
        (((R : ℝ) * m * K) ^ d) ^ 3 := by
  set G : ℝ := Real.sqrt ((Nat.gcd R m : ℝ) * m) / R with hG
  set V : ℝ := ((R : ℝ) * m * K) ^ d with hV
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hG0 : 0 ≤ G := by positivity
  have hRmK : 1 ≤ (R : ℝ) * m * K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hmr) hKr
  have hV1 : 1 ≤ V := Real.one_le_rpow hRmK hd0.le
  have hQV : ((R : ℝ) * m) ^ d ≤ V :=
    Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hKr) hd0.le
  have hQ0 : 0 ≤ ((R : ℝ) * m) ^ d := by positivity
  have hterm : ∀ k ∈ Finset.Ico K (2 * K),
      Mo.hol R {(m : ℤ)} one k ≤ CW * (2 * (K : ℝ) * V) * (1 + G) := by
    intro k hk
    have hk2 : k + 1 ≤ 2 * K := by rw [Finset.mem_Ico] at hk; omega
    have hk2r : (k : ℝ) + 1 ≤ 2 * (K : ℝ) := by exact_mod_cast hk2
    refine (hW' R m k hR hm).trans ?_
    have h1 : ((k : ℝ) + 1) * ((R : ℝ) * m) ^ d ≤ 2 * (K : ℝ) * V :=
      mul_le_mul hk2r hQV hQ0 (by positivity)
    calc CW * ((k : ℝ) + 1) * ((R : ℝ) * m) ^ d * (1 + G)
        = CW * (((k : ℝ) + 1) * ((R : ℝ) * m) ^ d) * (1 + G) := by ring
      _ ≤ CW * (2 * (K : ℝ) * V) * (1 + G) := by gcongr
  have hV2 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
  have hNV : 1 ≤ 2 * N₀ * V ^ 2 := by
    have : 1 ≤ N₀ * V ^ 2 := one_le_mul_of_one_le_of_one_le hN₀ hV2
    linarith
  have hK2G : (K : ℝ) ^ 2 * G ≤ 2 * N₀ * V ^ 2 * G := by
    have h1 := small_aux hR hm hK hd0 hd1
    have : (K : ℝ) ^ 2 ≤ 2 * N₀ * V ^ 2 := by
      calc (K : ℝ) ^ 2 ≤ N₀ * ((m : ℝ) + 1) ^ (2 * d) := hsmall
        _ ≤ N₀ * (2 * V ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 2 * N₀ * V ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right this hG0
  have hK2 : (K : ℝ) ^ 2 ≤ 2 * N₀ * V ^ 2 * (K : ℝ) ^ 2 :=
    le_mul_of_one_le_left (by positivity) hNV
  calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k
      ≤ ∑ k ∈ Finset.Ico K (2 * K), CW * (2 * (K : ℝ) * V) * (1 + G) := Finset.sum_le_sum hterm
    _ = 2 * CW * V * ((K : ℝ) ^ 2 + (K : ℝ) ^ 2 * G) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * K - K = K by omega]
        ring
    _ ≤ 2 * CW * V * (2 * N₀ * V ^ 2 * (K : ℝ) ^ 2 + 2 * N₀ * V ^ 2 * G) :=
        mul_le_mul_of_nonneg_left (add_le_add hK2 hK2G) (by positivity)
    _ = 4 * CW * N₀ * ((K : ℝ) ^ 2 + G) * V ^ 3 := by ring

lemma large_aux1 {K2 L g m u : ℝ} (hK2 : 0 ≤ K2) (hg : 0 ≤ g) (hgm : g ≤ m) (hm : 0 < m)
    (hu : 0 ≤ u) (hLK : K2 * L ≤ K2 + 4 * Real.pi * m * u) :
    K2 * L * Real.sqrt g / Real.sqrt (4 * Real.pi * m) ≤ K2 + 4 * u * Real.sqrt (g * m) := by
  set s := Real.sqrt (4 * Real.pi * m) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hss : s ^ 2 = 4 * Real.pi * m := Real.sq_sqrt (by positivity)
  have hm4 : m ≤ 4 * Real.pi * m :=
    le_mul_of_one_le_left hm.le (by linarith [Real.pi_gt_three])
  have hgs : Real.sqrt g ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hsg : s * Real.sqrt g ≤ 4 * Real.sqrt (g * m) := by
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hgm0 : 0 ≤ g * m := by positivity
    have h4 : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_d2]
    have hle : 4 * Real.pi * m * g ≤ 16 * (g * m) := by
      calc 4 * Real.pi * m * g = (4 * Real.pi) * (g * m) := by ring
        _ ≤ 16 * (g * m) := mul_le_mul_of_nonneg_right h4 hgm0
    calc s * Real.sqrt g = Real.sqrt (4 * Real.pi * m * g) := by
          rw [hs, ← Real.sqrt_mul (by positivity)]
      _ ≤ Real.sqrt (16 * (g * m)) := Real.sqrt_le_sqrt hle
      _ = 4 * Real.sqrt (g * m) := by rw [Real.sqrt_mul (by norm_num), h16]
  rw [div_le_iff₀ hs0]
  calc K2 * L * Real.sqrt g ≤ (K2 + 4 * Real.pi * m * u) * Real.sqrt g :=
        mul_le_mul_of_nonneg_right hLK (Real.sqrt_nonneg _)
    _ = K2 * Real.sqrt g + u * (s * (s * Real.sqrt g)) := by
        rw [← mul_assoc s s, ← sq, hss]; ring
    _ ≤ K2 * s + u * (s * (4 * Real.sqrt (g * m))) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hgs hK2)
        apply mul_le_mul_of_nonneg_left _ hu
        exact mul_le_mul_of_nonneg_left hsg hs0.le
    _ = (K2 + 4 * u * Real.sqrt (g * m)) * s := by ring

lemma large_aux2 {R m K L d : ℝ} (hR : 1 ≤ R) (hm : 1 ≤ m) (hK : 1 ≤ K) (hd0 : 0 < d)
    (hd1 : d ≤ 1) (hL : L + 1 ≤ 15 * m) (hL0 : 0 ≤ L) :
    (R * m * (L + 1)) ^ d ≤ 15 * ((R * m * K) ^ d) ^ 2 := by
  have h1 : R * m * (L + 1) ≤ 15 * (R * m * K) ^ 2 := by
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have hRK : 1 ≤ R * K ^ 2 := one_le_mul_of_one_le_of_one_le hR hK2
    have hmm : m ≤ R * m * K ^ 2 := by
      calc m = m * 1 := by ring
        _ ≤ m * (R * K ^ 2) := mul_le_mul_of_nonneg_left hRK (by linarith)
        _ = R * m * K ^ 2 := by ring
    calc R * m * (L + 1) ≤ R * m * (15 * m) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 15 * (R * m) * m := by ring
      _ ≤ 15 * (R * m) * (R * m * K ^ 2) := mul_le_mul_of_nonneg_left hmm (by positivity)
      _ = 15 * (R * m * K) ^ 2 := by ring
  calc (R * m * (L + 1)) ^ d ≤ (15 * (R * m * K) ^ 2) ^ d :=
        Real.rpow_le_rpow (by positivity) h1 hd0.le
    _ = (15 : ℝ) ^ d * ((R * m * K) ^ d) ^ 2 := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_pow_comm (by positivity)]
    _ ≤ 15 * ((R * m * K) ^ d) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (15 : ℝ) ^ d ≤ 15 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
          _ = 15 := Real.rpow_one 15

lemma large_final {K G V u C₁ Kw CA Z₂ S T1 T2 : ℝ}
    (hK : 1 ≤ K) (hG : 0 ≤ G) (hV : 1 ≤ V) (huV : u ≤ V) (hu : 0 ≤ u)
    (hC₁ : 0 < C₁) (hKw : 0 < Kw) (hCA : 0 < CA) (hZ : 0 ≤ Z₂)
    (hS : S ≤ 12 * K ^ 2 + 2 * Real.pi * (T1 + T2))
    (hT1 : T1 ≤ 15 * C₁ * Kw * V ^ 2 * (K ^ 2 + 4 * u * G))
    (hT2 : T2 ≤ 16 * Real.pi ^ 2 * CA * K ^ 2 * Z₂) :
    S ≤ (12 + 480 * C₁ * Kw + 2048 * CA * Z₂) * (K ^ 2 + G) * V ^ 3 := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
  set Q := K ^ 2 + G with hQ
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hQ1 : 1 ≤ Q := by linarith
  have hV3 : 1 ≤ V ^ 3 := one_le_pow₀ hV
  have hQV : Q ≤ Q * V ^ 3 := le_mul_of_one_le_right (by linarith) hV3
  have p1 : 12 * K ^ 2 ≤ 12 * (Q * V ^ 3) := by linarith
  have hKu : K ^ 2 + 4 * u * G ≤ 4 * V * Q := by
    have a1 : K ^ 2 ≤ 4 * V * K ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
    have a2 : u * G ≤ V * G := mul_le_mul_of_nonneg_right huV hG
    have e : 4 * V * Q = 4 * V * K ^ 2 + 4 * (V * G) := by rw [hQ]; ring
    rw [e]
    linarith
  have hV0 : 0 ≤ V := by linarith
  have p2 : 2 * Real.pi * T1 ≤ 480 * C₁ * Kw * (Q * V ^ 3) := by
    have h0 : 0 ≤ 15 * C₁ * Kw * V ^ 2 := by positivity
    calc 2 * Real.pi * T1 ≤ 2 * Real.pi * (15 * C₁ * Kw * V ^ 2 * (K ^ 2 + 4 * u * G)) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ ≤ 2 * 4 * (15 * C₁ * Kw * V ^ 2 * (4 * V * Q)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num))
            (mul_le_mul_of_nonneg_left hKu h0) _ (by norm_num)
          positivity
      _ = 480 * C₁ * Kw * (Q * V ^ 3) := by ring
  have p3 : 2 * Real.pi * T2 ≤ 2048 * CA * Z₂ * (Q * V ^ 3) := by
    have hKQ : K ^ 2 ≤ Q * V ^ 3 := by linarith
    have hpi3 : Real.pi ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hpi0.le hpi 3
    calc 2 * Real.pi * T2 ≤ 2 * Real.pi * (16 * Real.pi ^ 2 * CA * K ^ 2 * Z₂) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
      _ = 32 * Real.pi ^ 3 * (CA * Z₂) * K ^ 2 := by ring
      _ ≤ 32 * 4 ^ 3 * (CA * Z₂) * (Q * V ^ 3) := by
          apply mul_le_mul _ hKQ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi3 (by norm_num))
            (by positivity)
      _ = 2048 * CA * Z₂ * (Q * V ^ 3) := by ring
  have e1 : 2 * Real.pi * (T1 + T2) = 2 * Real.pi * T1 + 2 * Real.pi * T2 := by ring
  have e2 : (12 + 480 * C₁ * Kw + 2048 * CA * Z₂) * Q * V ^ 3 =
      12 * (Q * V ^ 3) + 480 * C₁ * Kw * (Q * V ^ 3) + 2048 * CA * Z₂ * (Q * V ^ 3) := by ring
  rw [e2]
  linarith

set_option maxHeartbeats 800000 in

lemma fixed_large (Mo : SpecModel) (hP : HolPeterssonCoherent Mo) {d C₁ CA Kw : ℝ} {A : ℕ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 4) (hA2 : 2 ≤ A) (hAd : 2 / d ^ 2 ≤ ((A - 2 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hCA : 0 < CA) (hKw : 0 < Kw)
    (hlarge : ∀ K : ℕ, 5 ≤ K → ∀ x : ℝ, 0 < x → ‖psiK wB K x‖ ≤ C₁ * (K : ℝ) ^ 2 / Real.sqrt x)
    (hpsi : ∀ K : ℕ, 8 * A + 8 ≤ K → ∀ x : ℝ, 0 < x →
      ‖psiK wB K x‖ ≤ CA * (K : ℝ) ^ 2 * (x / (K : ℝ) ^ 2) ^ A)
    (hWS : ∀ (R m L : ℕ), 0 < R → 0 < m →
      WS R m L ≤ Kw * ((R : ℝ) * m * (L + 1)) ^ d * Real.sqrt (Exc.gR R m * L) / R)
    (R m K : ℕ) (hR : 0 < R) (hm : 0 < m) (hK : 8 * A + 8 ≤ K) (hmK : ((m : ℝ) + 1) ^ d ≤ K) :
    ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k ≤
      (12 + 480 * C₁ * Kw + 2048 * CA * ∑' c : ℕ, (1 / (c : ℝ)) ^ 2) *
        ((K : ℝ) ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) * (((R : ℝ) * m * K) ^ d) ^ 3 := by
  have hK5 : 5 ≤ K := by omega
  have hKpos : 0 < K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hK0 : (0 : ℝ) < K := by linarith
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set u : ℝ := (K : ℝ) ^ d with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hKr hd0.le
  have huK : u ≤ K := by
    calc u ≤ (K : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKr (by linarith)
      _ = K := Real.rpow_one _
  set X : ℝ := 4 * Real.pi * m / (K : ℝ) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨L, hL1, hXL, hLX⟩ := exists_level (X * u) (by positivity)
  set Z₂ : ℝ := ∑' c : ℕ, (1 / (c : ℝ)) ^ 2 with hZ₂
  have hZ₂0 : 0 ≤ Z₂ := tsum_nonneg fun c => by positivity
  set g : ℝ := (Nat.gcd R m : ℝ) with hg
  set G : ℝ := Real.sqrt (g * m) / R with hG
  set V : ℝ := ((R : ℝ) * m * K) ^ d with hV
  set s : ℝ := Real.sqrt (4 * Real.pi * m) with hs
  set T1 : ℝ := C₁ * (K : ℝ) ^ 2 * Real.sqrt L / s * WS R m L with hT1
  set T2 : ℝ := CA * (K : ℝ) ^ 2 * X ^ 2 * (1 / u) ^ (A - 2) * Z₂ with hT2
  have hser : ‖cSer wB R K m m‖ ≤ T1 + T2 :=
    cSer_mass_bound R K A L m hm hKpos hA2 C₁ CA hC₁ hCA (hlarge K hK5) (hpsi K hK) u
      (by linarith) hXL
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hblk := block_le_cSer Mo hP R {(m : ℤ)} one K hR hK5
    (fun n hn => by rw [Finset.mem_singleton] at hn; rw [hn]; exact hm0) (T1 + T2)
    (fun m' hm' n hn => by
      rw [Finset.mem_singleton] at hm' hn
      rw [hm', hn]
      exact hser)
  have hl2 : l2 {(m : ℤ)} one = 1 := by simp [l2, one]
  have hsum1 : (∑ n ∈ ({(m : ℤ)} : Finset ℤ), ‖one n‖) = 1 := by simp [one]
  have hS : ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k ≤
      12 * (K : ℝ) ^ 2 + 2 * Real.pi * (T1 + T2) := by
    refine hblk.trans_eq ?_
    rw [hl2, hsum1]
    ring

  have hg0 : 0 ≤ g := by positivity
  have hgm : g ≤ m := by rw [hg]; exact_mod_cast Nat.gcd_le_right R hm
  have hXu : X * u ≤ 4 * Real.pi * m := by
    have hK2 : u ≤ (K : ℝ) ^ 2 := huK.trans (by nlinarith)
    calc X * u ≤ X * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hK2 hX0
      _ = 4 * Real.pi * m := by rw [hX]; field_simp
  have hL15 : (L : ℝ) + 1 ≤ 15 * m := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h1 : 4 * Real.pi * m ≤ 12.6 * m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hQ := large_aux2 hRr hmr hKr hd0 (by linarith) hL15 (by positivity)
  have hLK : (K : ℝ) ^ 2 * L ≤ (K : ℝ) ^ 2 + 4 * Real.pi * m * u := by
    have h1 := mul_le_mul_of_nonneg_left hLX (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
    have e : (K : ℝ) ^ 2 * (1 + X * u) = (K : ℝ) ^ 2 + 4 * Real.pi * m * u := by
      rw [hX]; field_simp
    linarith
  have haux1 := large_aux1 (K2 := (K : ℝ) ^ 2) (L := (L : ℝ)) (u := u) (by positivity) hg0 hgm
    (by linarith) (by linarith) hLK
  have hWSm : WS R m L ≤ Kw * ((R : ℝ) * m * (L + 1)) ^ d * Real.sqrt (g * L) / R :=
    hWS R m L hR hm
  have hT1b : T1 ≤ 15 * C₁ * Kw * V ^ 2 * ((K : ℝ) ^ 2 + 4 * u * G) := by
    have hE0 : 0 ≤ C₁ * (K : ℝ) ^ 2 * Real.sqrt L / s := by positivity
    have hsL : Real.sqrt (L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt (by positivity)
    calc T1 ≤ C₁ * (K : ℝ) ^ 2 * Real.sqrt L / s *
          (Kw * ((R : ℝ) * m * (L + 1)) ^ d * Real.sqrt (g * L) / R) :=
          mul_le_mul_of_nonneg_left hWSm hE0
      _ = C₁ * Kw * ((R : ℝ) * m * (L + 1)) ^ d *
            ((K : ℝ) ^ 2 * (Real.sqrt L * Real.sqrt L) * Real.sqrt g / s) / R := by
          rw [Real.sqrt_mul hg0]; ring
      _ = C₁ * Kw * ((R : ℝ) * m * (L + 1)) ^ d * ((K : ℝ) ^ 2 * L * Real.sqrt g / s) / R := by
          rw [hsL]
      _ ≤ C₁ * Kw * (15 * V ^ 2) * ((K : ℝ) ^ 2 + 4 * u * Real.sqrt (g * m)) / R :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity))
            haux1 (by positivity) (by positivity)) (by positivity)
      _ = 15 * C₁ * Kw * V ^ 2 * ((K : ℝ) ^ 2 / R + 4 * u * G) := by rw [hG]; ring
      _ ≤ 15 * C₁ * Kw * V ^ 2 * ((K : ℝ) ^ 2 + 4 * u * G) :=
          mul_le_mul_of_nonneg_left (add_le_add (div_le_self (by positivity) hRr) le_rfl)
            (by positivity)

  have hmu : (m : ℝ) ^ 2 ≤ u ^ (A - 2) := by
    have h1 : (m : ℝ) + 1 ≤ (K : ℝ) ^ d⁻¹ := by
      calc (m : ℝ) + 1 = (((m : ℝ) + 1) ^ d) ^ d⁻¹ :=
            (Real.rpow_rpow_inv (by positivity) hd0.ne').symm
        _ ≤ (K : ℝ) ^ d⁻¹ := Real.rpow_le_rpow (by positivity) hmK (by positivity)
    have h2 : d⁻¹ * ((2 : ℕ) : ℝ) ≤ d * ((A - 2 : ℕ) : ℝ) := by
      have e : d⁻¹ * ((2 : ℕ) : ℝ) = d * (2 / d ^ 2) := by
        push_cast; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hAd hd0.le
    calc (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ ((K : ℝ) ^ d⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (K : ℝ) ^ (d⁻¹ * ((2 : ℕ) : ℝ)) := (Real.rpow_mul_natCast hK0.le _ _).symm
      _ ≤ (K : ℝ) ^ (d * ((A - 2 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hKr h2
      _ = u ^ (A - 2) := Real.rpow_mul_natCast hK0.le _ _
  have hT2b : T2 ≤ 16 * Real.pi ^ 2 * CA * (K : ℝ) ^ 2 * Z₂ := by
    have hX4 : X ≤ 4 * Real.pi * m := by
      rw [hX]; exact div_le_self (by positivity) (one_le_pow₀ hKr)
    have hX2 : X ^ 2 ≤ 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
      calc X ^ 2 ≤ (4 * Real.pi * m) ^ 2 := pow_le_pow_left₀ hX0 hX4 2
        _ = 16 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by ring
    have hmu' : (m : ℝ) ^ 2 * (1 / u) ^ (A - 2) ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hmu
    have hu0 : 0 ≤ (1 / u) ^ (A - 2) := by positivity
    calc T2 ≤ CA * (K : ℝ) ^ 2 * (16 * Real.pi ^ 2 * (m : ℝ) ^ 2) * (1 / u) ^ (A - 2) * Z₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hX2 (by positivity)) hu0) hZ₂0
      _ = 16 * Real.pi ^ 2 * CA * (K : ℝ) ^ 2 * Z₂ * ((m : ℝ) ^ 2 * (1 / u) ^ (A - 2)) := by ring
      _ ≤ 16 * Real.pi ^ 2 * CA * (K : ℝ) ^ 2 * Z₂ * 1 :=
          mul_le_mul_of_nonneg_left hmu' (by positivity)
      _ = 16 * Real.pi ^ 2 * CA * (K : ℝ) ^ 2 * Z₂ := mul_one _
  have hRmK : 1 ≤ (R : ℝ) * m * K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hmr) hKr
  have hV1 : 1 ≤ V := Real.one_le_rpow hRmK hd0.le
  have huV : u ≤ V := Real.rpow_le_rpow hK0.le
    (le_mul_of_one_le_left hK0.le (one_le_mul_of_one_le_of_one_le hRr hmr)) hd0.le
  exact large_final hKr (by positivity) hV1 huV (by linarith) hC₁ hKw hCA hZ₂0 hS hT1b hT2b

set_option maxHeartbeats 800000 in

theorem fixedBlock (Mo : SpecModel) (hP : HolPeterssonCoherent Mo) (hW : HolPerWeightFixed Mo)
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ (R m K : ℕ), 0 < R → 0 < m → 1 ≤ K →
      ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k ≤
        C * ((K : ℝ) ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) * ((R : ℝ) * m * K) ^ δ := by
  set d : ℝ := min δ 1 / 4 with hddef
  have hmin0 : 0 < min δ 1 := lt_min hδ one_pos
  have hd0 : 0 < d := by positivity
  have hd1 : d ≤ 1 / 4 := by have := min_le_right δ 1; rw [hddef]; linarith
  have hdδ : 3 * d ≤ δ := by have := min_le_left δ 1; rw [hddef]; linarith
  obtain ⟨CW, hCW, hW'⟩ := hW d hd0
  obtain ⟨Kw, hKw, hWS⟩ := WS_le d hd0
  obtain ⟨C₁, hC₁, hlarge⟩ := psiK_large wB wB_smooth wB_supp
  set A : ℕ := ⌈2 / d ^ 2⌉₊ + 2 with hAdef
  have hA2 : 2 ≤ A := by omega
  have hAd : 2 / d ^ 2 ≤ ((A - 2 : ℕ) : ℝ) := by
    rw [show A - 2 = ⌈2 / d ^ 2⌉₊ by omega]; exact Nat.le_ceil _
  obtain ⟨CA, hCA, hpsi⟩ := psiK_bound wB wB_smooth wB_supp A
  set Z₂ : ℝ := ∑' c : ℕ, (1 / (c : ℝ)) ^ 2 with hZ₂
  have hZ₂0 : 0 ≤ Z₂ := tsum_nonneg fun c => by positivity
  set N₀ : ℝ := ((8 * A + 8 : ℕ) : ℝ) ^ 2 with hN₀
  have hN₀1 : 1 ≤ N₀ := by
    rw [hN₀]; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 8 * A + 8))
  set C₂ : ℝ := 12 + 480 * C₁ * Kw + 2048 * CA * Z₂ with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hS0 : 0 ≤ 4 * CW * N₀ := by positivity
  refine ⟨4 * CW * N₀ + C₂, by positivity, ?_⟩
  intro R m K hR hm hK
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set G : ℝ := Real.sqrt ((Nat.gcd R m : ℝ) * m) / R with hG
  have hG0 : 0 ≤ G := by positivity
  have hRmK : 1 ≤ (R : ℝ) * m * K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hmr) hKr
  have hV3 : (((R : ℝ) * m * K) ^ d) ^ 3 ≤ ((R : ℝ) * m * K) ^ δ := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hRmK (by push_cast; linarith)
  have hY0 : 0 ≤ ((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ := by positivity
  by_cases h : 8 * A + 8 ≤ K ∧ ((m : ℝ) + 1) ^ d ≤ K
  · have hb := fixed_large Mo hP hd0 hd1 hA2 hAd hC₁ hCA hKw hlarge hpsi hWS R m K hR hm h.1 h.2
    calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k
        ≤ C₂ * ((K : ℝ) ^ 2 + G) * (((R : ℝ) * m * K) ^ d) ^ 3 := hb
      _ ≤ C₂ * ((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ :=
          mul_le_mul_of_nonneg_left hV3 (by positivity)
      _ = C₂ * (((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ) := by ring
      _ ≤ (4 * CW * N₀ + C₂) * (((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ) :=
          mul_le_mul_of_nonneg_right (by linarith) hY0
      _ = (4 * CW * N₀ + C₂) * ((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ := by ring
  · have hm1 : 1 ≤ ((m : ℝ) + 1) ^ (2 * d) := Real.one_le_rpow (by linarith) (by positivity)
    have hsmall : (K : ℝ) ^ 2 ≤ N₀ * ((m : ℝ) + 1) ^ (2 * d) := by
      rcases not_and_or.mp h with h1 | h1
      · push Not at h1
        have h1' : K ≤ 8 * A + 8 := h1.le
        have : (K : ℝ) ≤ ((8 * A + 8 : ℕ) : ℝ) := by exact_mod_cast h1'
        have hK2 : (K : ℝ) ^ 2 ≤ N₀ := pow_le_pow_left₀ (by positivity) this 2
        calc (K : ℝ) ^ 2 ≤ N₀ := hK2
          _ ≤ N₀ * ((m : ℝ) + 1) ^ (2 * d) := le_mul_of_one_le_right (by linarith) hm1
      · push Not at h1
        have hK2 : (K : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ (2 * d) := by
          rw [show 2 * d = d * ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul_natCast (by positivity)]
          exact pow_le_pow_left₀ (by positivity) h1.le 2
        calc (K : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ (2 * d) := hK2
          _ ≤ N₀ * ((m : ℝ) + 1) ^ (2 * d) := le_mul_of_one_le_left (by positivity) hN₀1
    have hb := fixed_small Mo hd0 hd1 hCW hW' hN₀1 R m K hR hm hK hsmall
    calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R {(m : ℤ)} one k
        ≤ 4 * CW * N₀ * ((K : ℝ) ^ 2 + G) * (((R : ℝ) * m * K) ^ d) ^ 3 := hb
      _ ≤ 4 * CW * N₀ * ((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ :=
          mul_le_mul_of_nonneg_left hV3 (by positivity)
      _ = 4 * CW * N₀ * (((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ) := by ring
      _ ≤ (4 * CW * N₀ + C₂) * (((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ) :=
          mul_le_mul_of_nonneg_right (by linarith) hY0
      _ = (4 * CW * N₀ + C₂) * ((K : ℝ) ^ 2 + G) * ((R : ℝ) * m * K) ^ δ := by ring

theorem holCoherent_of_parts (Mo : SpecModel) (hP : HolPeterssonCoherent Mo) : HolCoherent Mo := by
  intro δ hδ
  set A : ℕ := ⌈1 / δ ^ 2⌉₊ + 2 with hAdef
  have hA2 : 2 ≤ A := by omega
  obtain ⟨CA, hCA, hpsi⟩ := psiK_bound wB wB_smooth wB_supp A
  set Z : ℝ := ∑' j : ℕ, (1 / ((j : ℝ) + 1)) ^ A with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun j => by positivity
  refine ⟨12 + 4 * Real.pi * CA * Z, ((8 * A + 8 : ℕ) : ℝ), by positivity, ?_⟩
  intro M P K I a hM hP0 hK0 hPK hclean hI
  have hKA : 8 * A + 8 ≤ K := by exact_mod_cast hK0
  have hK5 : 5 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hKpos : (0 : ℝ) < K := by linarith
  set u : ℝ := (K : ℝ) ^ δ with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hKr hδ.le
  have hu0 : 0 < u := by linarith
  have hK2d : (K : ℝ) ^ (2 - δ) = (K : ℝ) ^ 2 / u := by
    rw [Real.rpow_sub hKpos, Real.rpow_two]
  have hl2 := l2_nonneg I a
  have hpos : ∀ n ∈ I, 0 < n := fun n hn => (hI n hn).1
  set B : ℝ := CA * (K : ℝ) ^ 2 / u ^ A * Z with hBdef
  have hB : ∀ m ∈ I, ∀ n ∈ I, ‖cSer wB M K m n‖ ≤ B := by
    intro m hm n hn
    obtain ⟨hm0, hm2⟩ := hI m hm
    obtain ⟨hn0, hn2⟩ := hI n hn
    apply cSer_coh_bound M K A hM hA2 CA hCA (hpsi K hKA) u hu0 (by omega) m n hm0 hn0
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : Real.sqrt ((m : ℝ) * n) ≤ 2 * P := by
      have h1 : (m : ℝ) * n ≤ (2 * P) * (2 * P) := mul_le_mul hm2 hn2 hnr.le (by linarith)
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul_self (by linarith))
    calc 4 * Real.pi * Real.sqrt ((m : ℝ) * n) ≤ 4 * Real.pi * (2 * P) := by gcongr
      _ = 8 * Real.pi * P := by ring
      _ ≤ M * (K : ℝ) ^ (2 - δ) := hclean
      _ = M * (K : ℝ) ^ 2 / u := by rw [hK2d, mul_div_assoc]
  have hblk := block_le_cSer Mo hP M I a K hM hK5 hpos B hB
  have hcard : (∑ n ∈ I, ‖a n‖) ^ 2 ≤ 2 * P * l2 I a := by
    refine (sq_sum_le_card_mul_sum_sq (s := I) (f := fun n => ‖a n‖)).trans ?_
    exact mul_le_mul_of_nonneg_right (card_le_of_holIdx hP0 hI) hl2

  have hPu : P + 1 ≤ u ^ A := by
    have hA' : 1 / δ ^ 2 ≤ (A : ℝ) := by
      have := Nat.le_ceil (1 / δ ^ 2)
      rw [hAdef]; push_cast; linarith
    have hinv : δ⁻¹ ≤ δ * A := by
      have e : δ⁻¹ = δ * (1 / δ ^ 2) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hA' hδ.le
    calc P + 1 = ((P + 1) ^ δ) ^ δ⁻¹ := (Real.rpow_rpow_inv (by linarith) hδ.ne').symm
      _ ≤ (K : ℝ) ^ δ⁻¹ := Real.rpow_le_rpow (by positivity) hPK (by positivity)
      _ ≤ (K : ℝ) ^ (δ * A) := Real.rpow_le_rpow_of_exponent_le hKr hinv
      _ = u ^ A := by rw [Real.rpow_mul_natCast hKpos.le]
  have hPuA : (K : ℝ) ^ 2 * (P / u ^ A) ≤ (K : ℝ) ^ 2 := by
    have : P / u ^ A ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (K : ℝ) ^ 2 * (P / u ^ A) ≤ (K : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (K : ℝ) ^ 2 := mul_one _
  have hE1 : 1 ≤ ((P + 1) * K) ^ δ :=
    Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) hKr) hδ.le
  have hc0 : 0 ≤ 4 * Real.pi * CA * Z * l2 I a := by positivity
  calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol M I a k
      ≤ 12 * (K : ℝ) ^ 2 * l2 I a + 2 * Real.pi * B * (∑ n ∈ I, ‖a n‖) ^ 2 := hblk
    _ ≤ 12 * (K : ℝ) ^ 2 * l2 I a + 2 * Real.pi * B * (2 * P * l2 I a) := by
        have : 0 ≤ 2 * Real.pi * B := by positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard this)
    _ = 12 * (K : ℝ) ^ 2 * l2 I a + (4 * Real.pi * CA * Z * l2 I a) * ((K : ℝ) ^ 2 * (P / u ^ A)) := by
        rw [hBdef]; ring
    _ ≤ 12 * (K : ℝ) ^ 2 * l2 I a + (4 * Real.pi * CA * Z * l2 I a) * (K : ℝ) ^ 2 :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hPuA hc0)
    _ = (12 + 4 * Real.pi * CA * Z) * (K : ℝ) ^ 2 * 1 * l2 I a := by ring
    _ ≤ (12 + 4 * Real.pi * CA * Z) * (K : ℝ) ^ 2 * ((P + 1) * K) ^ δ * l2 I a := by
        gcongr

set_option maxHeartbeats 800000 in

theorem massFixedHol_of_parts (Mo : SpecModel) (hP : HolPeterssonCoherent Mo) (hW : HolPerWeightFixed Mo) :
    MassFixedHol Mo := by
  intro ε hε
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Cb, hCb, hB⟩ := fixedBlock Mo hP hW δ hδ
  obtain ⟨CW, hCW, hW'⟩ := hW δ hδ
  refine ⟨(CW + Cb * (2 + 2 / (δ / 2))) * 2 ^ δ, by positivity, ?_⟩
  intro R m T hR hm hT
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set g : ℝ := (Nat.gcd R m : ℝ) with hg
  have hg1 : 1 ≤ g := by rw [hg]; exact_mod_cast Nat.gcd_pos_of_pos_left m hR
  have hgm : g ≤ m := by rw [hg]; exact_mod_cast Nat.gcd_le_right R hm
  set P : ℝ := Real.sqrt (g * m) with hPdef
  have hP0 : 0 < P := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hPm : P ≤ m := by
    rw [hPdef]
    calc Real.sqrt (g * m) ≤ Real.sqrt ((m : ℝ) * m) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hgm (by positivity))
      _ = m := Real.sqrt_mul_self (by positivity)
  have hPR : 0 ≤ P / R := div_nonneg hP0.le (by linarith)
  set l : ℝ := ((R : ℝ) * m * T) ^ δ with hl
  have hRmT : 1 ≤ (R : ℝ) * m * T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hmr) hT
  have hl1 : 1 ≤ l := Real.one_le_rpow hRmT hδ.le
  have hpos : ∀ k, 0 ≤ Mo.hol R {(m : ℤ)} one k := fun k => Mo.hol_nonneg _ _ _ k
  set N := ⌊T⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  set J := Nat.log 2 N with hJdef
  have hNlt : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hJN : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hJT : (2 : ℝ) ^ J ≤ T := by
    calc (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
      _ ≤ N := by exact_mod_cast hJN
      _ ≤ T := hNT
  have hlow : Mo.hol R {(m : ℤ)} one 0 ≤ CW * (1 + P / R) * l := by
    have h0 := hW' R m 0 hR hm
    have hRm : ((R : ℝ) * m) ^ δ ≤ l :=
      Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hT) hδ.le
    calc Mo.hol R {(m : ℤ)} one 0 ≤ CW * (((0 : ℕ) : ℝ) + 1) * ((R : ℝ) * m) ^ δ *
          (1 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) := h0
      _ = CW * (1 + P / R) * ((R : ℝ) * m) ^ δ := by rw [hPdef, hg]; push_cast; ring
      _ ≤ CW * (1 + P / R) * l := mul_le_mul_of_nonneg_left hRm (mul_nonneg hCW.le (by linarith))
  have hb : ∀ j ∈ Finset.range (J + 1),
      ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Mo.hol R {(m : ℤ)} one k ≤
        Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ (δ / 2) * l := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := hB R m (2 ^ j) hR hm Nat.one_le_two_pow
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
    rw [hcast] at h
    have h2j : (2 : ℝ) ^ j ≤ T := (pow_le_pow_right₀ (by norm_num) hjJ).trans hJT
    have hlj : ((R : ℝ) * m * (2 : ℝ) ^ j) ^ δ ≤ l :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left h2j (by positivity)) hδ.le
    have hP1 : 1 ≤ ((P + 1) * (2 : ℝ) ^ j) ^ (δ / 2) :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num)))
        (by positivity)
    have hQ0 : 0 ≤ Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) :=
      mul_nonneg hCb.le (add_nonneg (by positivity) hPR)
    refine h.trans ?_
    calc Cb * (((2 : ℝ) ^ j) ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
          ((R : ℝ) * m * (2 : ℝ) ^ j) ^ δ
        = Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * ((R : ℝ) * m * (2 : ℝ) ^ j) ^ δ := by
          rw [hPdef, hg]
      _ ≤ Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * l := mul_le_mul_of_nonneg_left hlj hQ0
      _ = Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * 1 * l := by ring
      _ ≤ Cb * (((2 : ℝ) ^ j) ^ 2 + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ (δ / 2) * l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 hQ0) (by linarith)
  have hdy := dyadic_close
    (b := fun j => ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Mo.hol R {(m : ℤ)} one k)
    hδ hCW hCb hT hP0 hRr (by linarith : (0 : ℝ) ≤ l) hJT hlow hb
  have hslack : ((R : ℝ) * (P + 1) * T) ^ δ * l ≤ 2 ^ δ * ((R : ℝ) * m * T) ^ ε := by
    have h1 : (R : ℝ) * (P + 1) * T ≤ 2 * ((R : ℝ) * m * T) := by
      have h2 : P + 1 ≤ 2 * m := by linarith
      calc (R : ℝ) * (P + 1) * T ≤ (R : ℝ) * (2 * m) * T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (by linarith)
        _ = 2 * ((R : ℝ) * m * T) := by ring
    have hδδ : δ + δ = ε := by rw [hδdef]; ring
    calc ((R : ℝ) * (P + 1) * T) ^ δ * l ≤ (2 * ((R : ℝ) * m * T)) ^ δ * l :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity) (by linarith))
              (by linarith)) h1 hδ.le) (by linarith)
      _ = 2 ^ δ * (((R : ℝ) * m * T) ^ δ * ((R : ℝ) * m * T) ^ δ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hl]; ring
      _ = 2 ^ δ * ((R : ℝ) * m * T) ^ ε := by
          rw [← Real.rpow_add (by positivity), hδδ]
  have hc0 : 0 ≤ (CW + Cb * (2 + 2 / (δ / 2))) * (T ^ 2 + P / R) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity) hPR)
  calc ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Mo.hol R {(m : ℤ)} one k
      ≤ ∑ k ∈ Finset.range (2 ^ (J + 1)), Mo.hol R {(m : ℤ)} one k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (show ⌊T⌋₊ + 1 ≤ 2 ^ (J + 1) by omega))
          (fun _ _ _ => hpos _)
    _ = Mo.hol R {(m : ℤ)} one 0 + ∑ j ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Mo.hol R {(m : ℤ)} one k := sum_range_two_pow _ J
    _ ≤ (CW + Cb * (2 + 2 / (δ / 2))) * (T ^ 2 + P / R) * ((R : ℝ) * (P + 1) * T) ^ δ * l := hdy
    _ = (CW + Cb * (2 + 2 / (δ / 2))) * (T ^ 2 + P / R) * (((R : ℝ) * (P + 1) * T) ^ δ * l) := by
        ring
    _ ≤ (CW + Cb * (2 + 2 / (δ / 2))) * (T ^ 2 + P / R) * (2 ^ δ * ((R : ℝ) * m * T) ^ ε) :=
        mul_le_mul_of_nonneg_left hslack hc0
    _ = (CW + Cb * (2 + 2 / (δ / 2))) * 2 ^ δ *
          (T ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) * ((R : ℝ) * m * T) ^ ε := by
        rw [hPdef, hg]; ring

end BlueMod.FI.Sieve
end

