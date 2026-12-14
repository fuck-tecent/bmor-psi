import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SingleLevelKloosterman
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughDispersion





















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion

open Finset MeasureTheory Set Filter
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial Erdos287.DoubleHeight
open Erdos287.SpectralProbe Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Erdos287.ClassicalDI.IntervalMean Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.PairPrimeMoment
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
open scoped BigOperators Topology ComplexConjugate SchwartzMap FourierTransform

noncomputable section



lemma fourierChar_smul_eq_phase (x : ℝ) (z : ℂ) :
    Real.fourierChar x • z = Additive.phase x * z := by
  rw [Circle.smul_def, Real.fourierChar_apply]
  unfold Additive.phase
  congr 2
  push_cast
  ring

lemma phase_eq_eC (x : ℝ) : Additive.phase x = SwitchSqrt.eC x := by
  unfold Additive.phase SwitchSqrt.eC
  congr 1
  push_cast
  ring

lemma stdAddChar_intCast_eq_phase {q : ℕ} [NeZero q] (x : ℤ) :
    ZMod.stdAddChar (x : ZMod q) = Additive.phase ((x : ℝ) / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe]
  unfold Additive.phase
  congr 1
  push_cast
  ring

lemma star_phase (x : ℝ) : star (Additive.phase x) = Additive.phase (-x) := by
  unfold Additive.phase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

lemma star_geometricMellinPhase (t x : ℝ) :
    star (geometricMellinPhase t x) = geometricMellinPhase (-t) x := by
  unfold geometricMellinPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]


def klSum (c : ℕ) (ℓ m : ℤ) (r₂ : ℕ) : ℂ :=
  if hc : 0 < c then
    letI : NeZero c := ⟨hc.ne'⟩
    Kloosterman.sum c (ℓ : ZMod c) ((m : ZMod c) * (r₂ : ZMod c)⁻¹)
  else 0

lemma klSum_eq {c : ℕ} [NeZero c] (ℓ m : ℤ) (r₂ : ℕ) :
    klSum c ℓ m r₂ = Kloosterman.sum c (ℓ : ZMod c) ((m : ZMod c) * (r₂ : ZMod c)⁻¹) := by
  unfold klSum
  simp only [NeZero.pos c, ↓reduceDIte]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : Continuous (fun y => f a y + ∑ i ∈ s, f i y) := Continuous.add hfa hfs
    simpa only [Finset.sum_cons] using hadd

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun y => ∑ i ∈ s, f i y) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hadd : Integrable (fun y => f a y + ∑ i ∈ s, f i y) μ := hfa.add hfs
    simpa only [Finset.sum_cons] using hadd

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {μ : MeasureTheory.Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ y, ∑ i ∈ s, f i y ∂μ) = ∑ i ∈ s, ∫ y, f i y ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs : Integrable (fun y => ∑ i ∈ s, f i y) μ :=
      integrable_finset_sum_aux s f fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    rw [MeasureTheory.integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

lemma shiftedFT (f : 𝓢(ℝ, ℂ)) (a w : ℝ) :
    (𝓕 (Poisson.translate f a)) w = Real.fourierChar (a * w) • (𝓕 f) w := by
  have he := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (f : ℝ → ℂ) a) w
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_real_eq, Real.fourier_real_eq]
  simpa only [Fourier.fourierIntegral_def, Function.comp_apply,
    Poisson.translate_apply, add_comm a] using he

theorem shiftedPP {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 < A)
    (θ : ℝ) (b : ZMod q) :
    (∑' z : ℤ, if IsUnit (z : ZMod q) then
      ZMod.stdAddChar (b * (z : ZMod q)⁻¹) * f (((z : ℝ) + (q : ℝ) * θ) / A) else 0) =
      (A / (q : ℝ)) • ∑' h : ℤ,
        (Real.fourierChar ((h : ℝ) * θ) • (𝓕 f) ((A / (q : ℝ)) * (h : ℝ))) *
          Kloosterman.sum q (h : ZMod q) b := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have he := DIPoisson.rescaled_reciprocal_poisson (Poisson.translate f ((q : ℝ) * θ / A)) hA b
  have h1 (z : ℤ) : (q : ℝ) * θ / A + (z : ℝ) / A = ((z : ℝ) + (q : ℝ) * θ) / A := by ring
  have h2 (h : ℤ) : (q : ℝ) * θ / A * (A / (q : ℝ) * (h : ℝ)) = (h : ℝ) * θ := by
    field_simp [hA.ne', hq.ne']
  simp_rw [Poisson.translate_apply, h1, shiftedFT, h2] at he
  exact he

lemma summable_norm_shiftedPP_rhs {q : ℕ} [NeZero q] (f : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 < A)
    (θ : ℝ) (b : ZMod q) :
    Summable (fun h : ℤ =>
      ‖(Real.fourierChar ((h : ℝ) * θ) • (𝓕 f) ((A / (q : ℝ)) * (h : ℝ))) *
        Kloosterman.sum q (h : ZMod q) b‖) := by
  have hs := DIPoisson.summable_norm_rescaled_frequency f hA b
  refine hs.congr fun h => ?_
  rw [norm_mul, norm_mul, fourierChar_smul_eq_phase, norm_mul]
  have hph : ‖Additive.phase ((h : ℝ) * θ)‖ = 1 := by
    unfold Additive.phase
    rw [Complex.norm_exp_I_mul_ofReal]
  rw [hph, one_mul]

lemma wave12_affine (f : 𝓢(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) (w : ℝ) :
    (𝓕 f) (w / t) = t • ∫ y : ℝ, Real.fourierChar (-(y * w)) • f (t * y) := by
  have h := Poisson.fourier_dilate f ht w
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq] at h
  simp only [Poisson.dilate_apply] at h
  rw [h, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]





def cWeight (t : ℝ) : ℝ :=
  if 0 < t then 4 * DICutoff.phi DICutoff.order t / t else 0

lemma cWeight_nonneg (t : ℝ) : 0 ≤ cWeight t := by
  unfold cWeight
  split_ifs with ht
  · exact div_nonneg (mul_nonneg (by norm_num) (DICutoff.phi_bounds _ _).1) ht.le
  · exact le_rfl

lemma cWeight_ge_one_of_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 4) : 1 ≤ cWeight t := by
  unfold cWeight
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  simp only [htpos, ↓reduceIte]
  rw [DICutoff.phi_eq_one ht, mul_one]
  exact (one_le_div htpos).mpr ht.2

lemma cWeight_eq_zero_left {t : ℝ} (ht : t ≤ 1 / 2) : cWeight t = 0 := by
  unfold cWeight
  split_ifs with hpos
  · rw [DICutoff.phi_eq_zero_left ht]; ring
  · rfl

lemma cWeight_eq_zero_right {t : ℝ} (ht : 5 ≤ t) : cWeight t = 0 := by
  unfold cWeight
  split_ifs with hpos
  · rw [DICutoff.phi_eq_zero_right ht]; ring
  · rfl

lemma cWeight_le_eight (t : ℝ) : cWeight t ≤ 8 := by
  by_cases ht : t ≤ 1 / 2
  · rw [cWeight_eq_zero_left ht]; norm_num
  · push Not at ht
    have htpos : 0 < t := by linarith
    unfold cWeight
    simp only [htpos, ↓reduceIte]
    have hphi : DICutoff.phi DICutoff.order t ≤ 1 := (DICutoff.phi_bounds _ _).2
    calc 4 * DICutoff.phi DICutoff.order t / t
        ≤ 4 * 1 / (1 / 2 : ℝ) := div_le_div₀ (by norm_num) (by linarith) (by norm_num) ht.le
      _ = 8 := by norm_num




theorem cWeight_mul_div_eq_wave12 {c B : ℕ} (hc : 0 < c) (hB : 0 < B)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D) (ℓ : ℤ) (θ : ℝ) :
    (cWeight ((c : ℝ) / C) : ℂ) *
      (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (Real.fourierChar ((ℓ : ℝ) * θ) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)))) =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          ((C / (c : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((c : ℝ) / C) *
          DICutoff.schwartzPhi DICutoff.order (y * ((c : ℝ) / C)) *
          Additive.phase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set t : ℝ := (c : ℝ) / C
  have ht : 0 < t := div_pos hcR hC
  by_cases hφ0 : DICutoff.phi DICutoff.order t = 0
  · have hcw : cWeight t = 0 := by unfold cWeight; simp only [ht, ↓reduceIte, hφ0]; ring
    have hsp : DICutoff.schwartzPhi DICutoff.order t = 0 := by
      rw [DICutoff.schwartzPhi_apply, hφ0, Complex.ofReal_zero]
    simp [hcw, hsp]
  · have hsupp := DICutoff.support_phi_subset DICutoff.order hφ0
    set w : ℝ := D * (ℓ : ℝ) / ((B : ℝ) * C)
    have harg : ((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) = w / t := by
      dsimp only [w, t]; field_simp [hBR.ne', hcR.ne', hC.ne']
    rw [harg, wave12_affine (DICutoff.schwartzPhi DICutoff.order) ht w]
    have hcw : cWeight t = 4 * DICutoff.phi DICutoff.order t / t := by
      unfold cWeight; simp only [ht, ↓reduceIte]
    have hsupp_y : ∀ y : ℝ, y ∉ Set.Icc ((1 : ℝ) / 10) 10 →
        Real.fourierChar (-(y * w)) • DICutoff.schwartzPhi DICutoff.order (t * y) = 0 := by
      intro y hy
      have hty : DICutoff.phi DICutoff.order (t * y) = 0 := by
        rcases lt_or_ge y ((1 : ℝ) / 10) with hlt | hge
        · have hle : t * y ≤ 1 / 2 := by
            by_cases hy0 : y ≤ 0
            · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hy0).trans (by norm_num)
            · push Not at hy0
              calc t * y ≤ 5 * y := mul_le_mul_of_nonneg_right hsupp.2 hy0.le
                _ ≤ 5 * (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hlt.le (by norm_num)
                _ = 1 / 2 := by norm_num
          exact DICutoff.phi_eq_zero_left hle
        · have hgt : 10 < y := lt_of_not_ge fun hle => hy ⟨hge, hle⟩
          have h5 : 5 ≤ t * y := by
            calc (5 : ℝ) = (1 / 2 : ℝ) * 10 := by norm_num
              _ ≤ t * y := mul_le_mul hsupp.1 hgt.le (by norm_num) ht.le
          exact DICutoff.phi_eq_zero_right h5
      simp [DICutoff.schwartzPhi_apply, hty]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    rw [hcw, Complex.real_smul, fourierChar_smul_eq_phase]
    simp only [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [fourierChar_smul_eq_phase, DICutoff.schwartzPhi_apply (DICutoff.order) t]
    have hph : Additive.phase ((ℓ : ℝ) * θ) * Additive.phase (-(y * w)) =
        Additive.phase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) := by
      rw [← Additive.phase_add]
      congr 1; dsimp only [w]; ring
    have hmul_ty : t * y = y * t := mul_comm t y
    rw [hmul_ty]
    have hcoeff : ((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
          (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) * ((t : ℂ))) =
        ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) * ((C / (c : ℝ) : ℝ) : ℂ) *
          (DICutoff.phi DICutoff.order t : ℂ) := by
      dsimp only [t]
      push_cast
      have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
      have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
      have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hBR.ne'
      field_simp [hCc, hcc, hBc]
    calc ((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
          (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
            (Additive.phase ((ℓ : ℝ) * θ) * ((t : ℂ) *
              (Additive.phase (-(y * w)) * DICutoff.schwartzPhi DICutoff.order (y * t)))))
        = (((4 * DICutoff.phi DICutoff.order t / t : ℝ) : ℂ) *
            (((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) * ((t : ℂ)))) *
            (Additive.phase ((ℓ : ℝ) * θ) * Additive.phase (-(y * w))) *
            DICutoff.schwartzPhi DICutoff.order (y * t) := by ring
      _ = (((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) * ((C / (c : ℝ) : ℝ) : ℂ) *
            (DICutoff.phi DICutoff.order t : ℂ)) *
            Additive.phase ((ℓ : ℝ) * (θ - D * y / ((B : ℝ) * C))) *
            DICutoff.schwartzPhi DICutoff.order (y * t) := by rw [hcoeff, hph]
      _ = _ := by ring





theorem stageA_completion
    {B r₂ c μ : ℕ} [NeZero c] (hB : 0 < B) (_hr₂ : 0 < r₂)
    (hBc : B.Coprime c)
    {D : ℝ} (hD : 0 < D) {N_d : ℕ} (hNd : 5 * D ≤ (N_d : ℝ))
    (m : ℤ) (ψ : ℕ → ℂ)
    (hψ : ∀ d : ℕ, d.Coprime c → ((B : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ)) →
      ψ d = ZMod.stdAddChar (((m : ZMod c) * (r₂ : ZMod c)⁻¹) *
        ((((d : ℤ) - (c : ℤ) * (μ : ℤ)) / (B : ℤ) : ℤ) : ZMod c)⁻¹)) :
    (∑ d ∈ (Finset.Icc (1 : ℕ) N_d).filter (fun d : ℕ => d.Coprime c ∧ ((B : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ))),
      ψ d * DICutoff.schwartzPhi DICutoff.order ((d : ℝ) / D)) =
    ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ∑' ℓ : ℤ,
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        klSum c ℓ m r₂ := by
  have hc : 0 < c := NeZero.pos c
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hA : 0 < D / (B : ℝ) := div_pos hD hBR
  let f : ℤ → ℂ := fun z =>
    if IsUnit (z : ZMod c) then
      ZMod.stdAddChar (((m : ZMod c) * (r₂ : ZMod c)⁻¹) * (z : ZMod c)⁻¹) *
        DICutoff.schwartzPhi DICutoff.order (((z : ℝ) + (c : ℝ) * ((μ : ℝ) / (B : ℝ))) / (D / (B : ℝ)))
    else 0
  let S_d : Finset ℕ := (Finset.Icc (1 : ℕ) N_d).filter
    (fun d : ℕ => d.Coprime c ∧ ((B : ℤ) ∣ (d : ℤ) - (c : ℤ) * (μ : ℤ)))
  let S_z : Finset ℤ := S_d.image (fun d : ℕ => ((d : ℤ) - (c : ℤ) * (μ : ℤ)) / (B : ℤ))
  have harg_z : ∀ z : ℤ, (((z : ℝ) + (c : ℝ) * ((μ : ℝ) / (B : ℝ))) / (D / (B : ℝ))) =
      (((c : ℤ) * (μ : ℤ) + (B : ℤ) * z : ℤ) : ℝ) / D := by
    intro z; push_cast; field_simp [hBR.ne', hD.ne']; ring
  have hBunit : IsUnit (B : ZMod c) := (ZMod.isUnit_iff_coprime B c).mpr hBc
  have hsupp : ∀ z : ℤ, z ∉ S_z → f z = 0 := by
    intro z hz
    dsimp only [f]
    rw [harg_z z]
    set dz : ℤ := (c : ℤ) * (μ : ℤ) + (B : ℤ) * z
    by_cases hrange : 1 ≤ dz ∧ dz ≤ (N_d : ℤ)
    · by_cases hu : IsUnit (z : ZMod c)
      · exfalso; apply hz
        have hdn : dz.toNat ∈ S_d := by
          have hd_cast : (dz.toNat : ℤ) = dz := Int.toNat_of_nonneg (by omega)
          have hdz_sub : (dz.toNat : ℤ) - (c : ℤ) * (μ : ℤ) = (B : ℤ) * z := by omega
          have hcop : dz.toNat.Coprime c := by
            refine (ZMod.isUnit_iff_coprime dz.toNat c).mp ?_
            have hmod : (dz.toNat : ZMod c) = (B : ZMod c) * (z : ZMod c) := by
              rw [← Int.cast_natCast dz.toNat, hd_cast]
              simp [dz]
            rw [hmod]
            exact hBunit.mul hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop, ⟨z, hdz_sub⟩⟩
        refine Finset.mem_image.mpr ⟨dz.toNat, hdn, ?_⟩
        have hd_cast : (dz.toNat : ℤ) = dz := Int.toNat_of_nonneg (by omega)
        have hsub : (dz.toNat : ℤ) - (c : ℤ) * (μ : ℤ) = (B : ℤ) * z := by omega
        rw [hsub, Int.mul_ediv_cancel_left z (by exact_mod_cast hB.ne')]
      · simp only [hu, ↓reduceIte]
    · have hphi0 : DICutoff.phi DICutoff.order ((dz : ℝ) / D) = 0 := by
        by_cases hle0 : dz ≤ 0
        · exact DICutoff.phi_eq_zero_left ((div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle0) hD.le).trans (by norm_num))
        · have hgtN : (N_d : ℤ) < dz := by omega
          have h5 : 5 ≤ (dz : ℝ) / D := by
            rw [le_div_iff₀ hD]
            exact hNd.trans (by exact_mod_cast hgtN.le)
          exact DICutoff.phi_eq_zero_right h5
      simp [DICutoff.schwartzPhi_apply, hphi0]
  have htsum_fin : (∑' z : ℤ, f z) = ∑ z ∈ S_z, f z := tsum_eq_sum hsupp
  have hsum_eq : (∑ d ∈ S_d, ψ d * DICutoff.schwartzPhi DICutoff.order ((d : ℝ) / D)) = ∑ z ∈ S_z, f z := by
    dsimp only [S_z]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨_, hdcop, ⟨z, hz⟩⟩ := Finset.mem_filter.mp hd
      have hdiv : ((d : ℤ) - (c : ℤ) * (μ : ℤ)) / (B : ℤ) = z := by
        rw [hz, Int.mul_ediv_cancel_left z (by exact_mod_cast hB.ne')]
      have hd_eq : (d : ℤ) = (c : ℤ) * (μ : ℤ) + (B : ℤ) * z := by linarith
      have hu_z : IsUnit (z : ZMod c) := by
        have hu_d : IsUnit (d : ZMod c) := (ZMod.isUnit_iff_coprime d c).mpr hdcop
        have hmod : (d : ZMod c) = (B : ZMod c) * (z : ZMod c) := by
          rw [← Int.cast_natCast d, hd_eq]
          simp
        rw [hmod] at hu_d
        exact isUnit_of_mul_isUnit_right hu_d
      dsimp only [f]
      simp only [hdiv, hu_z, ↓reduceIte]
      rw [harg_z z, ← hd_eq, Int.cast_natCast, hψ d hdcop ⟨z, hz⟩, hdiv]
    · intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨_, _, ⟨z₁, hz₁⟩⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨_, _, ⟨z₂, hz₂⟩⟩ := Finset.mem_filter.mp hd₂
      have h1 : ((d₁ : ℤ) - (c : ℤ) * (μ : ℤ)) / (B : ℤ) = z₁ := by
        rw [hz₁, Int.mul_ediv_cancel_left z₁ (by exact_mod_cast hB.ne')]
      have h2 : ((d₂ : ℤ) - (c : ℤ) * (μ : ℤ)) / (B : ℤ) = z₂ := by
        rw [hz₂, Int.mul_ediv_cancel_left z₂ (by exact_mod_cast hB.ne')]
      have hz12 : z₁ = z₂ := by dsimp only at heq; rw [← h1, ← h2, heq]
      subst hz12; omega
  have hpp := shiftedPP (q := c) (DICutoff.schwartzPhi DICutoff.order) hA ((μ : ℝ) / (B : ℝ))
    ((m : ZMod c) * (r₂ : ZMod c)⁻¹)
  rw [hsum_eq, ← htsum_fin]
  simp_rw [klSum_eq]
  simpa only [f, Complex.real_smul, div_div] using hpp





theorem zero_freq_c_sum_bound (S_c : Finset ℕ) {B r₂ : ℕ} (hB : 0 < B)
    {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hS : ∀ c ∈ S_c, 0 < c ∧ C / 2 ≤ (c : ℝ) ∧ (c : ℝ) ≤ 5 * C ∧ r₂.Coprime c)
    {m : ℤ} (hm : m ≠ 0) :
    ‖∑ c ∈ S_c,
        (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
        klSum c 0 m r₂‖ ≤
      400 * (D / (B : ℝ)) * (m.natAbs.divisors.card : ℝ) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hterm : ∀ c ∈ S_c,
      ‖(cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0 *
        klSum c 0 m r₂‖ ≤
      (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) := by
    intro c hc
    obtain ⟨hcpos, _, _, hr2c⟩ := hS c hc
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    let : NeZero c := ⟨hcpos.ne'⟩
    rw [klSum_eq, Int.cast_zero]
    have hcw : ‖cWeight ((c : ℝ) / C)‖ ≤ 8 := by
      rw [Real.norm_of_nonneg (cWeight_nonneg _)]
      exact cWeight_le_eight _
    have hft : ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0‖ ≤ 5 :=
      DICutoff.schwartzPhi_fourier_bound DICutoff.order 0
    have hram : ‖Kloosterman.sum c 0 ((m : ZMod c) * (r₂ : ZMod c)⁻¹)‖ ≤ (m.natAbs.gcd c : ℝ) := by
      rw [Nat.gcd_comm]
      exact DIZeroFrequency.ramanujan_raw_inverse_bound c m r₂ hr2c
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hD.le (mul_nonneg hBR.le hcR.le))]
    calc ‖cWeight ((c : ℝ) / C)‖ * (D / ((B : ℝ) * (c : ℝ))) *
          ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) 0‖ *
          ‖Kloosterman.sum c 0 ((m : ZMod c) * (r₂ : ZMod c)⁻¹)‖
        ≤ 8 * (D / ((B : ℝ) * (c : ℝ))) * 5 * (m.natAbs.gcd c : ℝ) := by gcongr
      _ = (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) := by ring
  have hsum_gcd := DIZeroFrequency.sum_gcd_div_le S_c hC
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.1, (hS c hc).2.2.1⟩) m.natAbs (Int.natAbs_pos.mpr hm)
  calc ‖∑ c ∈ S_c, _‖
      ≤ ∑ c ∈ S_c, (40 * (D / (B : ℝ))) * ((m.natAbs.gcd c : ℝ) / (c : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (40 * (D / (B : ℝ))) * ∑ c ∈ S_c, (m.natAbs.gcd c : ℝ) / (c : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (40 * (D / (B : ℝ))) * (10 * (m.natAbs.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_gcd (by positivity)
    _ = 400 * (D / (B : ℝ)) * (m.natAbs.divisors.card : ℝ) := by ring

private lemma summable_tail_nat_rpow {j : ℕ} (hj2 : 2 ≤ j) (L_cut : ℝ) :
    Summable (fun n : ℕ => if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(j : ℝ))) := by
    have hj1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hj1
  exact hbase.of_nonneg_of_le
    (fun n => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg _) _; exact le_rfl)
    (fun n => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tail_nat_rpow_le {j : ℕ} (hj2 : 2 ≤ j) {L_cut : ℝ} (hL : 1 ≤ L_cut) :
    (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) ≤
      2 * L_cut ^ (1 - (j : ℝ)) := by
  have hsum_nat := summable_tail_nat_rpow hj2 L_cut
  have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 1 < j)
  have hL_pos : 0 < L_cut := lt_of_lt_of_le zero_lt_one hL
  set N₀ : ℕ := ⌊L_cut⌋₊
  have hN0_gt : L_cut < ((N₀ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one L_cut
  have hN01_pos : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := lt_trans hL_pos hN0_gt
  have hsplit' : (∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) =
      ∑' k : ℕ, ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)) := by
    rw [← hsum_nat.sum_add_tsum_nat_add (N₀ + 1)]
    have h0 : (∑ n ∈ Finset.range (N₀ + 1), if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      have hle : (n : ℝ) ≤ L_cut :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans (Nat.floor_le hL_pos.le)
      simp [not_lt.mpr hle]
    rw [h0, zero_add]
    refine tsum_congr fun k => ?_
    have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
      lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
    simp only [hgt, ↓reduceIte]
  have hsum_k : Summable (fun k : ℕ => ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
    have h1 := (summable_nat_add_iff (N₀ + 1)).mpr hsum_nat
    exact h1.congr fun k => by
      have hgt : L_cut < ((k + (N₀ + 1) : ℕ) : ℝ) :=
        lt_of_lt_of_le hN0_gt (by exact_mod_cast Nat.le_add_left (N₀ + 1) k)
      simp only [hgt, ↓reduceIte]
  rw [hsplit', hsum_k.tsum_eq_zero_add]
  have hfirst : (((0 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    simp only [Nat.zero_add]
    have h1 : ((N₀ + 1 : ℕ) : ℝ) ^ (-(j : ℝ)) ≤ L_cut ^ (-(j : ℝ)) := by
      rw [Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by linarith))
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have htele : ∀ k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
      (1 / ((j : ℝ) - 1)) *
        ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
    intro k
    have ha : (0 : ℝ) < ((k + (N₀ + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + (N₀ + 1) by omega)
    have hb : ((k + (N₀ + 1) : ℕ) : ℝ) ≤ ((k + 1 + (N₀ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show k + (N₀ + 1) ≤ k + 1 + (N₀ + 1) by omega)
    have hint : (∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ))) =
        (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ) + 1)) / (-(j : ℝ) + 1) := by
      apply integral_rpow
      right
      refine ⟨by linarith, ?_⟩
      rw [Set.uIcc_of_le hb]
      intro h0; linarith [h0.1]
    have hge : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) ≤
        ∫ t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ), t ^ (-(j : ℝ)) := by
      have h1 : (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) =
          ∫ _t in ((k + (N₀ + 1) : ℕ) : ℝ)..((k + 1 + (N₀ + 1) : ℕ) : ℝ),
            (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 + (N₀ + 1) : ℕ) : ℝ) - ((k + (N₀ + 1) : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [h1]
      apply intervalIntegral.integral_mono_on hb intervalIntegrable_const
      · exact ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id fun t ht => by
          left; rw [Set.uIcc_of_le hb] at ht; linarith [ht.1])
      · intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        rw [Real.rpow_neg (by positivity), Real.rpow_neg htpos.le]
        rw [inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos htpos _)]
        exact Real.rpow_le_rpow htpos.le ht.2 (by linarith)
    refine hge.trans ?_
    rw [hint]
    have hne : (j : ℝ) - 1 ≠ 0 := by linarith
    rw [show -(j : ℝ) + 1 = 1 - (j : ℝ) by ring]
    have hrew : ((((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) / (1 - (j : ℝ))) =
        (1 / ((j : ℝ) - 1)) * (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)) - ((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) := by
      field_simp [hne, show (1 : ℝ) - (j : ℝ) ≠ 0 by linarith]; ring
    rw [hrew]
  have hsum_shift : Summable (fun k : ℕ => (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) :=
    (summable_nat_add_iff 1).mpr hsum_k
  have hrest : (∑' k : ℕ, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ)))) ≤ L_cut ^ (1 - (j : ℝ)) := by
    refine hsum_shift.tsum_le_of_sum_range_le fun M => ?_
    calc (∑ k ∈ Finset.range M, (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (-(j : ℝ))))
        ≤ ∑ k ∈ Finset.range M, (1 / ((j : ℝ) - 1)) *
            ((((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((k + 1 + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) :=
          Finset.sum_le_sum fun k _ => htele k
      _ = (1 / ((j : ℝ) - 1)) *
            ((((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) - (((M + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) := by
          rw [← Finset.mul_sum]; congr 1
          simpa [Nat.zero_add] using Finset.sum_range_sub' (fun k : ℕ => (((k + (N₀ + 1) : ℕ) : ℝ) ^ (1 - (j : ℝ)))) M
      _ ≤ (1 / ((j : ℝ) - 1)) * (((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ))) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
      _ ≤ 1 * (L_cut ^ (1 - (j : ℝ))) := by
          have hj_inv : 1 / ((j : ℝ) - 1) ≤ 1 := by
            rw [div_le_one (by linarith)]
            have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            linarith
          have hrpow : ((N₀ + 1 : ℕ) : ℝ) ^ (1 - (j : ℝ)) ≤ L_cut ^ (1 - (j : ℝ)) := by
            rw [show (1 : ℝ) - (j : ℝ) = -((j : ℝ) - 1) by ring,
              Real.rpow_neg hN01_pos.le, Real.rpow_neg hL_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _)
              (Real.rpow_le_rpow hL_pos.le hN0_gt.le (by linarith))
          exact mul_le_mul hj_inv hrpow (Real.rpow_nonneg hN01_pos.le _) zero_le_one
      _ = L_cut ^ (1 - (j : ℝ)) := one_mul _
  linarith

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv := by rintro (n | n) <;> rfl
  right_inv := by rintro (n | n) <;> rfl

private lemma high_freq_tail_pointwise {c B j : ℕ} [NeZero c] (hB : 0 < B)
    (hj_le : j ≤ DICutoff.order + 1)
    {C D L_cut : ℝ} (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L_cut)
    (hc_le : (c : ℝ) ≤ 5 * C) (θ : ℝ) (b : ZMod c) {ℓ : ℤ} (hgt : L_cut < (ℓ.natAbs : ℝ)) :
    ‖(Real.fourierChar ((ℓ : ℝ) * θ) •
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
        Kloosterman.sum c (ℓ : ZMod c) b‖ ≤
      (5 * (c : ℝ) * (80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) ^ j) *
        ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) := by
  have hc : 0 < c := NeZero.pos c
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hA : 0 < D / (B : ℝ) := div_pos hD hBR
  have hℓpos : (0 : ℝ) < (ℓ.natAbs : ℝ) := lt_trans (lt_of_lt_of_le zero_lt_one hL) hgt
  have harg_ne : ((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ) ≠ 0 := by
    have hℓne : (ℓ : ℝ) ≠ 0 := by
      intro h0; have : ℓ = 0 := Int.cast_eq_zero.mp h0; simp [this] at hℓpos
    exact mul_ne_zero (div_pos hA hcR).ne' hℓne
  have habs_arg : D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ) ≤ |((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)| := by
    rw [abs_mul, abs_of_pos (div_pos hA hcR)]
    have hℓabs : |(ℓ : ℝ)| = (ℓ.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hℓabs]
    have hden : (D / (B : ℝ)) / (5 * C) ≤ (D / (B : ℝ)) / (c : ℝ) :=
      div_le_div_of_nonneg_left hA.le hcR hc_le
    calc D / (5 * (B : ℝ) * C) * (ℓ.natAbs : ℝ)
        = ((D / (B : ℝ)) / (5 * C)) * (ℓ.natAbs : ℝ) := by ring
      _ ≤ ((D / (B : ℝ)) / (c : ℝ)) * (ℓ.natAbs : ℝ) := mul_le_mul_of_nonneg_right hden hℓpos.le
  have hdec := DICutoff.schwartzPhi_fourier_decay DICutoff.order j hj_le harg_ne
  have hratio : 16 * ((DICutoff.order : ℝ) + 1) / |((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)| ≤
      (80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) / (ℓ.natAbs : ℝ) := by
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 16 * ((DICutoff.order : ℝ) + 1))
      (mul_pos (div_pos hD (by positivity)) hℓpos) habs_arg
    refine h1.trans_eq ?_
    push_cast; field_simp [hD.ne', hBR.ne', hC.ne', hℓpos.ne']; ring
  have hph : ‖Additive.phase ((ℓ : ℝ) * θ)‖ = 1 := by
    unfold Additive.phase; rw [Complex.norm_exp_I_mul_ofReal]
  rw [norm_mul, fourierChar_smul_eq_phase, norm_mul, hph, one_mul]
  calc ‖(𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))‖ *
        ‖Kloosterman.sum c (ℓ : ZMod c) b‖
      ≤ (5 * (16 * ((DICutoff.order : ℝ) + 1) / |((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ)|) ^ j) * (c : ℝ) :=
        mul_le_mul hdec (DIPoisson.kloosterman_norm_le_modulus _ _) (norm_nonneg _) (by positivity)
    _ ≤ (5 * ((80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) / (ℓ.natAbs : ℝ)) ^ j) * (c : ℝ) := by
        gcongr
    _ = (5 * (c : ℝ) * (80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) ^ j) *
          ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) := by
        rw [div_pow, Real.rpow_neg hℓpos.le, Real.rpow_natCast]
        ring

private lemma tail_int_rpow_le {j : ℕ} (hj2 : 2 ≤ j) {L_cut M_const : ℝ}
    (hL : 1 ≤ L_cut) (hM_nn : 0 ≤ M_const) :
    (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) ≤
      4 * M_const * L_cut ^ (1 - (j : ℝ)) := by
  have hsum_nat := summable_tail_nat_rpow hj2 L_cut
  have hsM : Summable (fun n : ℕ => if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) :=
    (hsum_nat.mul_left M_const).congr fun n => by split_ifs <;> ring
  have hsM_shift : Summable (fun n : ℕ => if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) :=
    (summable_nat_add_iff 1).mpr hsM
  have hsplit_z : (∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) =
      (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) +
      (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) := by
    let g : ℤ → ℝ := fun ℓ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0
    have h1 : (g ∘ intEquivNatSumNat) ∘ Sum.inl =
        fun n : ℕ => if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0 := by
      funext n; rfl
    have h2 : (g ∘ intEquivNatSumNat) ∘ Sum.inr =
        fun n : ℕ => if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0 := by
      funext n
      dsimp only [g, intEquivNatSumNat, Function.comp_apply, Equiv.coe_fn_mk, Sum.elim_inr, Int.natAbs_negSucc]
      rfl
    change (∑' ℓ : ℤ, g ℓ) = _
    rw [← Equiv.tsum_eq intEquivNatSumNat g]
    change (∑' x : ℕ ⊕ ℕ, (g ∘ intEquivNatSumNat) x) = _
    rw [Summable.tsum_sum (h1.symm ▸ hsM) (h2.symm ▸ hsM_shift)]
    exact congrArg₂ (· + ·) (tsum_congr (congrFun h1)) (tsum_congr (congrFun h2))
  have hpos_sum : (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) =
      M_const * ∑' n : ℕ, if L_cut < (n : ℝ) then (n : ℝ) ^ (-(j : ℝ)) else 0 := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => ?_; split_ifs <;> ring
  have hneg_sum : (∑' n : ℕ, if L_cut < ((n + 1 : ℕ) : ℝ) then M_const * (((n + 1 : ℕ) : ℝ) ^ (-(j : ℝ))) else 0) =
      (∑' n : ℕ, if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) := by
    rw [hsM.tsum_eq_zero_add]
    have h0 : ¬ (L_cut < ((0 : ℕ) : ℝ)) := by simp; linarith
    simp only [h0, ↓reduceIte, zero_add]
  rw [hsplit_z, hneg_sum, hpos_sum]
  have h2 := mul_le_mul_of_nonneg_left (tail_nat_rpow_le hj2 hL) hM_nn
  linarith

private lemma norm_tsum_bound_of_pointwise {j : ℕ} (hj2 : 2 ≤ j) {L_cut M_const : ℝ}
    (hL : 1 ≤ L_cut) (hM_nn : 0 ≤ M_const) (G : ℤ → ℂ)
    (hpt : ∀ ℓ : ℤ, ‖G ℓ‖ ≤
      if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) :
    ‖∑' ℓ : ℤ, G ℓ‖ ≤ 4 * M_const * L_cut ^ (1 - (j : ℝ)) := by
  have hsum_nat := summable_tail_nat_rpow hj2 L_cut
  have hsM : Summable (fun n : ℕ => if L_cut < (n : ℝ) then M_const * ((n : ℝ) ^ (-(j : ℝ))) else 0) :=
    (hsum_nat.mul_left M_const).congr fun n => by split_ifs <;> ring
  have hsum_int : Summable (fun ℓ : ℤ => if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0) := by
    refine (summable_int_iff_summable_nat_and_neg).mpr ⟨?_, ?_⟩
    · exact hsM.congr fun n => by simp only [Int.natAbs_natCast]
    · exact hsM.congr fun n => by simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_lhs : Summable (fun ℓ : ℤ => ‖G ℓ‖) :=
    hsum_int.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  calc ‖∑' ℓ : ℤ, G ℓ‖
      ≤ ∑' ℓ : ℤ, ‖G ℓ‖ := norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then M_const * ((ℓ.natAbs : ℝ) ^ (-(j : ℝ))) else 0 :=
        hsum_lhs.tsum_le_tsum hpt hsum_int
    _ ≤ 4 * M_const * L_cut ^ (1 - (j : ℝ)) := tail_int_rpow_le hj2 hL hM_nn

private lemma mul_four_five_eq (a b d : ℝ) : 4 * (5 * a * b) * d = a * 20 * b * d := by ring



theorem high_freq_tail_bound {c B j : ℕ} [NeZero c] (hB : 0 < B)
    (hj2 : 2 ≤ j) (hj_le : j ≤ DICutoff.order + 1)
    {C D L_cut : ℝ} (hC : 0 < C) (hD : 0 < D) (hL : 1 ≤ L_cut)
    (hc_le : (c : ℝ) ≤ 5 * C) (θ : ℝ) (b : ZMod c) :
    ‖∑' ℓ : ℤ, if L_cut < (ℓ.natAbs : ℝ) then
        (Real.fourierChar ((ℓ : ℝ) * θ) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
          Kloosterman.sum c (ℓ : ZMod c) b
      else 0‖ ≤
      (c : ℝ) * 20 * ((80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) ^ j) *
        L_cut ^ (1 - (j : ℝ)) := by
  let P_j : ℝ := (80 * ((DICutoff.order + 1 : ℕ) : ℝ) * (B : ℝ) * C / D) ^ j
  have hPj_nn : 0 ≤ P_j := pow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hC.le) hD.le) j
  have hM_nn : 0 ≤ 5 * (c : ℝ) * P_j := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hPj_nn
  refine (norm_tsum_bound_of_pointwise hj2 hL hM_nn _ fun ℓ => ?_).trans_eq
    (mul_four_five_eq (c : ℝ) P_j (L_cut ^ (1 - (j : ℝ))))
  split_ifs with hgt
  · exact high_freq_tail_pointwise hB hj_le hC hD hL hc_le θ b hgt
  · simp




lemma kloosterman_eq_star_mixedKloostermanSum
    {r₂ S : ℕ} (q : MixedModulus r₂ S) (σ_pos ρ_pos : Bool) (p n : ℕ) :
    let c := S * q.val
    let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
    let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
    klSum c ℓ m r₂ =
      star (mixedKloostermanSum q (if (σ_pos == ρ_pos) then (p : ℤ) else -(p : ℤ)) (n : ℤ)) := by
  intro c ℓ m
  let : NeZero c := ⟨q.property.1.ne'⟩
  rw [klSum_eq]

  have hmk : ∀ a b : ℤ,
      Kloosterman.sum c (a : ZMod c) ((b : ZMod c) * (r₂ : ZMod c)⁻¹) =
        mixedKloostermanSum q a b := by
    intro a b
    dsimp only [c]
    unfold mixedKloostermanSum Erdos287.MaassPoincare.kloostermanSum Kloosterman.sum
    let u : (ZMod (S * q.val))ˣ := ZMod.unitOfIsCoprime (r₂ : ℤ) q.property.2
    have hu_val : (u : ZMod (S * q.val)) = (r₂ : ZMod (S * q.val)) := by
      simp [u, ZMod.coe_unitOfIsCoprime]
    have hu_inv : ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) = (r₂ : ZMod (S * q.val))⁻¹ := by
      rw [← hu_val, ZMod.inv_coe_unit]
    have hval_cast : ((((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)).val : ℕ) : ZMod (S * q.val)) =
        ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) :=
      ZMod.natCast_zmod_val _
    let e : (ZMod (S * q.val))ˣ ≃ (ZMod (S * q.val))ˣ :=
      ⟨fun x => u⁻¹ * x⁻¹, fun x => x⁻¹ * u⁻¹, fun x => by group, fun x => by group⟩
    refine Fintype.sum_equiv e _ _ fun x => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1
    push_cast
    rw [hval_cast, ← hu_inv]
    have hx_inv : ((u⁻¹ * x⁻¹)⁻¹ : (ZMod (S * q.val))ˣ) = x * u := by group
    rw [hx_inv]
    push_cast
    have huu : ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) * (u : ZMod (S * q.val)) = 1 := by
      exact_mod_cast Units.inv_mul u
    calc (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) +
          (b : ZMod (S * q.val)) * ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))
        = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) * 1 := by ring
      _ = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * (x : ZMod (S * q.val)) *
            (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) * (u : ZMod (S * q.val))) := by rw [huu]
      _ = (b : ZMod (S * q.val)) * (((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val))) +
          (a : ZMod (S * q.val)) * ((u⁻¹ : (ZMod (S * q.val))ˣ) : ZMod (S * q.val)) *
            ((x : ZMod (S * q.val)) * (u : ZMod (S * q.val))) := by ring
  rw [hmk ℓ m, star_mixedKloostermanSum]
  dsimp only [ℓ, m]
  cases σ_pos <;> cases ρ_pos
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact mixedKloostermanSum_neg_neg q (p : ℤ) (n : ℤ)
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, beq_iff_eq]
    have h := mixedKloostermanSum_neg_neg q (-(p : ℤ)) (n : ℤ)
    simpa only [neg_neg] using h
  · simp only [↓reduceIte, beq_self_eq_true]


def stageBSlicedSum (σ_pos ρ_pos : Bool) (S : ℕ) (C D P Q : ℝ)
    (B μ r₂ : ℕ) (g_m : ℕ → ℂ) : ℂ :=
  ∑ c' ∈ (Finset.Icc 1 ⌊5 * C / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c'),
    let c := S * c'
    (cWeight ((c : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
    ∑ p ∈ DIMellin.frequencyWindow P,
      let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
      (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
        (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / (c : ℝ)) * (ℓ : ℝ))) *
      ∑ n ∈ DIMellin.frequencyWindow Q,
        let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
        g_m n * klSum c ℓ m r₂

private lemma stageB_term_continuous' (α β γ δ : ℝ) (z : ℂ) :
    Continuous (fun y : ℝ => Additive.phase (α * (β - γ * y)) * z *
      DICutoff.schwartzPhi DICutoff.order (y * δ)) := by
  have h1 : Continuous (fun y : ℝ => Additive.phase (α * (β - γ * y))) := by
    unfold Additive.phase; fun_prop
  have h2 : Continuous (fun y : ℝ => DICutoff.schwartzPhi DICutoff.order (y * δ)) :=
    (DICutoff.schwartzPhi DICutoff.order).continuous.comp (continuous_id.mul continuous_const)
  exact (h1.mul continuous_const).mul h2

private lemma stageB_mem_mixedPhysicalModuli
    (same : Bool) {S r₂ : ℕ} (hS : 0 < S) (hr₂ : 0 < r₂)
    {C_c P Q : ℝ} (hCc : 0 < C_c) (hP : 0 < P) (hQ : 0 < Q)
    (hYpos : 0 < spectralHeight r₂ S C_c P Q)
    (p : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q)
    (q : MixedModulus r₂ S)
    (hφ : DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0) :
    q ∈ mixedPhysicalModuli hr₂ hS (n := (n.val : ℤ))
      (m := if same then (p.val : ℤ) else -(p.val : ℤ))
      (by exact_mod_cast (frequencyWindow_pos n.property).ne')
      (by have hp0 := frequencyWindow_pos p.property; cases same <;> simp [hp0.ne'])
      (div_pos (Real.exp_pos (-10)) hYpos) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hr2R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
  set Y := spectralHeight r₂ S C_c P Q
  rw [mem_mixedPhysicalModuli_iff]
  have hnz : DICutoff.phi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0 := by
    intro h0; exact hφ (by simp [DICutoff.schwartzPhi_apply, h0])
  have hsupp := DICutoff.support_phi_subset DICutoff.order hnz
  have hq_nat : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
  have hqR : (0 : ℝ) < (q.val : ℝ) := by exact_mod_cast hq_nat
  have hp_bd := frequencyWindow_bounds hP.le p.property
  have hn_bd := frequencyWindow_bounds hQ.le n.property
  have hx_eq : mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q =
      4 * Real.pi * Real.sqrt ((p.val : ℝ) * (n.val : ℝ)) /
        (Real.sqrt (r₂ : ℝ) * (S : ℝ) * (q.val : ℝ)) := by
    unfold mixedPhysicalArgument mixedRealModulus
    cases same <;> simp [Int.natAbs_neg, mul_comm ((n.val : ℝ)) ((p.val : ℝ))] <;> ring
  have hYx_eq : Y * mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q =
      Real.sqrt (((p.val : ℝ) / P) * ((n.val : ℝ) / Q)) / ((q.val : ℝ) / C_c) := by
    rw [hx_eq]; dsimp only [Y, spectralHeight]
    rw [show ((p.val : ℝ) / P) * ((n.val : ℝ) / Q) = ((p.val : ℝ) * (n.val : ℝ)) / (P * Q) by ring,
      Real.sqrt_div (by positivity)]
    field_simp [hSR.ne', hCc.ne', hqR.ne', (Real.sqrt_pos.mpr hr2R).ne',
      (Real.sqrt_pos.mpr (mul_pos hP hQ)).ne', Real.pi_pos.ne']
  have hYx_lo : (1 / 5 : ℝ) ≤ Y * mixedPhysicalArgument (n.val : ℤ) (if same then (p.val : ℤ) else -(p.val : ℤ)) q := by
    rw [hYx_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt (((p.val : ℝ) / P) * ((n.val : ℝ) / Q)) := by
      rw [Real.one_le_sqrt]
      exact one_le_mul_of_one_le_of_one_le ((one_le_div hP).mpr hp_bd.1) ((one_le_div hQ).mpr hn_bd.1)
    have hqCc : 0 < (q.val : ℝ) / C_c := div_pos hqR hCc
    calc (1 / 5 : ℝ) ≤ 1 / ((q.val : ℝ) / C_c) := div_le_div_of_nonneg_left (by norm_num) hqCc hsupp.2
      _ ≤ _ := div_le_div_of_nonneg_right h1 hqCc.le
  have hexp10 : Real.exp (-10 : ℝ) ≤ 1 / 5 := by
    rw [Real.exp_neg]
    have h5 : (5 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (5 : ℝ) ≤ 2 ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [one_div]; exact (inv_le_inv₀ (Real.exp_pos 10) (by norm_num)).mpr h5
  exact (div_le_iff₀ hYpos).mpr (hexp10.trans hYx_lo |>.trans_eq (mul_comm _ _))



theorem stageBSlicedSum_eq_integral_smoothKloosterman
    (σ_pos ρ_pos : Bool) {S B μ r₂ : ℕ}
    (hS : 0 < S) (hB : 0 < B) (hr₂ : 0 < r₂) (hcop_rS : r₂.Coprime S)
    {C D P Q : ℝ} (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (g_m : ℕ → ℂ) :
    stageBSlicedSum σ_pos ρ_pos S C D P Q B μ r₂ g_m =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          smoothKloostermanSum (σ_pos == ρ_pos) hr₂ hS hP hQ
            (div_pos hC (Nat.cast_pos.mpr hS)) y
            (fun p => Additive.phase
              ((if σ_pos then (p : ℝ) else -(p : ℝ)) *
                (((μ : ℝ) / (B : ℝ)) - D * y / ((B : ℝ) * C))))
            g_m := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hCc : 0 < C / (S : ℝ) := div_pos hC hSR
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  set same := (σ_pos == ρ_pos)
  set C_c := C / (S : ℝ)
  set Y := spectralHeight r₂ S C_c P Q
  have hYpos : 0 < Y := by
    have hr2R : (0 : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂
    unfold Y spectralHeight; positivity
  set S_c' : Finset ℕ := (Finset.Icc 1 ⌊5 * C / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c')
  let mkQ (c' : S_c') : MixedModulus r₂ S :=
    ⟨c'.val, Nat.mul_pos hS (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).1,
      by exact_mod_cast (hcop_rS.mul_right (Finset.mem_filter.mp c'.property).2).isCoprime⟩
  let cell (c' : S_c') (p : DIMellin.frequencyWindow P) (n : DIMellin.frequencyWindow Q) (y : ℝ) : ℂ :=
    Additive.phase ((if σ_pos then (p.val : ℝ) else -(p.val : ℝ)) *
      (((μ : ℝ) / (B : ℝ)) - D * y / ((B : ℝ) * C))) *
    g_m n.val *
    (star (mixedKloostermanSum (mkQ c') (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
      ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
      DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
      DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)))
  have hcont_cell : ∀ c' p n, Continuous (cell c' p n) := by
    intro c' p n
    have heq : cell c' p n = fun y : ℝ =>
        Additive.phase ((if σ_pos then (p.val : ℝ) else -(p.val : ℝ)) *
          (((μ : ℝ) / (B : ℝ)) - (D / ((B : ℝ) * C)) * y)) *
        (g_m n.val * (star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
          ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c))) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)) := by
      funext y; dsimp only [cell]
      rw [show D * y / ((B : ℝ) * C) = (D / ((B : ℝ) * C)) * y by ring]
      ring
    rw [heq]
    exact stageB_term_continuous' _ _ _ _ _
  unfold stageBSlicedSum
  rw [← Finset.sum_attach S_c']
  have hpush : ∀ c' : S_c',
      (cWeight (((S * c'.val : ℕ) : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * ((S * c'.val : ℕ) : ℝ)) : ℝ) : ℂ) *
      (∑ p ∈ DIMellin.frequencyWindow P,
        let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
        (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((D / (B : ℝ)) / ((S * c'.val : ℕ) : ℝ)) * (ℓ : ℝ))) *
        ∑ n ∈ DIMellin.frequencyWindow Q,
          let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
          g_m n * klSum (S * c'.val) ℓ m r₂) =
      ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
        ∫ y in Set.Icc ((1 : ℝ) / 10) 10,
          ∑ p : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y := by
    intro c'
    have hc'1 : 0 < c'.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).1
    have hcpos : 0 < S * c'.val := Nat.mul_pos hS hc'1
    have hc_ratio : ((S * c'.val : ℕ) : ℝ) / C = (c'.val : ℝ) / C_c := by
      dsimp only [C_c]; push_cast; field_simp [hSR.ne', hC.ne']
    have hCc_ratio : C / ((S * c'.val : ℕ) : ℝ) = C_c / (c'.val : ℝ) := by
      dsimp only [C_c]; push_cast; field_simp [hSR.ne', hC.ne']
    rw [Finset.mul_sum, ← Finset.sum_attach (DIMellin.frequencyWindow P)]
    have hp_step : ∀ p : DIMellin.frequencyWindow P,
        (cWeight (((S * c'.val : ℕ) : ℝ) / C) : ℂ) * ((D / ((B : ℝ) * ((S * c'.val : ℕ) : ℝ)) : ℝ) : ℂ) *
          (let ℓ : ℤ := if σ_pos then (p.val : ℤ) else -(p.val : ℤ)
          (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((D / (B : ℝ)) / ((S * c'.val : ℕ) : ℝ)) * (ℓ : ℝ))) *
          ∑ n ∈ DIMellin.frequencyWindow Q,
            let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
            g_m n * klSum (S * c'.val) ℓ m r₂) =
        ((4 * D / ((B : ℝ) * C) : ℝ) : ℂ) *
          ∫ y in Set.Icc ((1 : ℝ) / 10) 10, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y := by
      intro p
      dsimp only
      have hw12 := cWeight_mul_div_eq_wave12 hcpos hB hC hD
        (if σ_pos then (p.val : ℤ) else -(p.val : ℤ)) ((μ : ℝ) / (B : ℝ))
      have hℓ_cast : ((if σ_pos then (p.val : ℤ) else -(p.val : ℤ) : ℤ) : ℝ) =
          if σ_pos then (p.val : ℝ) else -(p.val : ℝ) := by cases σ_pos <;> simp
      rw [← mul_assoc, mul_assoc (cWeight _ : ℂ), hw12, mul_assoc]
      congr 1
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      rw [hc_ratio, hCc_ratio, hℓ_cast, Finset.mul_sum, ← Finset.sum_attach (DIMellin.frequencyWindow Q)]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hk := kloosterman_eq_star_mixedKloostermanSum (mkQ c') σ_pos ρ_pos p.val n.val
      dsimp only [cell]
      rw [hk]; ring
    rw [Finset.sum_congr rfl (fun p _ => hp_step p), ← Finset.mul_sum]
    congr 1
    have hint_p : ∀ p ∈ (DIMellin.frequencyWindow P).attach,
        IntegrableOn (fun y : ℝ => ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
          (Set.Icc ((1 : ℝ) / 10) 10) := fun p _ =>
      (continuous_finset_sum_aux Finset.univ (fun n y => cell c' p n y)
        (fun n _ => hcont_cell c' p n)).continuousOn.integrableOn_Icc
    rw [← integral_finset_sum_aux _ _ hint_p]
    rfl
  rw [Finset.sum_congr rfl (fun c' _ => hpush c'), ← Finset.mul_sum]
  congr 1
  have hint_c' : ∀ c' ∈ S_c'.attach,
      IntegrableOn (fun y : ℝ =>
        ∑ p : DIMellin.frequencyWindow P, ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
        (Set.Icc ((1 : ℝ) / 10) 10) := fun c' _ =>
    (continuous_finset_sum_aux Finset.univ
      (fun p y => ∑ n : DIMellin.frequencyWindow Q, cell c' p n y)
      (fun p _ => continuous_finset_sum_aux Finset.univ (fun n y => cell c' p n y)
        (fun n _ => hcont_cell c' p n))).continuousOn.integrableOn_Icc
  rw [← integral_finset_sum_aux _ _ hint_c']
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  unfold smoothKloostermanSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [cell]
  rw [← Finset.mul_sum]
  congr 1
  set M_phys := mixedPhysicalModuli hr₂ hS (n := (n.val : ℤ))
    (m := if same then (p.val : ℤ) else -(p.val : ℤ))
    (by exact_mod_cast (frequencyWindow_pos n.property).ne')
    (by have hp0 := frequencyWindow_pos p.property; cases same <;> simp [hp0.ne'])
    (div_pos (Real.exp_pos (-10)) hYpos)
  have hlhs_fil : (∑ c' ∈ S_c'.attach,
        star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c))) =
      ∑ c' ∈ S_c'.attach.filter (fun c' => DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) ≠ 0),
        star (mixedKloostermanSum (mkQ c')
          (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (c'.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((c'.val : ℝ) / C_c)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun c' _ hnot => ?_
    have h0 : DICutoff.schwartzPhi DICutoff.order ((c'.val : ℝ) / C_c) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hne⟩)
    simp [h0]
  have hrhs_fil : (∑ q ∈ M_phys,
        star (mixedKloostermanSum q (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / C_c))) =
      ∑ q ∈ M_phys.filter (fun q => DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0),
        star (mixedKloostermanSum q (if same then (p.val : ℤ) else -(p.val : ℤ)) (n.val : ℤ)) *
        ((C_c / (q.val : ℝ) : ℝ) : ℂ) *
        DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) *
        DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / C_c)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
    have h0 : DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / C_c) = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    simp [h0]
  rw [hlhs_fil, hrhs_fil]
  refine Finset.sum_bij (fun c' _ => mkQ c') ?_ ?_ ?_ ?_
  · intro c' hc'
    have hφ := (Finset.mem_filter.mp hc').2
    refine Finset.mem_filter.mpr ⟨?_, hφ⟩
    exact stageB_mem_mixedPhysicalModuli same hS hr₂ hCc hP hQ hYpos p n (mkQ c') hφ
  · intro c₁ _ c₂ _ heq
    exact Subtype.ext (congrArg (fun q : MixedModulus r₂ S => q.val) heq)
  · intro q hq
    obtain ⟨_, hφ⟩ := Finset.mem_filter.mp hq
    have hnz : DICutoff.phi DICutoff.order ((q.val : ℝ) / C_c) ≠ 0 := by
      intro h0; exact hφ (by simp [DICutoff.schwartzPhi_apply, h0])
    have hsupp := DICutoff.support_phi_subset DICutoff.order hnz
    have hqpos : 0 < q.val := Nat.pos_of_mul_pos_left q.property.1
    have hq_le : q.val ≤ ⌊5 * C / (S : ℝ)⌋₊ := by
      apply Nat.le_floor
      have h1 : (q.val : ℝ) ≤ 5 * C_c := (div_le_iff₀ hCc).mp hsupp.2
      dsimp only [C_c] at h1; linarith [show 5 * (C / (S : ℝ)) = 5 * C / (S : ℝ) by ring]
    have hq_cop : r₂.Coprime q.val := by
      have h1 : Nat.Coprime r₂ (S * q.val) := by
        have := Int.isCoprime_iff_gcd_eq_one.mp q.property.2
        rw [Int.gcd_natCast_natCast] at this
        exact this
      exact (Nat.coprime_mul_iff_right.mp h1).2
    have hmem : q.val ∈ S_c' :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hq_le⟩, hq_cop⟩
    exact ⟨⟨q.val, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hφ⟩, Subtype.ext rfl⟩
  · intro _ _; rfl



private lemma bandCoefficientVector_congr {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    Erdos287.SpectralProbe.bandCoefficientVector hN T I a hn0 =
      Erdos287.SpectralProbe.bandCoefficientVector hN T I b hn0 := by
  unfold Erdos287.SpectralProbe.bandCoefficientVector
  exact Finset.sum_congr rfl fun n _ => by rw [hab n.val n.property]

private lemma surfaceMass_congr_coeff {N : ℕ} (hN : 0 < N) (Y : ℝ) (I : Finset ℤ)
    (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hab : ∀ n ∈ I, a n = b n) :
    IntervalMean.surfaceMass hN Y I a hn0 = IntervalMean.surfaceMass hN Y I b hn0 := by
  unfold IntervalMean.surfaceMass
  rw [bandCoefficientVector_congr hN (1 / 4) I (fun n => star (a n)) (fun n => star (b n)) hn0
    (fun n hn => by rw [hab n hn])]



theorem pointwise_rational_phase_l_mass_dualSign
    (σ_pos ρ_pos : Bool) {f q₁ N' μ : ℕ} (hf : 0 < f) (hq₁ : 0 < q₁) (hN' : 0 < N')
    (hμ_lt : μ < f * q₁) (hcop_N : Nat.Coprime N' q₁) (hcop_μ : Nat.Coprime μ q₁)
    {P Y W T : ℝ} (hP : 1 ≤ P) (hY : 1 ≤ Y) (hW : 0 ≤ W) (hT : 1 ≤ T)
    (w τ : ℝ) (hw : |w| ≤ W / P)
    (h_tau : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 10 ^ 24 * ((q₁ : ℝ) * P * Y) ^ 2 →
      (m.divisors.card : ℝ) ≤ T) :
    let same := (σ_pos == ρ_pos)
    let a : ℕ → ℂ := fun p => Additive.phase
      ((if σ_pos then (p : ℝ) else -(p : ℝ)) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w))
    IntervalMean.surfaceMass (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow P))
      (fun n => if same
        then natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
      (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) ≤
    64 * (1 + |τ|) ^ 2 *
      (16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / ((f * N' : ℕ) : ℝ)) * (3 * P) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P * Y)) ^ 2 *
            (P ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P ^ 2)))) := by
  intro same a
  have hBpos : 0 < f * q₁ := Nat.mul_pos hf hq₁
  have hBR : (0 : ℝ) < ((f * q₁ : ℕ) : ℝ) := by exact_mod_cast hBpos
  have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP

  let μ' : ℕ := if ρ_pos then μ else (f * q₁ - μ) % (f * q₁)
  let w' : ℝ := if ρ_pos then w else -w
  let τ' : ℝ := if same then τ / 2 else -(τ / 2)
  have hμ'_lt : μ' < f * q₁ := by
    dsimp only [μ']; split_ifs
    · exact hμ_lt
    · exact Nat.mod_lt _ hBpos
  have hcop_μ' : Nat.Coprime μ' q₁ := by
    dsimp only [μ']; split_ifs
    · exact hcop_μ
    · by_cases hμ0 : μ = 0
      · subst hμ0; simpa using hcop_μ
      · have hmod : (f * q₁ - μ) % (f * q₁) = f * q₁ - μ := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine Nat.coprime_of_dvd fun p hp hpd hpq => ?_
        have hpfq : p ∣ f * q₁ := hpq.trans (dvd_mul_left q₁ f)
        have hpμ : p ∣ μ := by
          have := Nat.dvd_sub hpfq hpd
          rwa [Nat.sub_sub_self hμ_lt.le] at this
        exact hp.not_dvd_one (hcop_μ.gcd_eq_one ▸ Nat.dvd_gcd hpμ hpq)
  have hw' : |w'| ≤ W / P := by dsimp only [w']; split_ifs <;> simpa using hw
  have hcoeff_eq : ∀ n ∈ natCarrier (DIMellin.frequencyWindow P),
      (if same
        then natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
        else star (natCoefficient (fun m => a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n)) =
      Additive.phase ((n : ℝ) * (((μ' : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w')) *
        geometricMellinPhase τ' ((n : ℝ) / P) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hphase_neg : Additive.phase (-(m : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) =
        Additive.phase ((m : ℝ) * ((((f * q₁ - μ) % (f * q₁) : ℕ) : ℝ) / ((f * q₁ : ℕ) : ℝ) - (-w))) := by
      by_cases hμ0 : μ = 0
      · subst hμ0; simp
      · have hmod : (f * q₁ - μ) % (f * q₁) = f * q₁ - μ := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.cast_sub hμ_lt.le]
        have hdiff : (m : ℝ) * (((((f * q₁ : ℕ) : ℝ) - (μ : ℝ)) / ((f * q₁ : ℕ) : ℝ)) - (-w)) =
            ((m : ℤ) : ℝ) + (-(m : ℝ) * (((μ : ℝ) / ((f * q₁ : ℕ) : ℝ)) - w)) := by
          push_cast; field_simp [hBR.ne']; ring
        rw [hdiff, Additive.phase_add, Additive.phase_int, one_mul]
    have hnc : natCoefficient (fun k => a k * geometricMellinPhase (τ / 2) ((k : ℝ) / P)) (Int.ofNat m) =
        a m * geometricMellinPhase (τ / 2) ((m : ℝ) / P) := by
      simp [natCoefficient]
    have hm_cast : ((Int.ofNat m : ℤ) : ℝ) = (m : ℝ) := by simp
    rw [hnc, hm_cast]
    dsimp only [same, a, μ', w', τ']
    cases σ_pos <;> cases ρ_pos <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      Bool.true_eq_false, beq_iff_eq, star_mul', star_phase, star_geometricMellinPhase]
    · exact congrArg (· * _) (by simpa [neg_mul] using hphase_neg)
    · congr 1; congr 1; ring
    · exact congrArg (· * _) (by rw [← neg_mul]; exact hphase_neg)
  have hsm_eq := surfaceMass_congr_coeff (Nat.mul_pos hf hN') Y (natCarrier (DIMellin.frequencyWindow P))
    _ _ (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm)) hcoeff_eq
  rw [hsm_eq]
  have hpt := pointwise_rational_phase_l_mass_twist hf hq₁ hN' hμ'_lt hcop_N hcop_μ'
    hP hY hW hT hPpos w' τ' hw' h_tau
  refine hpt.trans ?_
  have hτ_bd : (1 + 4 * Real.pi * |τ'|) ^ 2 ≤ 64 * (1 + |τ|) ^ 2 := by
    have hτabs : |τ'| = |τ| / 2 := by
      dsimp only [τ']; split_ifs <;> simp [abs_div]
    rw [hτabs]
    have h1 : 1 + 4 * Real.pi * (|τ| / 2) ≤ 8 * (1 + |τ|) := by
      nlinarith only [Real.pi_lt_four, abs_nonneg τ]
    have h0 : 0 ≤ 1 + 4 * Real.pi * (|τ| / 2) := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (div_nonneg (abs_nonneg τ) (by norm_num)))

    calc (1 + 4 * Real.pi * (|τ| / 2)) ^ 2 ≤ (8 * (1 + |τ|)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 64 * (1 + |τ|) ^ 2 := by ring
  have hd6 : 0 ≤ density6Cost := density6Cost_nonneg
  have hlogY : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith only [hY])
  have hlogPY : 0 ≤ Real.log (10 ^ 8 * P * Y) := Real.log_nonneg (by nlinarith only [hP, hY])
  have hfn_nn : (0 : ℝ) ≤ ((f * N' : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfq_nn : (0 : ℝ) ≤ ((f * q₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrhs_nn : 0 ≤ 16 * (2 * Real.exp 301200 * (1 + Real.log (2 * Y)) * 10000000000000 *
        (1 + P / ((f * N' : ℕ) : ℝ)) * (3 * P) +
        144 * density6Cost * (1 + W) ^ 2 *
          ((10 : ℝ) ^ 11 * T ^ 2 * (1 + Real.log (10 ^ 8 * P * Y)) ^ 2 *
            (P ^ 2 / ((f * N' : ℕ) : ℝ) +
              ((f * q₁ : ℕ) : ℝ) / ((f * N' : ℕ) : ℝ) * P * Y +
              ((f * q₁ : ℕ) : ℝ) / (((f * N' : ℕ) : ℝ) ^ 2) * P ^ 2))) := by
    refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (by linarith only [hlogY])) (by norm_num)) (add_nonneg zero_le_one (div_nonneg hPpos.le hfn_nn)))
        (mul_nonneg (by norm_num) hPpos.le)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd6) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
          (add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) hfn_nn)
            (mul_nonneg (mul_nonneg (div_nonneg hfq_nn hfn_nn) hPpos.le) (zero_le_one.trans hY)))
            (mul_nonneg (div_nonneg hfq_nn (sq_nonneg _)) (sq_nonneg _))))
  exact mul_le_mul_of_nonneg_right hτ_bd hrhs_nn



theorem fixed_surface_mass_m_twist {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) {S : ℕ} (hS : 0 < S) (r₂ : ι → ℕ) (hr₂ : ∀ i ∈ Idx, 0 < r₂ i)
    (b : ι → ℕ → ℂ) {Q M_lev E_B : ℝ} (hQ : 0 < Q) (hM_lev : 0 < M_lev)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S : ℕ) : ℝ))
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2) ≤ E_B) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) hS)
        (max 1 (((r₂ i.val * S : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) := by
  have hper : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) hS)
        (max 1 (((r₂ i.val * S : ℕ) : ℝ) / Q))
        (natCarrier (DIMellin.frequencyWindow Q))
        (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) ≤
      100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) := by
    intro i
    have hfix := CorrectedBound.fixed_surface_mass_bound (Nat.mul_pos (hr₂ i.val i.property) hS)
      (natCarrier (DIMellin.frequencyWindow Q))
      (fun n => conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
      hQ (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n hn => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        simpa using (frequencyWindow_bounds hQ.le hm).2)
    have hnorm_eq : (∑ n ∈ natCarrier (DIMellin.frequencyWindow Q),
          ‖conj (natCoefficient (fun m => b i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n)‖ ^ 2) =
        ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2 := by
      unfold natCarrier
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [natCoefficient, RCLike.norm_conj, norm_mul,
        geometricMellinPhase_norm, mul_one]
      rfl
    rw [hnorm_eq] at hfix
    refine hfix.trans ?_
    have hlev : 1 + Q / ((r₂ i.val * S : ℕ) : ℝ) ≤ 1 + Q / M_lev := add_le_add le_rfl (div_le_div_of_nonneg_left hQ.le hM_lev (hmod_lo i.val i.property))

    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htau1 : (1 : ℝ) ≤ (1 + |τ|) ^ 6 := one_le_pow₀ (by linarith [abs_nonneg τ])
  calc (∑ i ∈ Idx.attach, _)
      ≤ ∑ i ∈ Idx.attach, 100000000 * (1 + Q / M_lev) * (∑ n ∈ DIMellin.frequencyWindow Q, ‖b i.val n‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = 100000000 * (1 + Q / M_lev) * ∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_attach Idx (fun i => ∑ n ∈ DIMellin.frequencyWindow Q, ‖b i n‖ ^ 2)]
    _ ≤ 100000000 * (1 + Q / M_lev) * E_B := mul_le_mul_of_nonneg_left hEB_sum (by positivity)
    _ ≤ (1 + |τ|) ^ 6 * (100000000 * (1 + Q / M_lev) * E_B) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity)
          ((Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hEB_sum)) htau1

private lemma surfaceMass_congr_mod {N₁ N₂ : ℕ} (h : N₁ = N₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (Y : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    IntervalMean.surfaceMass hN₁ Y I a hn0 = IntervalMean.surfaceMass hN₂ Y I a hn0 := by
  subst h; rfl



theorem polar_double_H_m_twist {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) {S a : ℕ} (hS : 0 < S) (r₂ : ι → ℕ) (hr₂ : ∀ i ∈ Idx, 0 < r₂ i)
    {G L H P_m D_p T Y_pol α β A_p B_p M_fib : ℝ}
    {V : Finset Triple} {s t : Finset ℤ} {φ ψ : ℝ → ℂ}
    (b : Params a G L H P_m D_p T V)
    (hY : 1 ≤ Y_pol) (hy : (a : ℝ) * Y_pol ≤ G * L * H) (hDH : 10 ^ 8 * P_m * H / L ≤ D_p)
    (hHL : H ≤ 8 * L) (hPL : L ≤ 10 ^ 8 * P_m)
    (hA : 1 ≤ A_p) (hφ : ShortWeight s H α A_p B_p φ) (hψ : ShortWeight t H β A_p B_p ψ)
    (hbφ : ∀ h ∈ s, ‖φ (h / H)‖ ≤ B_p) (hbψ : ∀ k ∈ t, ‖ψ (k / H)‖ ≤ B_p)
    (hzero : ψ 0 = 0)
    (π : ι → Triple) (hπ_mem : ∀ i ∈ Idx, π i ∈ V)
    (hπ_lev : ∀ i ∈ Idx, r₂ i * S = level (π i))
    (hM_fib : 0 ≤ M_fib)
    (hfib_card : ∀ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) ≤ M_fib) (τ : ℝ) :
    (∑ i ∈ Idx.attach,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) hS) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
      (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
  have hpol := polar_double_H_surfaceMass_twist b hY hy hDH hHL hPL hA hφ hψ hbφ hbψ hzero
    (Complex.I * (τ : ℂ))
  have htwist_cost : MellinBudget.distributionTwistCost (Complex.I * (τ : ℂ)) ^ 2 = (1 + |τ|) ^ 6 := by
    unfold MellinBudget.distributionTwistCost; simp; ring
  let F : Triple → ℝ := fun p =>
    if hp : p ∈ V then
      IntervalMean.surfaceMass (b.modulus_pos hp) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (twistedColumn a s t p.2.1 p.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
    else 0
  have hF_nn : ∀ p : Triple, 0 ≤ F p := by
    intro p; dsimp only [F]; split_ifs with hp
    · exact IntervalMean.surfaceMass_nonneg (b.modulus_pos hp) (zero_le_one.trans hY) _ _ _
    · exact le_rfl
  have hpt : ∀ i : Idx,
      IntervalMean.surfaceMass (Nat.mul_pos (hr₂ i.val i.property) hS) Y_pol
        (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
        (fun n => conj (natCoefficient (fun m =>
          polarColumn a s t (π i.val).2.1 (π i.val).2.2 H ((a : ℝ) * P_m) α β φ ψ m *
            geometricMellinPhase (τ / 2) ((m : ℝ) / ((a : ℝ) * P_m))) n))
        (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) =
      F (π i.val) := by
    intro i
    have hmem := hπ_mem i.val i.property
    dsimp only [F]; simp only [hmem, ↓reduceDIte]
    rw [surfaceMass_congr_mod (hπ_lev i.val i.property) _ (b.modulus_pos hmem)]
    exact surfaceMass_congr_coeff (b.modulus_pos hmem) Y_pol
      (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m))) _ _
      (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))
      (fun n _ => by unfold twistedColumn; simp [mul_one])
  have hfib_sum : (∑ i ∈ Idx.attach, F (π i.val)) =
      ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := by
    rw [Finset.sum_attach Idx (fun i => F (π i))]
    rw [← Finset.sum_fiberwise_of_maps_to hπ_mem (fun i => F (π i))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  calc (∑ i ∈ Idx.attach, _)
      = ∑ i ∈ Idx.attach, F (π i.val) := Finset.sum_congr rfl fun i _ => hpt i
    _ = ∑ p ∈ V, ((Idx.filter (fun i => π i = p)).card : ℝ) * F p := hfib_sum
    _ ≤ ∑ p ∈ V, M_fib * F p := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hfib_card p hp) (hF_nn p)
    _ = M_fib * ∑ p ∈ V.attach,
          IntervalMean.surfaceMass (b.modulus_pos p.property) Y_pol
            (natCarrier (DIMellin.frequencyWindow ((a : ℝ) * P_m)))
            (fun n => conj (twistedColumn a s t p.val.2.1 p.val.2.2 H P_m α β φ ψ (Complex.I * (τ : ℂ)) 1 n))
            (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn)) := by
        rw [← Finset.mul_sum, ← Finset.sum_attach V F]
        congr 1; refine Finset.sum_congr rfl fun p _ => by dsimp only [F]; simp only [p.property, ↓reduceDIte]
    _ ≤ M_fib * (MellinBudget.distributionTwistCost (Complex.I * (τ : ℂ)) ^ 2 *
          columnBudget G L H P_m D_p A_p B_p T Y_pol) :=
        mul_le_mul_of_nonneg_left hpol hM_fib
    _ = (1 + |τ|) ^ 6 * (M_fib * columnBudget G L H P_m D_p A_p B_p T Y_pol) := by
        rw [htwist_cost]; ring





theorem stageB_family_spectral_bound {ι : Type*} [DecidableEq ι]
    (Idx : Finset ι) (σ_pos ρ_pos : Bool)
    {S : ℕ} (hS : 0 < S)
    (B μ r₂ : ι → ℕ) (hB : ∀ i ∈ Idx, 0 < B i)
    (hr₂ : ∀ i ∈ Idx, 1 < r₂ i) (hcop_rS : ∀ i ∈ Idx, (r₂ i).Coprime S)
    (w_lbl : ι → ℂ) (g_m : ι → ℕ → ℂ)
    {C D P Q B_min M_w C_scale Y_max G M_lev E_A E_B E_M1 E_M2 : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    (hB_min : 0 < B_min) (hM_w : 0 ≤ M_w)
    (hC_scale : 0 ≤ C_scale) (hY_max : 1 ≤ Y_max) (hG : 1 ≤ G) (hM_lev : 0 < M_lev)
    (hE_A : 0 ≤ E_A) (hE_B : 0 ≤ E_B) (hE_M1 : 0 ≤ E_M1) (hE_M2 : 0 ≤ E_M2)
    (hB_lo : ∀ i ∈ Idx, B_min ≤ (B i : ℝ))
    (hw_hi : ∀ i ∈ Idx, ‖w_lbl i‖ ≤ M_w)
    (Z₁ Z₂ : ι → ℝ) (hZ₁ : ∀ i ∈ Idx, 0 < Z₁ i) (hZ₂ : ∀ i ∈ Idx, 0 < Z₂ i)
    (hY_lo : ∀ i ∈ Idx, 100 * Real.exp 6 ≤ spectralHeight (r₂ i) S (C / (S : ℝ)) P Q)
    (hY_hi : ∀ i ∈ Idx, spectralHeight (r₂ i) S (C / (S : ℝ)) P Q ≤ Y_max)
    (hmod_lo : ∀ i ∈ Idx, M_lev ≤ ((r₂ i * S : ℕ) : ℝ))
    (hC_hi : ∀ i ∈ Idx, Real.sqrt (r₂ i : ℝ) * (S : ℝ) * (C / (S : ℝ)) ≤ C_scale)
    (hscale : ∀ i ∈ Idx, spectralHeight (r₂ i) S (C / (S : ℝ)) P Q ^ 2 ≤ G ^ 4 * (Z₁ i * Z₂ i))
    (hEA_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      (∑ i ∈ Idx, ∑ m ∈ DIMellin.frequencyWindow P,
        ‖Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
          (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))‖ ^ 2) ≤ E_A)
    (hEB_sum : (∑ i ∈ Idx, ∑ n ∈ DIMellin.frequencyWindow Q, ‖g_m i n‖ ^ 2) ≤ E_B)
    (hM1_sum : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10, ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) hS)
          (Z₁ i.val) (natCarrier (DIMellin.frequencyWindow P))
          (fun n => if (σ_pos == ρ_pos)
            then natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n
            else star (natCoefficient (fun m =>
              Additive.phase ((if σ_pos then (m : ℝ) else -(m : ℝ)) *
                (((μ i.val : ℝ) / (B i.val : ℝ)) - D * y / ((B i.val : ℝ) * C))) *
              geometricMellinPhase (τ / 2) ((m : ℝ) / P)) n))
          (natCarrier_nonzero _ (fun _ hm => frequencyWindow_pos hm))) ≤
        (1 + |τ|) ^ 2 * E_M1)
    (hM2_sum : ∀ τ : ℝ,
      (∑ i ∈ Idx.attach,
        IntervalMean.surfaceMass (Nat.mul_pos (zero_lt_one.trans (hr₂ i.val i.property)) hS)
          (Z₂ i.val) (natCarrier (DIMellin.frequencyWindow Q))
          (fun n => conj (natCoefficient (fun m => g_m i.val m * geometricMellinPhase (τ / 2) ((m : ℝ) / Q)) n))
          (natCarrier_nonzero _ (fun _ hn => frequencyWindow_pos hn))) ≤
        (1 + |τ|) ^ 6 * E_M2) :
    ‖∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos S C D P Q (B i) (μ i) (r₂ i) (g_m i)‖ ≤
      (40 * M_w * D / (B_min * C)) *
        ((10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
          (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
           G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
               Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hCc : 0 < C / (S : ℝ) := div_pos hC hSR
  set same := (σ_pos == ρ_pos)
  let a_fn (i : ι) (y : ℝ) (p : ℕ) : ℂ :=
    Additive.phase ((if σ_pos then (p : ℝ) else -(p : ℝ)) *
      (((μ i : ℝ) / (B i : ℝ)) - D * y / ((B i : ℝ) * C)))
  let F_i (i : Idx) (y : ℝ) : ℂ :=
    w_lbl i.val * ((4 * D / ((B i.val : ℝ) * C) : ℝ) : ℂ) *
      smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) hS hP hQ hCc y
        (a_fn i.val y) (g_m i.val)
  have hrew : (∑ i ∈ Idx, w_lbl i * stageBSlicedSum σ_pos ρ_pos S C D P Q (B i) (μ i) (r₂ i) (g_m i)) =
      ∑ i ∈ Idx.attach, ∫ y in Set.Icc ((1 : ℝ) / 10) 10, F_i i y := by
    rw [← Finset.sum_attach Idx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stageBSlicedSum_eq_integral_smoothKloosterman σ_pos ρ_pos hS (hB i.val i.property)
      (zero_lt_one.trans (hr₂ i.val i.property)) (hcop_rS i.val i.property) hC hD hP hQ (g_m i.val)]
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  have hcont_F : ∀ i : Idx, Continuous (F_i i) := by
    intro i
    dsimp only [F_i]
    refine continuous_const.mul ?_
    unfold smoothKloostermanSum
    refine continuous_finset_sum_aux _ _ fun m _ => continuous_finset_sum_aux _ _ fun n _ => ?_
    have hca : Continuous (fun y : ℝ => a_fn i.val y m.val) := by
      dsimp only [a_fn]; unfold Additive.phase
      fun_prop
    have hYi : 0 < spectralHeight (r₂ i.val) S (C / (S : ℝ)) P Q := by
      have hr2i : (0 : ℝ) < (r₂ i.val : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (hr₂ i.val i.property))
      unfold spectralHeight; positivity
    have hcsum : Continuous (fun y : ℝ =>
        ∑ q ∈ mixedPhysicalModuli (zero_lt_one.trans (hr₂ i.val i.property)) hS (n := (n.val : ℤ))
          (m := if same then (m.val : ℤ) else -(m.val : ℤ))
          (by exact_mod_cast (frequencyWindow_pos n.property).ne')
          (by have hm0 := frequencyWindow_pos m.property; cases same <;> simp [hm0.ne'])
          (div_pos (Real.exp_pos (-10)) hYi),
          star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
            ((C / (S : ℝ) / (q.val : ℝ) : ℝ) : ℂ) *
            DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / (C / (S : ℝ))) *
            DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / (C / (S : ℝ))))) :=
      continuous_finset_sum_aux _ (fun q y =>
        star (mixedKloostermanSum q (if same then (m.val : ℤ) else -(m.val : ℤ)) (n.val : ℤ)) *
          ((C / (S : ℝ) / (q.val : ℝ) : ℝ) : ℂ) *
          DICutoff.schwartzPhi DICutoff.order ((q.val : ℝ) / (C / (S : ℝ))) *
          DICutoff.schwartzPhi DICutoff.order (y * ((q.val : ℝ) / (C / (S : ℝ))))) fun q _ =>
        continuous_const.mul ((DICutoff.schwartzPhi DICutoff.order).continuous.comp (continuous_id.mul continuous_const))
    exact (hca.mul continuous_const).mul hcsum
  have hint_F : ∀ i ∈ Idx.attach, IntegrableOn (F_i i) (Set.Icc ((1 : ℝ) / 10) 10) := fun i _ =>
    (hcont_F i).continuousOn.integrableOn_Icc
  set B_spec : ℝ :=
    (10 ^ 20 * fixedSourceConstant ^ 8 * Real.exp 200) * C_scale * (1 + Real.log (2 * Y_max)) *
      (Real.sqrt ((1 + P / M_lev) * E_A) * Real.sqrt ((1 + Q / M_lev) * E_B) +
       G * Real.sqrt (Real.exp 301000 * (1 + P / M_lev) * E_A + E_M1) *
           Real.sqrt (Real.exp 301000 * (1 + Q / M_lev) * E_B + E_M2))
  have hB_spec_nn : 0 ≤ B_spec := by
    have hlogY : 0 ≤ 1 + Real.log (2 * Y_max) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y_max by linarith)]
    have hC0 : 0 ≤ fixedSourceConstant := zero_le_one.trans fixedSourceConstant_one_le
    dsimp only [B_spec]; positivity
  have hpt_y : ∀ y ∈ Set.Icc ((1 : ℝ) / 10) 10,
      ‖∑ i ∈ Idx.attach, F_i i y‖ ≤ (4 * M_w * D / (B_min * C)) * B_spec := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hfam := family_smooth_kloosterman_bound Idx same r₂ (fun _ => S) hr₂ (fun _ _ => hS)
      hcop_rS (fun _ => C / (S : ℝ)) (fun _ _ => hCc) (fun i => a_fn i y) g_m
      hP hQ hy_pos hC_scale hY_max hG hM_lev hE_A hE_B hE_M1 hE_M2
      Z₁ Z₂ hZ₁ hZ₂ hY_lo hY_hi hmod_lo hC_hi hscale (hEA_sum y hy) hEB_sum
      (hM1_sum y hy) hM2_sum
    calc ‖∑ i ∈ Idx.attach, F_i i y‖
        ≤ ∑ i ∈ Idx.attach, ‖F_i i y‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Idx.attach, (4 * M_w * D / (B_min * C)) *
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) hS hP hQ hCc y
              (a_fn i.val y) (g_m i.val)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [F_i]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hC.le))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hB_le : 4 * D / ((B i.val : ℝ) * C) ≤ 4 * D / (B_min * C) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hB_min hC)
              (mul_le_mul_of_nonneg_right (hB_lo i.val i.property) hC.le)
          calc ‖w_lbl i.val‖ * (4 * D / ((B i.val : ℝ) * C))
              ≤ M_w * (4 * D / (B_min * C)) :=
                mul_le_mul (hw_hi i.val i.property) hB_le (div_nonneg (by positivity) (by positivity)) hM_w
            _ = 4 * M_w * D / (B_min * C) := by ring
      _ = (4 * M_w * D / (B_min * C)) * ∑ i ∈ Idx.attach,
            ‖smoothKloostermanSum same (zero_lt_one.trans (hr₂ i.val i.property)) hS hP hQ hCc y
              (a_fn i.val y) (g_m i.val)‖ := by rw [← Finset.mul_sum]
      _ ≤ (4 * M_w * D / (B_min * C)) * B_spec := mul_le_mul_of_nonneg_left hfam (by positivity)
  rw [hrew, ← integral_finset_sum_aux _ _ hint_F]
  have hnorm_le := MeasureTheory.norm_integral_le_integral_norm
    (f := fun y => ∑ i ∈ Idx.attach, F_i i y) (μ := volume.restrict (Set.Icc ((1 : ℝ) / 10) 10))
  have hint_norm : IntegrableOn (fun y => ‖∑ i ∈ Idx.attach, F_i i y‖) (Set.Icc ((1 : ℝ) / 10) 10) :=
    ((continuous_finset_sum_aux _ _ fun i _ => hcont_F i).norm).continuousOn.integrableOn_Icc
  have hint_mono : (∫ y in Set.Icc ((1 : ℝ) / 10) 10, ‖∑ i ∈ Idx.attach, F_i i y‖) ≤
      ∫ _y in Set.Icc ((1 : ℝ) / 10) 10, ((4 * M_w * D / (B_min * C)) * B_spec) :=
    MeasureTheory.setIntegral_mono_on hint_norm (integrableOn_const (by simp)) measurableSet_Icc hpt_y
  have hvol : (volume.real (Set.Icc ((1 : ℝ) / 10) 10)) ≤ 10 := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  calc ‖∫ y in Set.Icc ((1 : ℝ) / 10) 10, ∑ i ∈ Idx.attach, F_i i y‖
      ≤ ∫ y in Set.Icc ((1 : ℝ) / 10) 10, ‖∑ i ∈ Idx.attach, F_i i y‖ := hnorm_le
    _ ≤ ∫ _y in Set.Icc ((1 : ℝ) / 10) 10, ((4 * M_w * D / (B_min * C)) * B_spec) := hint_mono
    _ = volume.real (Set.Icc ((1 : ℝ) / 10) 10) * ((4 * M_w * D / (B_min * C)) * B_spec) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ 10 * ((4 * M_w * D / (B_min * C)) * B_spec) :=
        mul_le_mul_of_nonneg_right hvol (mul_nonneg (by positivity) hB_spec_nn)
    _ = (40 * M_w * D / (B_min * C)) * B_spec := by ring




lemma stageB_allows_S_gt_one :
    let B := 6; let r₂ := 5; let S := 2; let c' := 7; let c := S * c'
    r₂.Coprime c ∧ ¬ B.Coprime c := by
  decide



lemma wave12_dual_sign_fixture :
    109 * 26 + 105 * 1 = 2939 ∧ (false == false) = true := by
  decide

end

end Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
