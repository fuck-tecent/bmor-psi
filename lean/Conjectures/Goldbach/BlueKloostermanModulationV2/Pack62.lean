import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack34
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack47
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack48
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack49
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack54
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack56
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack57
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack58
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack61

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 62 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/CauchyGen.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set Filter
open Erdos287.BesselTransform (LogTest)
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient)
open Erdos287.SpectralResolution (complexContinuousCalculus spectrumMatrixSpectralIntegral scalarMeasure)
open Erdos287.MaassPoincare (quotientArea surfaceSpectralMeasure surfaceSpectralProjection)
open Erdos287.SpectralProbe (bandCoefficientVector bandCoefficientVector_projection)

noncomputable def termF (F : MultFamily) (R m : ℕ) (s : ℤ) (U j : ℕ) : ℂ :=
  if h : 0 < R ∧ 0 < m ∧ s * (j : ℤ) ≠ 0 then
    if R = 1 then
      Inner.inner ℂ (bandRadialCoefficient h.1 (U : ℝ) (s * (j : ℤ)) h.2.2)
        (complexContinuousCalculus (bandLaplacian h.1 (U : ℝ))
          (bandLaplacian_isSelfAdjoint h.1 (U : ℝ)) (F h.1 (U : ℝ))
          (bandRadialCoefficient h.1 (U : ℝ) (m : ℤ) (by have := h.2.1; omega)))
    else
      Inner.inner ℂ (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (s * (j : ℤ)) h.2.2))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (F (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (m : ℤ)
            (by have := h.2.1; omega)))
  else 0

noncomputable def sameTermF (f : ℝ → ℂ) (R m U j : ℕ) : ℂ :=
  if h : 0 < R ∧ 0 < m ∧ 0 < j then
    if R = 1 then
      spectrumMatrixSpectralIntegral (bandLaplacian h.1 (U : ℝ)) (bandLaplacian_isSelfAdjoint h.1 (U : ℝ))
        (fun t => f (t : ℝ))
        (bandRadialCoefficient h.1 (U : ℝ) (j : ℤ) (by have := h.2.2; omega))
        (bandRadialCoefficient h.1 (U : ℝ) (m : ℤ) (by have := h.2.1; omega))
    else
      spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
        (fun t => f (t : ℝ))
        (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (j : ℤ) (by have := h.2.2; omega)))
        (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (m : ℤ) (by have := h.2.1; omega))
  else 0

noncomputable def maxFam (f : ℝ → ℂ) (hf : ContinuousOn f (Ici (3 / 16))) : MultFamily :=
  fun _ _ => ⟨fun r => f (max (r : ℝ) (3 / 16)),
    hf.comp_continuous (continuous_subtype_val.max continuous_const)
      (fun r => Set.mem_Ici.mpr (le_max_right _ _))⟩

namespace CauchyGenAux

noncomputable def bsgn {N : ℕ} (hN : 0 < N) (T : ℝ) (s : ℤ) (j : ℕ) : Lp ℂ 2 (quotientArea N) :=
  if h : s * (j : ℤ) ≠ 0 then bandRadialCoefficient hN T (s * (j : ℤ)) h else 0

lemma bcv_jIdx {N : ℕ} (hN : 0 < N) (T : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ) :
    bandCoefficientVector hN T (jIdx s J) (fun n => starRingEnd ℂ (jCoef β n)) (jIdx_ne_zero hs J) =
      ∑ j ∈ Jd J, starRingEnd ℂ (β j) • bsgn hN T s j := by
  rw [CauchyOppAux.bcv_eq_sum']
  unfold jIdx
  rw [Finset.sum_image (fun x _ y _ h => by
    have h' : s * (x : ℤ) = s * (y : ℤ) := h
    rcases hs with h1 | h1 <;> rw [h1] at h' <;> omega)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hne : s * (j : ℤ) ≠ 0
  · have hab : (s * (j : ℤ)).natAbs = j := by
      rcases hs with h1 | h1 <;> rw [h1] <;> omega
    rw [dif_pos hne, bsgn, dif_pos hne]
    simp only [jCoef, hab]
  · rw [dif_neg hne, bsgn, dif_neg hne, smul_zero]

lemma specNu_eq_level {N R : ℕ} (e : N = R) (hN : 0 < N) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ)
    (β : ℕ → ℂ) (U : ℕ) :
    specNu R s J β U = surfaceSpectralMeasure hN
      (bandCoefficientVector hN (U : ℝ) (jIdx s J) (fun n => starRingEnd ℂ (jCoef β n))
        (jIdx_ne_zero hs J)) := by
  subst e
  unfold specNu FI.repoMu
  rw [dif_pos ⟨hN, jIdx_ne_zero hs J⟩]

lemma sum_eq_inner {N : ℕ} (hN : 0 < N) (T : ℝ) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ)
    (Φ : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] Lp ℂ 2 (quotientArea N)) (y : Lp ℂ 2 (quotientArea N)) :
    ∑ j ∈ Jd J, β j * Inner.inner ℂ (Φ (bsgn hN T s j)) y =
      Inner.inner ℂ (Φ (bandCoefficientVector hN T (jIdx s J)
        (fun n => starRingEnd ℂ (jCoef β n)) (jIdx_ne_zero hs J))) y := by
  rw [bcv_jIdx hN T hs, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, Complex.conj_conj]

set_option maxHeartbeats 800000 in
lemma nu_integral {N R : ℕ} (e : N = R) (hN : 0 < N) (hR : 0 < R) (F : MultFamily) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ) :
    ∫ r, ‖F hN (U : ℝ) r‖ / ρ r ∂scalarMeasure (bandLaplacian hN (U : ℝ))
        (bandLaplacian_isSelfAdjoint hN (U : ℝ)) (bandCoefficientVector hN (U : ℝ) (jIdx s J)
          (fun n => starRingEnd ℂ (jCoef β n)) (jIdx_ne_zero hs J)) =
      ∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R s J β U := by
  subst e
  have h := CauchyOppAux.integral_band_eq hN (U : ℝ) _
    (bandCoefficientVector_projection hN (U : ℝ) (jIdx s J) (fun n => starRingEnd ℂ (jCoef β n))
      (jIdx_ne_zero hs J))
    (fun x => ‖extF F hN U x‖ / ρ x)
  rw [specNu_eq_level rfl hN hs J β U]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun r => ?_)) h
  show ‖F hN (U : ℝ) r‖ / ρ r = ‖extF F hN U r‖ / ρ r
  rw [CauchyOppAux.extF_coe hN F U r]

set_option maxHeartbeats 800000 in
theorem cauchy_level {N R : ℕ} (e : N = R) (hN : 0 < N) (hR : 0 < R) (F : MultFamily) (m : ℕ)
    (hm : ((m : ℕ) : ℤ) ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ)
    (hρc : Continuous ρ) (hρ : ∀ r, 0 < ρ r)
    (Φ : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] Lp ℂ 2 (quotientArea N))
    (hΦ : ∀ x, surfaceSpectralProjection hN (Icc 0 (U : ℝ)) measurableSet_Icc x = x →
      scalarMeasure (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) (Φ x) =
        scalarMeasure (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) x) :
    ‖∑ j ∈ Jd J, β j * Inner.inner ℂ (Φ (bsgn hN (U : ℝ) s j))
        (complexContinuousCalculus (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ))
          (F hN (U : ℝ)) (bandRadialCoefficient hN (U : ℝ) m hm))‖ ≤
      Real.sqrt (∫ r, ‖extF F hR U r‖ * ρ r ∂specMu R m U) *
        Real.sqrt (∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R s J β U) := by
  rw [sum_eq_inner hN _ hs, ← CauchyOppAux.mu_integral e hN hR F m hm U ρ,
    ← nu_integral e hN hR F hs J β U ρ,
    ← hΦ _ (bandCoefficientVector_projection hN (U : ℝ) _ _ _)]
  exact CauchyOppAux.cauchy_core _ _ (F hN (U : ℝ)) ρ hρc hρ _ _

lemma bcv_single {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0)
    (h1 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0) :
    bandCoefficientVector hN T {n} FI.one h1 = bandRadialCoefficient hN T n hn := by
  rw [CauchyOppAux.bcv_eq_sum', Finset.sum_singleton, dif_pos hn]
  simp [FI.one]

set_option maxHeartbeats 800000 in

lemma brc_support {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    ∀ᵐ t : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) (bandRadialCoefficient hN T n hn), 3 / 16 ≤ (t : ℝ) := by
  have h1 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hn
  have h := Erdos287.ClassicalDI.Selberg.bandCoefficientVector_selberg_support hN T {n} FI.one h1
  rw [bcv_single hN T n hn h1] at h
  exact h.mono fun t ht => ht.1

lemma smsi_eq_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (f : ℝ → ℂ) (hf : ContinuousOn f (Ici (3 / 16)))
    (u v : Lp ℂ 2 (quotientArea N))
    (hu : ∀ᵐ t : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) u, 3 / 16 ≤ (t : ℝ))
    (hv : ∀ᵐ t : spectrum ℝ (bandLaplacian hN T) ∂scalarMeasure (bandLaplacian hN T)
      (bandLaplacian_isSelfAdjoint hN T) v, 3 / 16 ≤ (t : ℝ)) :
    spectrumMatrixSpectralIntegral (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (fun t => f (t : ℝ)) u v =
      Inner.inner ℂ u (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (maxFam f hf hN T) v) := by
  have h := Erdos287.SpectralResolution.complexContinuousCalculus_pairing_spectrum (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (maxFam f hf hN T) u v
  refine Eq.trans ?_ h.symm
  apply Erdos287.KuznetsovRadial.spectrumMatrixSpectralIntegral_congr_ae_pair
  · filter_upwards [hu] with t ht
    exact (congrArg f (max_eq_left ht)).symm
  · filter_upwards [hv] with t ht
    exact (congrArg f (max_eq_left ht)).symm

lemma specMu_support {R : ℕ} (hR : 0 < R) (n : ℤ) (hn : n ≠ 0) (U : ℕ) :
    ∀ᵐ r ∂specMu R n U, 3 / 16 ≤ r := by
  have h1 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hn
  unfold specMu FI.repoMu
  rw [dif_pos ⟨hR, h1⟩]
  exact (Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hR _ _ _ _).mono
    fun r hr => hr.1

lemma specNu_support {R : ℕ} (hR : 0 < R) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) :
    ∀ᵐ r ∂specNu R s J β U, 3 / 16 ≤ r := by
  unfold specNu FI.repoMu
  rw [dif_pos ⟨hR, jIdx_ne_zero hs J⟩]
  exact (Erdos287.ClassicalDI.Selberg.bandCoefficientVector_surface_selberg_support hR _ _ _ _).mono
    fun r hr => hr.1

lemma extF_maxFam_ae {R : ℕ} (hR : 0 < R) (U : ℕ) (f : ℝ → ℂ) (hf : ContinuousOn f (Ici (3 / 16)))
    (μ : Measure ℝ) (hspec : ∀ᵐ r ∂μ, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)))
    (hsup : ∀ᵐ r ∂μ, 3 / 16 ≤ r) : ∀ᵐ r ∂μ, extF (maxFam f hf) hR U r = f r := by
  filter_upwards [hspec, hsup] with r h1 h2
  unfold extF
  rw [dif_pos h1]
  exact congrArg f (max_eq_left h2)

end CauchyGenAux

theorem specMu_ae_spectrum' (R m U : ℕ) (hR : 0 < R) (hm : 0 < m) :
    ∀ᵐ r ∂specMu R m U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) :=
  specMu_ae_spectrum hR (m : ℤ) (by omega) U

theorem specNu_ae_spectrum' (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (hR : 0 < R) (_hJ : 1 / 2 ≤ J)
    (hs : s = 1 ∨ s = -1) : ∀ᵐ r ∂specNu R s J β U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) :=
  specNu_ae_spectrum hR hs J β U

set_option maxHeartbeats 800000 in

theorem cauchy_gen (F : MultFamily) (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hs : s = 1 ∨ s = -1) (hρc : Continuous ρ) (hρ : ∀ r, 0 < ρ r) :
    ‖∑ j ∈ Jd J, β j * termF F R m s U j‖ ≤
      Real.sqrt (∫ r, ‖extF F hR U r‖ * ρ r ∂specMu R m U) *
        Real.sqrt (∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R s J β U) := by
  rcases Nat.lt_or_ge R 2 with h | h
  · obtain rfl : R = 1 := by omega
    have hsum : ∑ j ∈ Jd J, β j * termF F 1 m s U j =
        ∑ j ∈ Jd J, β j * Inner.inner ℂ
          ((LinearMap.id : Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea 1) →ₗ[ℂ]
            Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea 1)) (CauchyGenAux.bsgn hR (U : ℝ) s j))
          (complexContinuousCalculus (bandLaplacian hR (U : ℝ)) (bandLaplacian_isSelfAdjoint hR (U : ℝ))
            (F hR (U : ℝ)) (bandRadialCoefficient hR (U : ℝ) (m : ℤ) (by omega))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold termF CauchyGenAux.bsgn
      by_cases hj0 : s * (j : ℤ) ≠ 0
      · rw [dif_pos ⟨hR, hm, hj0⟩, if_pos rfl, dif_pos hj0]
        rfl
      · rw [dif_neg (fun h => hj0 h.2.2), dif_neg hj0, LinearMap.id_apply, inner_zero_left]
    rw [hsum]
    exact CauchyGenAux.cauchy_level rfl hR hR F m (by omega) hs J β U ρ hρc hρ LinearMap.id
      (fun x _ => rfl)
  · have hN : 0 < R * 1 := Nat.mul_pos hR Nat.one_pos
    have hR1 : R ≠ 1 := by omega
    have hsum : ∑ j ∈ Jd J, β j * termF F R m s U j =
        ∑ j ∈ Jd J, β j * Inner.inner ℂ
          ((Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) hR).toLinearEquiv.toLinearMap
            (CauchyGenAux.bsgn hN (U : ℝ) s j))
          (complexContinuousCalculus (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ))
            (F hN (U : ℝ)) (bandRadialCoefficient hN (U : ℝ) (m : ℤ) (by omega))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold termF CauchyGenAux.bsgn
      by_cases hj0 : s * (j : ℤ) ≠ 0
      · rw [dif_pos ⟨hR, hm, hj0⟩, if_neg hR1, dif_pos hj0]
        rfl
      · rw [dif_neg (fun h => hj0 h.2.2), dif_neg hj0, map_zero, inner_zero_left]
    rw [hsum]
    exact CauchyGenAux.cauchy_level (Nat.mul_one R) hN hR F m (by omega) hs J β U ρ hρc hρ _
      (fun x hx => Erdos287.SpectralProbe.band_scalarMeasure_unitary (frickeData R) hR Nat.one_pos
        (U : ℝ) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) x hx)

set_option maxHeartbeats 800000 in

lemma sameTermF_eq (f : ℝ → ℂ) (hf : ContinuousOn f (Ici (3 / 16))) (R m U j : ℕ) :
    sameTermF f R m U j = termF (maxFam f hf) R m 1 U j := by
  unfold sameTermF termF
  by_cases h : 0 < R ∧ 0 < m ∧ 0 < j
  · have h' : 0 < R ∧ 0 < m ∧ (1 : ℤ) * (j : ℤ) ≠ 0 := ⟨h.1, h.2.1, by have := h.2.2; omega⟩
    have hj : ((j : ℕ) : ℤ) ≠ 0 := by have := h.2.2; omega
    have hm : ((m : ℕ) : ℤ) ≠ 0 := by have := h.2.1; omega
    have key : ∀ {N : ℕ} (hN : 0 < N) (T : ℝ),
        bandRadialCoefficient hN T ((1 : ℤ) * (j : ℤ)) h'.2.2 = bandRadialCoefficient hN T (j : ℤ) hj :=
      fun hN T => CauchyOppAux.brc_congr hN T (by ring) _ _
    rw [dif_pos h, dif_pos h', key, key]
    split_ifs with hR1
    · exact CauchyGenAux.smsi_eq_inner h.1 (U : ℝ) f hf _ _
        (CauchyGenAux.brc_support h.1 (U : ℝ) (j : ℤ) hj)
        (CauchyGenAux.brc_support h.1 (U : ℝ) (m : ℤ) hm)
    · have hN : 0 < R * 1 := Nat.mul_pos h.1 Nat.one_pos
      have hmeas := Erdos287.SpectralProbe.band_scalarMeasure_unitary (frickeData R) h.1 Nat.one_pos
        (U : ℝ) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) _
        (Erdos287.KuznetsovRadial.bandRadialCoefficient_projection hN (U : ℝ) (j : ℤ) hj)
      change scalarMeasure (bandLaplacian hN (U : ℝ)) _
          (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
            (bandRadialCoefficient hN (U : ℝ) (j : ℤ) hj)) =
        scalarMeasure (bandLaplacian hN (U : ℝ)) _ (bandRadialCoefficient hN (U : ℝ) (j : ℤ) hj) at hmeas
      have hu : ∀ᵐ t : spectrum ℝ (bandLaplacian hN (U : ℝ)) ∂scalarMeasure (bandLaplacian hN (U : ℝ))
          (bandLaplacian_isSelfAdjoint hN (U : ℝ))
          (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
            (bandRadialCoefficient hN (U : ℝ) (j : ℤ) hj)), 3 / 16 ≤ (t : ℝ) := by
        rw [hmeas]
        exact CauchyGenAux.brc_support hN (U : ℝ) (j : ℤ) hj
      exact CauchyGenAux.smsi_eq_inner hN (U : ℝ) f hf _ _ hu
        (CauchyGenAux.brc_support hN (U : ℝ) (m : ℤ) hm)
  · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.1, h'.2.1, by have := h'.2.2; omega⟩)]

theorem cauchy_same_gen (f : ℝ → ℂ) (hf : ContinuousOn f (Ici (3 / 16))) (R m : ℕ) (J : ℝ)
    (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ) (hR : 0 < R) (hm : 0 < m) (hρc : Continuous ρ)
    (hρ : ∀ r, 0 < ρ r) :
    ‖∑ j ∈ Jd J, β j * sameTermF f R m U j‖ ≤
      Real.sqrt (∫ r, ‖f r‖ * ρ r ∂specMu R m U) * Real.sqrt (∫ r, ‖f r‖ / ρ r ∂specNu R 1 J β U) := by
  have hsum : ∑ j ∈ Jd J, β j * sameTermF f R m U j =
      ∑ j ∈ Jd J, β j * termF (maxFam f hf) R m 1 U j :=
    Finset.sum_congr rfl fun j _ => by rw [sameTermF_eq f hf]
  have hmu : ∫ r, ‖f r‖ * ρ r ∂specMu R m U = ∫ r, ‖extF (maxFam f hf) hR U r‖ * ρ r ∂specMu R m U := by
    refine integral_congr_ae ?_
    filter_upwards [CauchyGenAux.extF_maxFam_ae hR U f hf _ (specMu_ae_spectrum hR (m : ℤ) (by omega) U)
      (CauchyGenAux.specMu_support hR (m : ℤ) (by omega) U)] with r hr
    rw [hr]
  have hnu : ∫ r, ‖f r‖ / ρ r ∂specNu R 1 J β U =
      ∫ r, ‖extF (maxFam f hf) hR U r‖ / ρ r ∂specNu R 1 J β U := by
    refine integral_congr_ae ?_
    filter_upwards [CauchyGenAux.extF_maxFam_ae hR U f hf _ (specNu_ae_spectrum hR (Or.inl rfl) J β U)
      (CauchyGenAux.specNu_support hR (Or.inl rfl) J β U)] with r hr
    rw [hr]
  rw [hsum, hmu, hnu]
  exact cauchy_gen (maxFam f hf) R m 1 J β U ρ hR hm (Or.inl rfl) hρc hρ

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/CauchySame.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient)
open Erdos287.SpectralResolution (complexContinuousCalculus)
open Erdos287.BesselTransform (sameSignTransform)

set_option maxHeartbeats 800000 in

theorem repoSameMult_continuousOn {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ContinuousOn (repoSameMult g) (Set.Ici (3 / 16)) := by
  have hsq : ∀ e ∈ Set.Ici (3 / 16 : ℝ), Real.sqrt (1 / 4 - e) ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    intro e he
    have he' : (3 / 16 : ℝ) ≤ e := he
    refine ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (by linarith : 1 / 4 - e ≤ (1 / 4) ^ 2)).trans_eq ?_⟩
    exact Real.sqrt_sq (by norm_num)
  have hA : Continuous (fun e : ℝ => sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)) := by
    have h1 : Continuous (fun e : ℝ => sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ)) :=
      (Erdos287.BesselTransform.continuous_sameSignTransform_real g hY).comp'
        (Real.continuous_sqrt.comp' (continuous_id.sub continuous_const))
    have h2 : Continuous (fun e : ℝ => (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)) :=
      Complex.continuous_ofReal.comp' (Real.continuous_cosh.comp'
        (continuous_const.mul (Real.continuous_sqrt.comp' (continuous_id.sub continuous_const))))
    exact h1.div h2 fun e => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hnum : ContinuousOn (fun e : ℝ => sameSignTransform g.physical
      ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I)) (Set.Ici (3 / 16)) := by
    rw [continuousOn_iff_continuous_restrict]
    have hc := Erdos287.ClassicalDI.Bessel.continuous_sameSignTransform_exceptional g hY
    let φ : Set.Ici (3 / 16 : ℝ) → Set.Icc (0 : ℝ) (1 / 4) := fun e => ⟨Real.sqrt (1 / 4 - e), hsq e e.2⟩
    have hφ : Continuous φ :=
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)).subtype_mk _
    exact hc.comp hφ
  have hden : ∀ e ∈ Set.Ici (3 / 16 : ℝ), (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ) ≠ 0 := by
    intro e he
    have h1 := hsq e he
    have h2 := mul_le_mul_of_nonneg_left h1.2 Real.pi_pos.le
    have h3 := mul_nonneg Real.pi_pos.le h1.1
    refine Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hB : ContinuousOn (fun e : ℝ => sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)) (Set.Ici (3 / 16)) :=
    hnum.div (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))))).continuousOn
      hden
  have hfr : frontier {e : ℝ | 1 / 4 ≤ e} = {1 / 4} := frontier_Ici
  refine (ContinuousOn.if ?_ hA.continuousOn (hB.mono Set.inter_subset_left) :
    ContinuousOn (fun e : ℝ => if 1 / 4 ≤ e then
      sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
        (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
      else sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)) (Set.Ici (3 / 16)))
  intro a ha
  have ha' : a = 1 / 4 := by
    have h := ha.2
    rw [hfr] at h
    exact h
  subst ha'
  norm_num

lemma specMult_one_of_mem {R : ℕ} (hR : 0 < R) {Y : ℝ} (g : LogTest Y) (U : ℕ) {r : ℝ}
    (hr : r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ))) : specMult R 1 Y g U r = repoSameMult g r := by
  unfold specMult
  rw [dif_pos hR, dif_pos hr, if_pos rfl]

theorem cauchy_same (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (ρ : ℝ → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hJ : 1/2 ≤ J) (hY : 1 ≤ Y) (hρc : Continuous ρ) (hρ : ∀ r, 0 < ρ r) :
    ‖specMaass R m 1 J β Y g U‖ ≤
      Real.sqrt (∫ r, ‖specMult R 1 Y g U r‖ * ρ r ∂specMu R m U) *
        Real.sqrt (∫ r, ‖specMult R 1 Y g U r‖ / ρ r ∂specNu R 1 J β U) := by
  have hsum : specMaass R m 1 J β Y g U = ∑ j ∈ Jd J, β j * sameTermF (repoSameMult g) R m U j := by
    unfold specMaass
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  have hmu : ∫ r, ‖specMult R 1 Y g U r‖ * ρ r ∂specMu R m U =
      ∫ r, ‖repoSameMult g r‖ * ρ r ∂specMu R m U := by
    refine integral_congr_ae ?_
    filter_upwards [specMu_ae_spectrum hR (m : ℤ) (by omega) U] with r hr
    rw [specMult_one_of_mem hR g U hr]
  have hnu : ∫ r, ‖specMult R 1 Y g U r‖ / ρ r ∂specNu R 1 J β U =
      ∫ r, ‖repoSameMult g r‖ / ρ r ∂specNu R 1 J β U := by
    refine integral_congr_ae ?_
    filter_upwards [specNu_ae_spectrum hR (Or.inl rfl) J β U] with r hr
    rw [specMult_one_of_mem hR g U hr]
  rw [hsum, hmu, hnu]
  exact cauchy_same_gen (repoSameMult g) (repoSameMult_continuousOn g hY) R m J β U ρ hR hm hρc hρ

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/Cauchy.lean (this project)
section
namespace BlueMod.Exc

theorem b_cauchy : SpecCauchy repoSpecData := by
  intro R m s J β Y g U ρ hpt hρc hρ
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  rcases hs with rfl | rfl
  · exact cauchy_same R m J β Y g U ρ hR hm hJ hY hρc hρ
  · have hM : repoSpecData.maass R m (-1) J β Y g U =
        -∑ j ∈ Jd J, β j * oppTermF (oppFamily g) R m U j := by
      show specMaass R m (-1) J β Y g U = _
      simp only [specMaass, maassTerm_opp, mul_neg, Finset.sum_neg_distrib]
    have hF : repoSpecData.mult R (-1) Y g U = extF (oppFamily g) hR U := specMult_opp hR Y g U
    rw [hM, norm_neg, hF]
    exact cauchy_opp_gen (oppFamily g) R m J β U ρ hR hm hJ hρc hρ

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/ProfileOppExc.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem profile_opp_exc (R : ℕ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hr : r ∈ excBand) : ‖specMult R (-1) Y g U r‖ ≤ Dg g * Y ^ (2 * Real.sqrt (1/4 - r)) := by
  have hC := Erdos287.SpectralProbe.diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * Real.sqrt (1/4 - r)) := Real.rpow_nonneg (by linarith) _
  unfold specMult
  rw [dif_pos hR]
  split_ifs with hsp hs1
  · norm_num at hs1
  · have h := Erdos287.ClassicalDI.CorrectedBound.oppositeRegularProfile_exceptional_upper hR (U : ℝ) g hY
      ⟨r, hsp⟩ hr
    refine h.trans_eq ?_
    unfold Dg
    ring
  · rw [norm_zero]
    have h0 := mul_nonneg hC hYpow
    unfold Dg
    linarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/ProfileSameExc.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem profile_same_exc (R : ℕ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hr : r ∈ excBand) : ‖specMult R 1 Y g U r‖ ≤ Dg g * Y ^ (2 * Real.sqrt (1/4 - r)) := by
  have hC := Erdos287.SpectralProbe.diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * Real.sqrt (1/4 - r)) := Real.rpow_nonneg (by linarith) _
  unfold specMult
  rw [dif_pos hR]
  split_ifs with hsp h1
  · have heq : repoSameMult g r =
        Erdos287.ClassicalDI.CorrectedBound.sameSignExceptionalProfile hR (U : ℝ) g hY ⟨r, hsp⟩ := by
      rw [Erdos287.ClassicalDI.CorrectedBound.sameSignExceptionalProfile_apply hR (U : ℝ) g hY ⟨r, hsp⟩ hr]
      unfold repoSameMult
      split_ifs with h
      · have h4 : r = 1 / 4 := le_antisymm hr.2 h
        subst h4
        simp
      · rfl
    rw [heq]
    refine (Erdos287.ClassicalDI.CorrectedBound.sameSignExceptionalProfile_upper hR (U : ℝ) g hY
      ⟨r, hsp⟩ hr).trans_eq ?_
    unfold Dg
    ring
  · exact absurd rfl h1
  · rw [norm_zero]
    have h0 := mul_nonneg hC hYpow
    unfold Dg
    linarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/Profile.lean (this project)
section
namespace BlueMod.Exc

theorem b_profile : SpecProfile repoSpecData := by
  intro R s Y g U r hR hs hY
  rcases hs with rfl | rfl
  · exact ⟨fun hr => profile_same_exc R Y g U r hR hY hr, fun hr => profile_same_reg R Y g U r hR hY hr⟩
  · exact ⟨fun hr => profile_opp_exc R Y g U r hR hY hr, fun hr => profile_opp_reg R Y g U r hR hY hr⟩

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Bridge.lean (this project)
section
namespace BlueMod.Exc

theorem exists_specData : ∃ D : SpecData, SpecOK D :=
  ⟨repoSpecData, ⟨b_trace, b_cauchy, b_support, b_profile, b_excCoercive, b_regWindows, b_jSide, b_petDiag,
    b_holo⟩⟩

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Spectral.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Filter Topology
open Erdos287.BesselTransform (LogTest derivativeBudget derivativeBudget_nonneg)

lemma Dg_nonneg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) : 0 ≤ Dg g := by
  have hb := derivativeBudget_nonneg g
  have hl : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  unfold Dg
  have : 0 ≤ 1 + Real.log (2 * Y) := by linarith
  positivity

lemma half_le_norm_sgnC (s : ℤ) (hs : s = 1 ∨ s = -1) : (1/2 : ℝ) ≤ ‖sgnC s‖ := by
  rcases hs with rfl | rfl
  · simp [sgnC]; norm_num
  · have h : sgnC (-1) = ((2 / Real.pi : ℝ) : ℂ) := by simp [sgnC]
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]

theorem kls (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y), TracePt R m s J Y →
      ‖geomSum R m s J g β‖ ≤ K * Dg g * max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ) *
        Real.sqrt (((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R)) *
        Real.sqrt (1 + J / R) * Anorm J β := by
  obtain ⟨D, hD⟩ := exists_specData
  obtain ⟨KM, hKM, hM⟩ := fixedIndexMass D hD.excCoercive hD.regWindows δ hδ
  obtain ⟨KH, hKH, hHol⟩ := fixedIndexHolo D hD.petDiag δ hδ
  obtain ⟨Kj, hKj, hj⟩ := hD.jSide
  obtain ⟨Kh, hKh, hh⟩ := hD.holo
  refine ⟨2 * (Kh * Real.sqrt (1 + KH) + Real.sqrt (4 * KM) * Real.sqrt Kj), by positivity, ?_⟩
  intro R m s J β Y g hpt
  obtain ⟨hR, hm, hJ, hs, hY⟩ := hpt
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hXm : 1 ≤ Xm R m := le_max_left _ _
  have hXJ : 1 ≤ XJ R J := le_max_left _ _
  have hg0 : 0 ≤ gR R m := by unfold gR; positivity
  set A : ℝ := Anorm J β with hAdef
  set G : ℝ := max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ) with hGdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ δ * (1 + Real.sqrt (gR R m * m * Xm R m) / R) with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hG1 : 1 ≤ G := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hDg : 0 ≤ Dg g := Dg_nonneg g hY
  have hFm1 : 1 ≤ Fm := by
    have h1 : 1 ≤ ((R : ℝ) * m * Xm R m) ^ δ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR1 hm1) hXm) hδ.le
    have h2 : 1 ≤ 1 + Real.sqrt (gR R m * m * Xm R m) / R := by
      have : 0 ≤ Real.sqrt (gR R m * m * Xm R m) / R := by positivity
      linarith
    nlinarith

  have hMm : ∀ U : ℕ, ∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
      ∫ r in regBand, regW 1 r ∂D.μ R m U ≤ 4 * KM * Fm := by
    intro U
    have h := hM R (m : ℤ) U (Xm R m) 1 hR (by exact_mod_cast hm.ne') hXm le_rfl
    simp only [Int.natAbs_natCast] at h
    refine h.trans (le_of_eq ?_)
    rw [hFdef]; ring

  have hmaass : ∀ U : ℕ, ‖D.maass R m s J β Y g U‖ ≤
      Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) := by
    intro U
    have h6 := maass_bound D hD.cauchy hD.support hD.profile R m s J β Y g U (Xm R m) (XJ R J)
      ⟨hR, hm, hJ, hs, hY⟩ hXm hXJ
    refine h6.trans ?_
    have s1 : Real.sqrt (∫ r in excBand, excW (Xm R m) r ∂D.μ R m U +
        ∫ r in regBand, regW 1 r ∂D.μ R m U) ≤ Real.sqrt (4 * KM) * Real.sqrt Fm := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hMm U)
    have s2 : Real.sqrt (∫ r in excBand, excW (XJ R J) r ∂D.ν R s J β U +
        ∫ r in regBand, regW 1 r ∂D.ν R s J β U) ≤ Real.sqrt Kj * W * A := by
      calc _ ≤ Real.sqrt (Kj * (1 + J / R) * A ^ 2) := Real.sqrt_le_sqrt (hj R s J β U hR hJ hs)
        _ = Real.sqrt Kj * W * A := by
          have : 0 ≤ 1 + J / (R : ℝ) := by
            have : 0 ≤ J / (R : ℝ) := by
              have hJ0 : 0 ≤ J := by linarith
              positivity
            linarith
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hKj.le, Real.sqrt_sq hA0]
    have hDG : 0 ≤ Dg g * G := mul_nonneg hDg (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left s1 hDG) s2 (Real.sqrt_nonneg _)
      (mul_nonneg hDG (by positivity))

  have hpetB : ∀ w : ℕ, 1 ≤ w → D.pet R m w ≤ KH * Fm := by
    intro w hw
    obtain ⟨-, h⟩ := hHol R m w hR hm hw
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hKH.le)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hXm) hδ.le
    · have : Real.sqrt (gR R m * m) ≤ Real.sqrt (gR R m * m * Xm R m) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hXm)
      have h' : Real.sqrt (gR R m * m) / R ≤ Real.sqrt (gR R m * m * Xm R m) / R :=
        div_le_div_of_nonneg_right this (by positivity)
      linarith
  have hholo := hh R m s J β Y g (KH * Fm) ⟨hR, hm, hJ, hs, hY⟩ (by positivity) hpetB
  have hsq : Real.sqrt (1 + KH * Fm) ≤ Real.sqrt (1 + KH) * Real.sqrt Fm := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hholo' : ‖D.holo R m s J β Y g‖ ≤ Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A := by
    refine hholo.trans ?_
    have h0 : 0 ≤ Kh * Dg g := mul_nonneg hKh.le hDg
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq h0) le_rfl hW0
      (mul_nonneg h0 (by positivity))) le_rfl hA0 (by positivity)

  set V : ℝ := Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A +
    Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) with hVdef
  have hV : ∀ U : ℕ, ‖D.holo R m s J β Y g - D.maass R m s J β Y g U‖ ≤ V := fun U =>
    (norm_sub_le _ _).trans (add_le_add hholo' (hmaass U))
  have hle : ‖sgnC s * geomSum R m s J g β‖ ≤ V :=
    le_of_tendsto' (hD.trace R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩).norm hV
  rw [norm_mul] at hle
  have hsg := half_le_norm_sgnC s hs
  have hgeo : ‖geomSum R m s J g β‖ ≤ 2 * V := by
    nlinarith [norm_nonneg (geomSum R m s J g β)]

  set Q : ℝ := Dg g * G * Real.sqrt Fm * W * A with hQdef
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ G := by linarith
    positivity
  have hP0 : 0 ≤ Dg g * Real.sqrt Fm * W * A := by positivity
  have h1 : Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A ≤ Kh * Real.sqrt (1 + KH) * Q := by
    have : Dg g * Real.sqrt Fm * W * A ≤ Q := by
      rw [hQdef]
      calc Dg g * Real.sqrt Fm * W * A = 1 * (Dg g * Real.sqrt Fm * W * A) := by ring
        _ ≤ G * (Dg g * Real.sqrt Fm * W * A) := mul_le_mul_of_nonneg_right hG1 hP0
        _ = Dg g * G * Real.sqrt Fm * W * A := by ring
    calc Kh * Dg g * (Real.sqrt (1 + KH) * Real.sqrt Fm) * W * A
        = (Kh * Real.sqrt (1 + KH)) * (Dg g * Real.sqrt Fm * W * A) := by ring
      _ ≤ (Kh * Real.sqrt (1 + KH)) * Q := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : Dg g * G * (Real.sqrt (4 * KM) * Real.sqrt Fm) * (Real.sqrt Kj * W * A) =
      Real.sqrt (4 * KM) * Real.sqrt Kj * Q := by rw [hQdef]; ring
  calc ‖geomSum R m s J g β‖ ≤ 2 * V := hgeo
    _ ≤ 2 * (Kh * Real.sqrt (1 + KH) * Q + Real.sqrt (4 * KM) * Real.sqrt Kj * Q) := by
        rw [hVdef, h2]; linarith
    _ = 2 * (Kh * Real.sqrt (1 + KH) + Real.sqrt (4 * KM) * Real.sqrt Kj) * Dg g * G *
          Real.sqrt Fm * W * A := by rw [hQdef]; ring

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/BridgeSame.lean (this project)
section
namespace BlueMod.CRK

open Filter MeasureTheory
open scoped Topology
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient)
open Erdos287.SpectralResolution (spectrumMatrixSpectralIntegral)


set_option maxHeartbeats 800000 in
noncomputable def crkSameTerm (R m : ℕ) {a b : ℝ} (g : WinTest a b) (U j : ℕ) : ℂ :=
  if h : 0 < R ∧ 0 < m ∧ 0 < j then
    if R = 1 then
      spectrumMatrixSpectralIntegral (bandLaplacian h.1 (U : ℝ)) (bandLaplacian_isSelfAdjoint h.1 (U : ℝ))
        (fun t => crkMult 1 g.physical (t : ℝ))
        (bandRadialCoefficient h.1 (U : ℝ) (j : ℤ) (by have := h.2.2; omega))
        (bandRadialCoefficient h.1 (U : ℝ) (m : ℤ) (by have := h.2.1; omega))
    else
      spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
        (fun t => crkMult 1 g.physical (t : ℝ))
        (Erdos287.MaassPoincare.CuspTransport.unitary (Exc.frickeData R) h.1
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (j : ℤ) (by have := h.2.2; omega)))
        (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (m : ℤ) (by have := h.2.1; omega))
  else 0

set_option maxHeartbeats 800000 in
lemma crkMult_one_eq_pos {a b : ℝ} (g : WinTest a b) :
    (fun e => crkMult 1 g.physical e) = SearsW.KuznetsovRadial.sameSignPositiveMultiplier g := by
  funext e
  rw [crkMult_one_eq]
  rfl

set_option maxHeartbeats 800000 in
theorem crkSame_column_ord {m j : ℕ} (hm : 0 < m) (hj : 0 < j) {a b : ℝ} (ha : 0 < a) (g : WinTest a b) :
    Tendsto (fun U : ℕ => crkHoloTerm 1 m 1 g j - crkSameTerm 1 m g U j) atTop
      (𝓝 (Exc.sgnC 1 * Exc.geomOne 1 m 1 a g.physical j)) := by
  have ht := SearsW.KuznetsovRadial.nAtive_sameSign_ordinary_trace (N := 1) Nat.one_pos hm hj g ha
  have hmz : ((m : ℤ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hjz : ((j : ℤ)) ≠ 0 := by exact_mod_cast hj.ne'
  rw [Exc.dict_ord m j 1 (j : ℤ) hmz hjz (Or.inl rfl) (by ring) ha g.physical] at ht
  have hs1 : Exc.sgnC 1 = 1 := by unfold Exc.sgnC; rw [if_pos rfl]
  rw [hs1, one_mul]
  refine ht.congr (fun U => ?_)
  have h : 0 < 1 ∧ 0 < m ∧ 0 < j := ⟨Nat.one_pos, hm, hj⟩
  have hH : crkHoloTerm 1 m 1 g j = SearsW.KuznetsovRadial.neumannHolomorphicSpectrum g 1 m j := by
    unfold crkHoloTerm
    rw [dif_pos ⟨Nat.one_pos, rfl⟩, if_pos rfl]
    rfl
  have hM : crkSameTerm 1 m g U j =
      SearsW.KuznetsovRadial.sameSignOrdinaryMaassBandPairing Nat.one_pos (U : ℝ) g m j hm hj := by
    unfold crkSameTerm SearsW.KuznetsovRadial.sameSignOrdinaryMaassBandPairing
    rw [dif_pos h, if_pos rfl]
    simp only [crkMult_one_eq_pos g]
  rw [hH, hM]

set_option maxHeartbeats 800000 in
theorem crkSame_column_mixed {R m j : ℕ} (hR : 1 < R) (hm : 0 < m) (hj : 0 < j) {a b : ℝ} (ha : 0 < a)
    (g : WinTest a b) :
    Tendsto (fun U : ℕ => crkHoloTerm R m 1 g j - crkSameTerm R m g U j) atTop
      (𝓝 (Exc.sgnC 1 * Exc.geomOne R m 1 a g.physical j)) := by
  haveI : NeZero (R * 1) := ⟨by omega⟩
  have hR0 : 0 < R := by omega
  have ht := SearsW.KuznetsovRadial.nAtive_sameSign_mixed_trace (Exc.frickeData R) hR Nat.one_pos hm hj g ha
  have hmz : ((m : ℤ)) ≠ 0 := by exact_mod_cast hm.ne'
  have hjz : ((j : ℤ)) ≠ 0 := by exact_mod_cast hj.ne'
  rw [Exc.dict_mixed R m j 1 (j : ℤ) hR0 hmz hjz (Or.inl rfl) (by ring) ha g.physical] at ht
  have hs1 : Exc.sgnC 1 = 1 := by unfold Exc.sgnC; rw [if_pos rfl]
  rw [hs1, one_mul]
  refine ht.congr (fun U => ?_)
  have h : 0 < R ∧ 0 < m ∧ 0 < j := ⟨hR0, hm, hj⟩
  have hH : crkHoloTerm R m 1 g j =
      SearsW.DoubleHeight.mixedNeumannHolomorphicSpectrum (Exc.frickeData R) hR0 g m j := by
    unfold crkHoloTerm
    rw [dif_pos ⟨hR0, rfl⟩, if_neg (by omega)]
    rfl
  have hM : crkSameTerm R m g U j =
      SearsW.KuznetsovRadial.sameSignMixedMaassBandPairing (Exc.frickeData R) hR0 Nat.one_pos (U : ℝ) g m j
        hm hj := by
    unfold crkSameTerm SearsW.KuznetsovRadial.sameSignMixedMaassBandPairing
    rw [dif_pos h, if_neg (by omega)]
    simp only [crkMult_one_eq_pos g]
  rw [hH, hM]

set_option maxHeartbeats 800000 in
theorem crkSame_column {R m j : ℕ} (hR : 0 < R) (hm : 0 < m) (hj : 0 < j) {a b : ℝ} (ha : 0 < a)
    (g : WinTest a b) :
    Tendsto (fun U : ℕ => crkHoloTerm R m 1 g j - crkSameTerm R m g U j) atTop
      (𝓝 (Exc.sgnC 1 * Exc.geomOne R m 1 a g.physical j)) := by
  rcases Nat.lt_or_ge 1 R with h1 | h1
  · exact crkSame_column_mixed h1 hm hj ha g
  · obtain rfl : R = 1 := by omega
    exact crkSame_column_ord hm hj ha g

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Bridge.lean (this project)
section
namespace BlueMod.CRK

open Filter MeasureTheory
open scoped Topology
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient operatorCoordinate)
open Erdos287.SpectralResolution (spectrumMatrixSpectralIntegral)


set_option maxHeartbeats 800000 in
noncomputable def crkMaassTerm (R m : ℕ) (s : ℤ) {a b : ℝ} (g : WinTest a b) (U j : ℕ) : ℂ :=
  if s = 1 then crkSameTerm R m g U j else -Exc.oppTermF (crkFamily g) R m U j

set_option maxHeartbeats 800000 in
noncomputable def crkMaass (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (a b : ℝ) (g : WinTest a b) (U : ℕ) : ℂ :=
  ∑ j ∈ Jd J, β j * crkMaassTerm R m s g U j

set_option maxHeartbeats 800000 in
noncomputable def crkData : CRKData where
  base := Exc.repoSpecData
  maass := crkMaass
  holo := crkHolo

set_option maxHeartbeats 800000 in
lemma crkHolo_neg (R m : ℕ) (s : ℤ) (hs : s ≠ 1) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b) :
    crkHolo R m s J β a b g = ∑ j ∈ Jd J, β j * (0 : ℂ) := by
  unfold crkHolo crkHoloTerm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_neg (fun h => hs h.2)]

set_option maxHeartbeats 800000 in
lemma crkMaass_neg (R m : ℕ) (s : ℤ) (hs : s ≠ 1) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b) (U : ℕ) :
    crkMaass R m s J β a b g U = ∑ j ∈ Jd J, β j * (-Exc.oppTermF (crkFamily g) R m U j) := by
  unfold crkMaass crkMaassTerm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_neg hs]

set_option maxHeartbeats 800000 in
theorem crk_trace_same (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b)
    (hR : 0 < R) (hm : 0 < m) (ha : 0 < a) :
    Tendsto (fun U : ℕ => crkHolo R m 1 J β a b g - crkMaass R m 1 J β a b g U) atTop
      (𝓝 (Exc.sgnC 1 * Exc.geomSumL R m 1 J a g.physical β)) := by
  refine Exc.trace_assemble R m 1 J β a g.physical (Exc.sgnC 1) (fun j => crkHoloTerm R m 1 g j)
    (fun U j => crkMaassTerm R m 1 g U j) fun j hj => ?_
  have hj0 : 0 < j := by have := (Finset.mem_Ioc.mp hj).1; omega
  refine (crkSame_column hR hm hj0 ha g).congr (fun U => ?_)
  unfold crkMaassTerm
  rw [if_pos rfl]

set_option maxHeartbeats 800000 in
theorem crk_cauchy_same (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b) (U : ℕ)
    (hR : 0 < R) (hm : 0 < m) (hJ : 1 / 2 ≤ J) (ha : 0 < a) :
    ‖crkMaass R m 1 J β a b g U‖ ≤
      Real.sqrt (∫ r, ‖crkMult 1 g.physical r‖ ∂Exc.specMu R m U) *
        Real.sqrt (∫ r, ‖crkMult 1 g.physical r‖ ∂Exc.specNu R 1 J β U) := by
  have hc := Exc.cauchy_same_gen (crkMult 1 g.physical) (continuousOn_crkMult_one g ha) R m J β U
    (fun _ => 1) hR hm continuous_const (fun _ => one_pos)
  simp only [mul_one, div_one] at hc
  have he : crkMaass R m 1 J β a b g U = ∑ j ∈ Jd J, β j * Exc.sameTermF (crkMult 1 g.physical) R m U j := by
    unfold crkMaass crkMaassTerm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos rfl]
    rfl
  rw [he]
  exact hc

set_option maxHeartbeats 800000 in
theorem crk_cauchy_opp_of_ae (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b) (U : ℕ)
    (hR : 0 < R) (hm : 0 < m) (hJ : 1 / 2 ≤ J) (ha : 0 < a)
    (hμ : ∀ᵐ r ∂Exc.specMu R m U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) ∧ 0 < r)
    (hν : ∀ᵐ r ∂Exc.specNu R (-1) J β U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) ∧ 0 < r) :
    ‖crkMaass R m (-1) J β a b g U‖ ≤
      Real.sqrt (∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specMu R m U) *
        Real.sqrt (∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specNu R (-1) J β U) := by
  have hc := Exc.cauchy_opp_gen (crkFamily g) R m J β U (fun _ => 1) hR hm hJ continuous_const
    (fun _ => one_pos)
  have hpt : ∀ r (hr : r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ))), 0 < r →
      Exc.extF (crkFamily g) hR U r = crkMult (-1) g.physical r := by
    intro r hr hr0
    have hq : (operatorCoordinate (bandLaplacian hR (U : ℝ))) ⟨r, hr⟩ = r := rfl
    have key := crkOppProfile_apply (operatorCoordinate (bandLaplacian hR (U : ℝ)))
      (g.physical_contDiff ha).continuous ha g.physical_cut ⟨r, hr⟩ (by rw [hq]; exact hr0)
    rw [hq] at key
    have hF : Exc.extF (crkFamily g) hR U r =
        crkOppProfile (operatorCoordinate (bandLaplacian hR (U : ℝ))) g.physical ⟨r, hr⟩ := by
      unfold Exc.extF
      rw [dif_pos hr]
      rfl
    rw [hF, key]
  have e1 : ∫ r, ‖Exc.extF (crkFamily g) hR U r‖ * 1 ∂Exc.specMu R m U =
      ∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specMu R m U := by
    refine integral_congr_ae (hμ.mono fun r hr => ?_)
    simp only [mul_one]
    rw [hpt r hr.1 hr.2]
  have e2 : ∫ r, ‖Exc.extF (crkFamily g) hR U r‖ / 1 ∂Exc.specNu R (-1) J β U =
      ∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specNu R (-1) J β U := by
    refine integral_congr_ae (hν.mono fun r hr => ?_)
    simp only [div_one]
    rw [hpt r hr.1 hr.2]
  rw [e1, e2] at hc
  rw [crkMaass_neg R m (-1) (by decide) J β g U]
  simp only [mul_neg, Finset.sum_neg_distrib, norm_neg]
  exact hc

set_option maxHeartbeats 800000 in
theorem crk_cauchy_opp (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) {a b : ℝ} (g : WinTest a b) (U : ℕ)
    (hR : 0 < R) (hm : 0 < m) (hJ : 1 / 2 ≤ J) (ha : 0 < a) :
    ‖crkMaass R m (-1) J β a b g U‖ ≤
      Real.sqrt (∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specMu R m U) *
        Real.sqrt (∫ r, ‖crkMult (-1) g.physical r‖ ∂Exc.specNu R (-1) J β U) := by
  have hpos : ∀ r : ℝ, r ∈ Set.Icc (3 / 16 : ℝ) (U : ℝ) → 0 < r := fun r hr => by
    have := hr.1; linarith
  have hsμ := (Exc.b_support.1 R (m : ℤ) U hR (by exact_mod_cast hm.ne')).2
  have hsν := (Exc.b_support.2 R (-1) J β U hR hJ (Or.inr rfl)).2
  refine crk_cauchy_opp_of_ae R m J β g U hR hm hJ ha ?_ ?_
  · filter_upwards [Exc.specMu_ae_spectrum' R m U hR hm, measure_eq_zero_iff_ae_notMem.mp hsμ] with r h1 h2
    exact ⟨h1, hpos r (by simpa using h2)⟩
  · filter_upwards [Exc.specNu_ae_spectrum' R (-1) J β U hR hJ (Or.inr rfl),
      measure_eq_zero_iff_ae_notMem.mp hsν] with r h1 h2
    exact ⟨h1, hpos r (by simpa using h2)⟩

set_option maxHeartbeats 800000 in
theorem exists_crkData : ∃ D : CRKData, BaseOK D.base ∧ CRKOK D := by
  refine ⟨crkData, ⟨Exc.b_support, Exc.b_excCoercive, Exc.b_regWindows, Exc.b_jSide, Exc.b_petDiag⟩, ?_, ?_, ?_⟩
  · intro R m s J β a b g hpt ha
    obtain ⟨hR, hm, -, hs⟩ := hpt
    rcases hs with rfl | rfl
    · exact crk_trace_same R m J β g hR hm ha
    · have h := crk_trace_opp R m J β g hR hm ha
      change Tendsto (fun U : ℕ => crkHolo R m (-1) J β a b g - crkMaass R m (-1) J β a b g U) atTop _
      simp only [crkHolo_neg R m (-1) (by decide) J β g, crkMaass_neg R m (-1) (by decide) J β g]
      exact h
  · intro R m s J β a b g U hpt ha
    obtain ⟨hR, hm, hJ, hs⟩ := hpt
    rcases hs with rfl | rfl
    · exact crk_cauchy_same R m J β g U hR hm hJ ha
    · exact crk_cauchy_opp R m J β g U hR hm hJ ha
  · exact crkHolo_bound

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/Top.lean (this project)
section
namespace BlueMod.CRK

open BlueMod.Exc

lemma anorm_le_two' (J : ℝ) (β γ : ℕ → ℂ) (h : ∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) :
    Anorm J β ≤ 2 * Anorm J γ := by
  unfold Anorm
  have hs : ∑ j ∈ Jd J, ‖β j‖ ^ 2 ≤ 2 ^ 2 * ∑ j ∈ Jd J, ‖γ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      calc ‖β j‖ ^ 2 ≤ (2 * ‖γ j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h j) 2
        _ = 2 ^ 2 * ‖γ j‖ ^ 2 := by ring
  calc Real.sqrt (∑ j ∈ Jd J, ‖β j‖ ^ 2) ≤ Real.sqrt (2 ^ 2 * ∑ j ∈ Jd J, ‖γ j‖ ^ 2) :=
        Real.sqrt_le_sqrt hs
    _ = 2 * Real.sqrt (∑ j ∈ Jd J, ‖γ j‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma one_le_Zpar {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1 / 2 ≤ J)
    (hM : (m : ℝ) * J ≤ H ^ 2 * R) : 1 ≤ Zpar R m H J := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < Real.sqrt ((m : ℝ) * J) := Real.sqrt_pos.mpr (by nlinarith)
  have hle : Real.sqrt ((m : ℝ) * J) ≤ H * Real.sqrt R := by
    calc Real.sqrt ((m : ℝ) * J) ≤ Real.sqrt (H ^ 2 * R) := Real.sqrt_le_sqrt hM
      _ = H * Real.sqrt R := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  unfold Zpar
  rw [le_div_iff₀ hpos, one_mul]
  exact hle

lemma sqrtF_le (ε : ℝ) (hε : 0 < ε) {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H)
    (hJ : 1 / 2 ≤ J) :
    Real.sqrt (((R : ℝ) * m) ^ ε * (1 + Real.sqrt (gR R m * m) / R)) ≤
      2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (1 / 2 : ℝ) *
        Real.sqrt (1 + Real.sqrt (gR R m * m) / R) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hRm : 1 ≤ (R : ℝ) * m := one_le_mul_of_one_le_of_one_le hR1 hm1
  have hsR : 1 ≤ Real.sqrt (R : ℝ) := Real.one_le_sqrt.mpr hR1
  have hC : 1 ≤ H * Real.sqrt R := one_le_mul_of_one_le_of_one_le hH hsR
  set y : ℝ := ((R : ℝ) * m) ^ ε with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hRm hε.le
  have hS0 : 0 ≤ 1 + Real.sqrt (gR R m * m) / R := by positivity
  have hsy : Real.sqrt y ≤ y := by
    calc Real.sqrt y ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = y := Real.sqrt_sq (by linarith)
  have hy2 : y ≤ 2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε := by
    have hle : (R : ℝ) * m ≤ 2 * ((R : ℝ) * m * J * (H * Real.sqrt R)) := by
      have h2 : 1 ≤ 2 * J * (H * Real.sqrt R) := by nlinarith
      nlinarith
    calc y ≤ (2 * ((R : ℝ) * m * J * (H * Real.sqrt R))) ^ ε :=
          Real.rpow_le_rpow (by positivity) hle hε.le
      _ = 2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε :=
          Real.mul_rpow (by norm_num) (by nlinarith)
  have hM1 : 1 ≤ max 1 (Tsh R m H J) ^ (1 / 2 : ℝ) := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  rw [Real.sqrt_mul (by linarith)]
  calc Real.sqrt y * Real.sqrt (1 + Real.sqrt (gR R m * m) / R)
      ≤ (2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε) *
          Real.sqrt (1 + Real.sqrt (gR R m * m) / R) :=
        mul_le_mul_of_nonneg_right (hsy.trans hy2) (Real.sqrt_nonneg _)
    _ ≤ 2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (1 / 2 : ℝ) *
          Real.sqrt (1 + Real.sqrt (gR R m * m) / R) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h0 : 0 ≤ 2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε := by positivity
        nlinarith

theorem crk_transition : RegionBound (fun R m H J τ =>
    (RegST2 R m H J τ ∧ ¬ (R = 1 ∧ J < 1)) ∧ Zpar R m H J < Z0) (1/2) := by
  intro ω hω ε hε
  obtain ⟨D, h0, hD⟩ := exists_crkData
  obtain ⟨KM, hKM, hMel⟩ := crk_mellin ω hω
  obtain ⟨KS, hKS, hS⟩ := crk_geom_bound D h0 hD xlo_pos xlo_le_Xmax ε hε
  refine ⟨KM * KS * 2 * 2 ^ ε * 2, by positivity, ?_⟩
  intro R m H J τ s γ hA hP
  obtain ⟨⟨hST, -⟩, hZ⟩ := hP
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have hM : (m : ℝ) * J ≤ H ^ 2 * R := hST.2
  have hZ1 := one_le_Zpar hR hm hH hJ hM
  set F : ℝ := ((R : ℝ) * m) ^ ε * (1 + Real.sqrt (gR R m * m) / R) with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  set A : ℝ := Anorm J γ with hAdef
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set B : ℝ := KS * Real.sqrt F * W * (2 * A) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hhyp : ∀ (g : WinTest xlo Xmax) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      ‖geomSumL R m s J xlo g.physical β‖ ≤ B * budget g := by
    intro g β hβ
    have h := hS R m s J β g ⟨hR, hm, hJ, hs⟩
    have hAβ := anorm_le_two' J β γ hβ
    have hb := budget_nonneg g
    calc ‖geomSumL R m s J xlo g.physical β‖ ≤ KS * budget g * Real.sqrt F * W * Anorm J β := h
      _ ≤ KS * budget g * Real.sqrt F * W * (2 * A) :=
          mul_le_mul_of_nonneg_left hAβ (by positivity)
      _ = B * budget g := by rw [hBdef]; ring
  have hL := hMel R m H J τ s γ B ⟨hR, hm, hH, hJ, hs⟩ hZ1 hZ hB0 hhyp
  have hF := sqrtF_le ε hε hR hm hH hJ (H := H)
  have hstar := starRHS_le_shape ε R m H J τ γ hR hH hJ hM
  have hC0 : 0 ≤ (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A := by
    have : 0 ≤ H := by linarith
    positivity
  have hK0 : 0 ≤ KM * KS * 2 := by positivity
  calc LHS ω R m H J τ s γ ≤ KM * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := hL
    _ = (KM * KS * 2) * ((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) * Real.sqrt F := by
        rw [hBdef]; ring
    _ ≤ (KM * KS * 2) * ((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (2 ^ ε * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (1 / 2 : ℝ) *
            Real.sqrt (1 + Real.sqrt (gR R m * m) / R)) :=
        mul_le_mul_of_nonneg_left hF (mul_nonneg hK0 hC0)
    _ = (KM * KS * 2 * 2 ^ ε) * starRHS ε R m H J τ γ := by
        rw [hWdef, hAdef]; unfold starRHS; ring
    _ ≤ (KM * KS * 2 * 2 ^ ε) * (2 * shape (1/2) ε R m H J τ γ) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = KM * KS * 2 * 2 ^ ε * 2 * shape (1/2) ε R m H J τ γ := by ring

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Transition.lean (this project)
section
namespace BlueMod.Exc

theorem leaf_exc_transition : RegionBound (fun R m H J τ =>
    (RegST2 R m H J τ ∧ ¬ (R = 1 ∧ J < 1)) ∧ Zpar R m H J < Z0) (1/2) :=
  BlueMod.CRK.crk_transition

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/Top.lean (this project)
section
namespace BlueMod.Exc

open Erdos287.BesselTransform (LogTest derivativeBudget derivativeBudget_nonneg)

lemma anorm_le_two (J : ℝ) (β γ : ℕ → ℂ) (h : ∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) :
    Anorm J β ≤ 2 * Anorm J γ := by
  unfold Anorm
  have hs : ∑ j ∈ Jd J, ‖β j‖ ^ 2 ≤ 2 ^ 2 * ∑ j ∈ Jd J, ‖γ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      calc ‖β j‖ ^ 2 ≤ (2 * ‖γ j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h j) 2
        _ = 2 ^ 2 * ‖γ j‖ ^ 2 := by ring
  calc Real.sqrt (∑ j ∈ Jd J, ‖β j‖ ^ 2) ≤ Real.sqrt (2 ^ 2 * ∑ j ∈ Jd J, ‖γ j‖ ^ 2) :=
        Real.sqrt_le_sqrt hs
    _ = 2 * Real.sqrt (∑ j ∈ Jd J, ‖γ j‖ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem exc_main_Zlarge : RegionBound (fun R m H J τ =>
    (RegST2 R m H J τ ∧ ¬ (R = 1 ∧ J < 1)) ∧ ¬ Zpar R m H J < Z0) (1/2) := by
  intro ω hω ε hε
  obtain ⟨KM, hKM, hMel⟩ := exc_mellin' ω hω
  obtain ⟨KS, hKS, hS⟩ := kls (ε / 8) (by positivity)
  obtain ⟨KA, hKA, hAr⟩ := exc_arith' ε hε
  refine ⟨KM * KS * (2 * Real.exp 200) * 2 * KA * 2, by positivity, ?_⟩
  intro R m H J τ s γ hA hP
  obtain ⟨⟨hST, -⟩, hZ⟩ := hP
  have hZ' : Z0 ≤ Zpar R m H J := not_lt.mp hZ
  obtain ⟨hR, hm, hH, hJ, hs⟩ := hA
  have hY : 1 ≤ Ypar R m H J := by
    unfold Ypar; unfold Z0 at hZ'; linarith
  set Y : ℝ := Ypar R m H J with hYdef
  set G : ℝ := max 1 (Y ^ 2 / (Xm R m * XJ R J)) ^ (1/4 : ℝ) with hGdef
  set Fm : ℝ := ((R : ℝ) * m * Xm R m) ^ (ε / 8) * (1 + Real.sqrt (gR R m * m * Xm R m) / R)
    with hFdef
  set W : ℝ := Real.sqrt (1 + J / R) with hWdef
  set A : ℝ := Anorm J γ with hAdef
  set Lg : ℝ := 1 + Real.log (2 * Y) with hLgdef
  have hLg : 0 ≤ Lg := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Y by linarith)
    linarith
  have hG0 : 0 ≤ G := by positivity
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set B : ℝ := KS * (2 * Real.exp 200) * Lg * G * Real.sqrt Fm * W * (2 * A) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hhyp : ∀ (g : LogTest Y) (β : ℕ → ℂ), (∀ j, ‖β j‖ ≤ 2 * ‖γ j‖) →
      ‖geomSum R m s J g β‖ ≤ B * derivativeBudget g := by
    intro g β hβ
    have h := hS R m s J β Y g ⟨hR, hm, hJ, hs, hY⟩
    have hAβ := anorm_le_two J β γ hβ
    have hdb := derivativeBudget_nonneg g
    have hc : 0 ≤ KS * Dg g * G * Real.sqrt Fm * W := by
      unfold Dg; positivity
    calc ‖geomSum R m s J g β‖ ≤ KS * Dg g * G * Real.sqrt Fm * W * Anorm J β := h
      _ ≤ KS * Dg g * G * Real.sqrt Fm * W * (2 * A) := mul_le_mul_of_nonneg_left hAβ hc
      _ = B * derivativeBudget g := by rw [hBdef, hLgdef]; unfold Dg; ring
  have hL := hMel R m H J τ s γ B ⟨hR, hm, hH, hJ, hs⟩ hZ' hB0 hhyp
  have hAr' := hAr R m H J hR hm hH hJ hST.2 hZ'
  have hstar := starRHS_le_shape ε R m H J τ γ hR hH hJ hST.2
  have hC0 : 0 ≤ (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A := by
    have : 0 ≤ H := by linarith
    positivity
  have hK0 : 0 ≤ KM * KS * (2 * Real.exp 200) * 2 := by positivity
  calc LHS ω R m H J τ s γ ≤ KM * (1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * B := hL
    _ = (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (Lg * G * Real.sqrt Fm)) := by rw [hBdef]; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2) * (((1 + |τ|) ^ (7 : ℕ) * (H * Real.sqrt R) * W * A) *
          (KA * (((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * max 1 (Tsh R m H J) ^ (1/2 : ℝ) *
            Real.sqrt (1 + Real.sqrt (gR R m * m) / R)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAr' hC0) hK0
    _ = (KM * KS * (2 * Real.exp 200) * 2 * KA) * starRHS ε R m H J τ γ := by
        rw [hWdef, hAdef]; unfold starRHS; ring
    _ ≤ (KM * KS * (2 * Real.exp 200) * 2 * KA) * (2 * shape (1/2) ε R m H J τ γ) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = KM * KS * (2 * Real.exp 200) * 2 * KA * 2 * shape (1/2) ε R m H J τ γ := by ring

end BlueMod.Exc

namespace BlueMod

open Exc in

theorem leaf_spectral_main' : RegionBound RegST2 (1/2) := by
  refine RegionBound.split (fun R _ _ J _ => R = 1 ∧ J < 1) leaf_exc_rankOne ?_
  exact RegionBound.split (fun R m H J _ => Zpar R m H J < Z0) leaf_exc_transition exc_main_Zlarge

end BlueMod
end

