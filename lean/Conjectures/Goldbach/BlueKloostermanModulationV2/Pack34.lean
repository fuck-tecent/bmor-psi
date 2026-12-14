import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack32
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 34 of 64).
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/RepoData.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open scoped ComplexConjugate
open Erdos287.BesselTransform (LogTest sameSignTransform holomorphicTransform)
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient)
open Erdos287.SpectralResolution (complexContinuousCalculus spectrumMatrixSpectralIntegral)
open Erdos287.HolomorphicPoincare (nAtiveSpectralBasis spectralCoefficient)
open Erdos287.HolomorphicSieve (qCoefficient cuspTranslate)

def frickeData (R : ℕ) : Erdos287.CuspNormalizer.Data R 1 where
  a := 0
  b := -1
  c := 1
  d := 0
  bezout := by simp

noncomputable def jIdx (s : ℤ) (J : ℝ) : Finset ℤ := (Jd J).image (fun j : ℕ => s * (j : ℤ))

def jCoef (β : ℕ → ℂ) (n : ℤ) : ℂ := β n.natAbs

noncomputable def repoSameMult {Y : ℝ} (g : LogTest Y) (e : ℝ) : ℂ :=
  if 1 / 4 ≤ e then
    sameSignTransform g.physical (Real.sqrt (e - 1 / 4) : ℂ) /
      (Real.cosh (Real.pi * Real.sqrt (e - 1 / 4)) : ℂ)
  else
    sameSignTransform g.physical ((Real.sqrt (1 / 4 - e) : ℂ) * Complex.I) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - e)) : ℂ)

noncomputable def repoSameOrdPairing {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (fun t => repoSameMult g (t : ℝ))
    (bandRadialCoefficient hN U m (by exact_mod_cast hm.ne'))
    (bandRadialCoefficient hN U n (by exact_mod_cast hn.ne'))

noncomputable def repoSameMixedPairing {u v : ℕ} (w : Erdos287.CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (U : ℝ) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ℂ :=
  spectrumMatrixSpectralIntegral (bandLaplacian (Nat.mul_pos hu hv) U)
    (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
    (fun t => repoSameMult g (t : ℝ))
    (Erdos287.MaassPoincare.CuspTransport.unitary w hu
      (bandRadialCoefficient (Nat.mul_pos hu hv) U m (by exact_mod_cast hm.ne')))
    (bandRadialCoefficient (Nat.mul_pos hu hv) U n (by exact_mod_cast hn.ne'))

noncomputable def repoNeumannWeight {Y : ℝ} (g : LogTest Y) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) / (Real.pi : ℂ) * (-Complex.I) ^ (2 * (k + 1)) *
    holomorphicTransform g.physical (2 * k + 1)

noncomputable def repoNeumannSpec {Y : ℝ} (g : LogTest Y) (N n m : ℕ) [NeZero N] : ℂ :=
  ∑' k : ℕ, repoNeumannWeight g k *
    ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))

noncomputable def repoMixedNeumannSpec {u v : ℕ} [NeZero (u * v)] (A : Erdos287.CuspNormalizer.Data u v)
    (hu : 0 < u) {Y : ℝ} (g : LogTest Y) (n m : ℕ) : ℂ :=
  ∑' k : ℕ, repoNeumannWeight g k *
    ∑' i : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient (cuspTranslate A.inverse hu
            ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i)) m))

noncomputable def repoPetScale (w n : ℕ) : ℝ :=
  ((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1)

noncomputable def specMu (R : ℕ) (n : ℤ) (U : ℕ) : Measure ℝ := FI.repoMu R {n} FI.one (U : ℝ)

noncomputable def specNu (R : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) : Measure ℝ :=
  FI.repoMu R (jIdx s J) (fun n => conj (jCoef β n)) (U : ℝ)

open Classical in

noncomputable def specMult (R : ℕ) (s : ℤ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ) : ℂ :=
  if hR : 0 < R then
    if hr : r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) then
      if s = 1 then repoSameMult g r
      else Erdos287.SpectralProbe.oppositeRegularProfile hR (U : ℝ) g ⟨r, hr⟩
    else 0
  else 0

noncomputable def maassTerm (R m : ℕ) (s : ℤ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (j : ℕ) : ℂ :=
  if h : 0 < R ∧ 0 < m ∧ 0 < j then
    if s = 1 then
      if R = 1 then repoSameOrdPairing h.1 (U : ℝ) g m j h.2.1 h.2.2
      else repoSameMixedPairing (frickeData R) h.1 Nat.one_pos (U : ℝ) g m j h.2.1 h.2.2
    else
      -(if R = 1 then
          Inner.inner ℂ (bandRadialCoefficient h.1 (U : ℝ) (-(j : ℤ)) (by have := h.2.2; omega))
            (complexContinuousCalculus (bandLaplacian h.1 (U : ℝ))
              (bandLaplacian_isSelfAdjoint h.1 (U : ℝ))
              (Erdos287.SpectralProbe.oppositeRegularProfile h.1 (U : ℝ) g)
              (bandRadialCoefficient h.1 (U : ℝ) (m : ℤ) (by have := h.2.1; omega)))
        else
          Inner.inner ℂ (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
              (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (-(j : ℤ))
                (by have := h.2.2; omega)))
            (complexContinuousCalculus (bandLaplacian (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
              (bandLaplacian_isSelfAdjoint (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
              (Erdos287.SpectralProbe.oppositeRegularProfile (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) g)
              (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (m : ℤ)
                (by have := h.2.1; omega))))
  else 0

noncomputable def holoTerm (R m : ℕ) (s : ℤ) (Y : ℝ) (g : LogTest Y) (j : ℕ) : ℂ :=
  if h : 0 < R ∧ s = 1 then
    if R = 1 then
      haveI : NeZero R := ⟨h.1.ne'⟩
      repoNeumannSpec g R m j
    else
      haveI : NeZero (R * 1) := ⟨by have := h.1; omega⟩
      repoMixedNeumannSpec (frickeData R) h.1 g m j
  else 0

noncomputable def specMaass (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) (U : ℕ) : ℂ :=
  ∑ j ∈ Jd J, β j * maassTerm R m s Y g U j

noncomputable def specHolo (R m : ℕ) (s : ℤ) (J : ℝ) (β : ℕ → ℂ) (Y : ℝ) (g : LogTest Y) : ℂ :=
  ∑ j ∈ Jd J, β j * holoTerm R m s Y g j

noncomputable def specPet (R m w : ℕ) : ℝ :=
  if h : 0 < R then
    haveI : NeZero R := ⟨h.ne'⟩
    ∑' i : (nAtiveSpectralBasis R (2 * w)).index,
      repoPetScale w m * ‖qCoefficient ((nAtiveSpectralBasis R (2 * w)).forms i) m‖ ^ 2
  else 0

noncomputable def repoSpecData : SpecData where
  μ := specMu
  ν := specNu
  mult := specMult
  maass := specMaass
  holo := specHolo
  pet := specPet

noncomputable def geomOne (R m : ℕ) (s : ℤ) (l : ℝ) (φ : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range ⌊4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (l * Real.sqrt R)⌋₊,
    if (i+1).Coprime R then
      S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹) *
        (((1 : ℝ) / (((i+1 : ℕ) : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j (i+1))
    else 0

lemma geomSumL_eq_sum (R m : ℕ) (s : ℤ) (J l : ℝ) (φ : ℝ → ℂ) (β : ℕ → ℂ) :
    geomSumL R m s J l φ β = ∑ j ∈ Jd J, β j * geomOne R m s l φ j := rfl

lemma jIdx_ne_zero {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) : ∀ n ∈ jIdx s J, n ≠ 0 := by
  intro n hn
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
  have hj0 : 0 < j := by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  rcases hs with rfl | rfl <;> omega

lemma specPet_nonneg (R m w : ℕ) : 0 ≤ specPet R m w := by
  unfold specPet
  split_ifs
  · exact tsum_nonneg fun _ => mul_nonneg (by unfold repoPetScale; positivity) (by positivity)
  · exact le_rfl

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/CauchyOpp.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint bandRadialCoefficient)
open Erdos287.SpectralResolution (complexContinuousCalculus)

abbrev MultFamily : Type :=
  ∀ {N : ℕ} (hN : 0 < N) (U : ℝ), C(spectrum ℝ (bandLaplacian hN U), ℂ)

noncomputable def oppTermF (F : MultFamily) (R m : ℕ) (U : ℕ) (j : ℕ) : ℂ :=
  if h : 0 < R ∧ 0 < m ∧ 0 < j then
    if R = 1 then
      Inner.inner ℂ (bandRadialCoefficient h.1 (U : ℝ) (-(j : ℤ)) (by have := h.2.2; omega))
        (complexContinuousCalculus (bandLaplacian h.1 (U : ℝ))
          (bandLaplacian_isSelfAdjoint h.1 (U : ℝ)) (F h.1 (U : ℝ))
          (bandRadialCoefficient h.1 (U : ℝ) (m : ℤ) (by have := h.2.1; omega)))
    else
      Inner.inner ℂ (Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) h.1
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (-(j : ℤ))
            (by have := h.2.2; omega)))
        (complexContinuousCalculus (bandLaplacian (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (bandLaplacian_isSelfAdjoint (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (F (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ))
          (bandRadialCoefficient (Nat.mul_pos h.1 Nat.one_pos) (U : ℝ) (m : ℤ)
            (by have := h.2.1; omega)))
  else 0

open Classical in

noncomputable def extF (F : MultFamily) {R : ℕ} (hR : 0 < R) (U : ℕ) (r : ℝ) : ℂ :=
  if hr : r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) then F hR (U : ℝ) ⟨r, hr⟩ else 0

noncomputable def oppFamily {Y : ℝ} (g : LogTest Y) : MultFamily :=
  fun hN U => Erdos287.SpectralProbe.oppositeRegularProfile hN U g

lemma maassTerm_opp (R m : ℕ) (Y : ℝ) (g : LogTest Y) (U j : ℕ) :
    maassTerm R m (-1) Y g U j = -oppTermF (oppFamily g) R m U j := by
  unfold maassTerm oppTermF
  by_cases h : 0 < R ∧ 0 < m ∧ 0 < j
  · simp only [dif_pos h, if_neg (show ¬((-1 : ℤ) = 1) by decide)]
    rfl
  · simp only [dif_neg h, neg_zero]

lemma specMult_opp {R : ℕ} (hR : 0 < R) (Y : ℝ) (g : LogTest Y) (U : ℕ) :
    specMult R (-1) Y g U = extF (oppFamily g) hR U := by
  funext r
  unfold specMult extF
  rw [dif_pos hR]
  split_ifs <;> first | rfl | (exfalso; omega)

namespace CauchyOppAux

open Set Filter Topology
open Erdos287.SpectralResolution (scalarMeasure complexContinuousCalculus_weighted_cauchy)
open Erdos287.MaassPoincare (quotientArea surfaceSpectralMeasure surfaceSpectralProjection)
open Erdos287.SpectralProbe (bandCoefficientVector bandCoefficientVector_projection)

theorem cauchy_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : H →L[ℂ] H) (hL : IsSelfAdjoint L) (f : C(spectrum ℝ L, ℂ)) (ρ : ℝ → ℝ)
    (hρc : Continuous ρ) (hρ : ∀ r, 0 < ρ r) (u v : H) :
    ‖Inner.inner ℂ u (complexContinuousCalculus L hL f v)‖ ≤
      Real.sqrt (∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v) *
        Real.sqrt (∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) := by
  have hρs : Continuous (fun r : spectrum ℝ L => ρ (r : ℝ)) := hρc.comp continuous_subtype_val
  have hint : ∀ (w : H) (G : spectrum ℝ L → ℝ), Continuous G → Integrable G (scalarMeasure L hL w) :=
    fun w G hG => hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc : Continuous (fun r : spectrum ℝ L => ‖f r‖) := f.continuous.norm
  have hA0 : 0 ≤ ∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u :=
    integral_nonneg fun r => div_nonneg (norm_nonneg _) (hρ _).le
  have hB0 : 0 ≤ ∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v :=
    integral_nonneg fun r => mul_nonneg (norm_nonneg _) (hρ _).le
  have key : ∀ η : ℝ, 0 < η → ‖Inner.inner ℂ u (complexContinuousCalculus L hL f v)‖ ^ 2 ≤
      ((∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) + η * ∫ r, 1 / ρ r ∂scalarMeasure L hL u) *
        ((∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v) + η * ∫ r, ρ r ∂scalarMeasure L hL v) := by
    intro η hη
    have hpos : ∀ r : spectrum ℝ L, 0 < ‖f r‖ + η := fun r => by positivity
    let s : C(spectrum ℝ L, ℝ) := ⟨fun r => Real.sqrt ((‖f r‖ + η) / ρ r),
      Real.continuous_sqrt.comp ((hfc.add continuous_const).div hρs fun r => (hρ _).ne')⟩
    let t : C(spectrum ℝ L, ℝ) := ⟨fun r => Real.sqrt ((‖f r‖ + η) * ρ r),
      Real.continuous_sqrt.comp ((hfc.add continuous_const).mul hρs)⟩
    have hs : ∀ r, 0 < s r := fun r => Real.sqrt_pos.mpr (div_pos (hpos r) (hρ _))
    have hs2 : ∀ r, s r ^ 2 = ‖f r‖ / ρ r + η * (1 / ρ r) := by
      intro r
      show Real.sqrt ((‖f r‖ + η) / ρ r) ^ 2 = _
      rw [Real.sq_sqrt (div_pos (hpos r) (hρ _)).le]
      ring
    have ht2 : ∀ r, t r ^ 2 = ‖f r‖ * ρ r + η * ρ r := by
      intro r
      show Real.sqrt ((‖f r‖ + η) * ρ r) ^ 2 = _
      rw [Real.sq_sqrt (mul_pos (hpos r) (hρ _)).le]
      ring
    have hpoint : ∀ᵐ r ∂scalarMeasure L hL v, ‖f r‖ ≤ 1 * s r * t r := by
      refine Eventually.of_forall fun r => ?_
      show ‖f r‖ ≤ 1 * Real.sqrt ((‖f r‖ + η) / ρ r) * Real.sqrt ((‖f r‖ + η) * ρ r)
      have hρr := (hρ r).ne'
      rw [one_mul, ← Real.sqrt_mul (div_pos (hpos r) (hρ r)).le,
        show (‖f r‖ + η) / ρ r * ((‖f r‖ + η) * ρ r) = (‖f r‖ + η) ^ 2 by field_simp,
        Real.sqrt_sq (hpos r).le]
      linarith
    have h := complexContinuousCalculus_weighted_cauchy L hL f s t hs u v hpoint
    have hsu : ∫ r, s r ^ 2 ∂scalarMeasure L hL u =
        (∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) + η * ∫ r, 1 / ρ r ∂scalarMeasure L hL u := by
      simp only [hs2]
      have i1 : Integrable (fun r : spectrum ℝ L => ‖f r‖ / ρ r) (scalarMeasure L hL u) :=
        hint u _ (hfc.div hρs fun r => (hρ _).ne')
      have i2 : Integrable (fun r : spectrum ℝ L => 1 / ρ r) (scalarMeasure L hL u) :=
        hint u _ (continuous_const.div hρs fun r => (hρ _).ne')
      rw [integral_add i1 (i2.const_mul η), integral_const_mul]
    have htv : ∫ r, t r ^ 2 ∂scalarMeasure L hL v =
        (∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v) + η * ∫ r, ρ r ∂scalarMeasure L hL v := by
      simp only [ht2]
      have i1 : Integrable (fun r : spectrum ℝ L => ‖f r‖ * ρ r) (scalarMeasure L hL v) :=
        hint v _ (hfc.mul hρs)
      have i2 : Integrable (fun r : spectrum ℝ L => ρ r) (scalarMeasure L hL v) := hint v _ hρs
      rw [integral_add i1 (i2.const_mul η), integral_const_mul]
    rw [hsu, htv, one_pow, one_mul] at h
    exact h
  have hlim : Tendsto (fun η : ℝ =>
      ((∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) + η * ∫ r, 1 / ρ r ∂scalarMeasure L hL u) *
        ((∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v) + η * ∫ r, ρ r ∂scalarMeasure L hL v))
      (𝓝[>] 0) (𝓝 ((∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) *
        ∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v)) := by
    have hcont : Continuous (fun η : ℝ =>
        ((∫ r, ‖f r‖ / ρ r ∂scalarMeasure L hL u) + η * ∫ r, 1 / ρ r ∂scalarMeasure L hL u) *
          ((∫ r, ‖f r‖ * ρ r ∂scalarMeasure L hL v) + η * ∫ r, ρ r ∂scalarMeasure L hL v)) := by
      fun_prop
    have h0 := hcont.tendsto 0
    simp only [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hX2 := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη => key η hη)
  rw [← Real.sqrt_mul hB0, mul_comm]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hX2)

lemma integral_band_eq {N : ℕ} (hN : 0 < N) (T : ℝ) (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) (G : ℝ → ℝ) :
    ∫ r, G (r : ℝ) ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) u =
      ∫ x, G x ∂surfaceSpectralMeasure hN u := by
  rw [← Erdos287.SpectralProbe.surface_band_realScalarMeasure hN T u hu
    (bandLaplacian_isSelfAdjoint hN T)]
  exact ((MeasurableEmbedding.subtype_coe
    (spectrum.isCompact (bandLaplacian hN T)).isClosed.measurableSet).integral_map G).symm

lemma bcv_eq_sum' {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN T I a hn0 =
      ∑ n ∈ I, if h : n ≠ 0 then a n • bandRadialCoefficient hN T n h else 0 := by
  unfold bandCoefficientVector
  rw [← Finset.sum_coe_sort I]
  apply Finset.sum_congr rfl
  intro n _
  rw [dif_pos (hn0 n n.property)]

lemma brc_congr {N : ℕ} (hN : 0 < N) (T : ℝ) {n n' : ℤ} (e : n = n') (hn : n ≠ 0) (hn' : n' ≠ 0) :
    bandRadialCoefficient hN T n hn = bandRadialCoefficient hN T n' hn' := by
  subst e
  rfl

noncomputable def bneg {N : ℕ} (hN : 0 < N) (T : ℝ) (j : ℕ) : Lp ℂ 2 (quotientArea N) :=
  if hj : 0 < j then bandRadialCoefficient hN T (-(j : ℤ)) (by omega) else 0

lemma bcv_jIdx_neg {N : ℕ} (hN : 0 < N) (T : ℝ) (J : ℝ) (β : ℕ → ℂ) :
    bandCoefficientVector hN T (jIdx (-1) J) (fun n => starRingEnd ℂ (jCoef β n))
        (jIdx_ne_zero (Or.inr rfl) J) =
      ∑ j ∈ Jd J, starRingEnd ℂ (β j) • bneg hN T j := by
  rw [bcv_eq_sum']
  unfold jIdx
  rw [Finset.sum_image (fun x _ y _ h => by
    have h' : (-1 : ℤ) * (x : ℤ) = -1 * (y : ℤ) := h
    omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : 0 < j := by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have hne : (-1 : ℤ) * (j : ℤ) ≠ 0 := by omega
  have hab : ((-1 : ℤ) * (j : ℤ)).natAbs = j := by omega
  rw [dif_pos hne, bneg, dif_pos hj0]
  simp only [jCoef, hab]
  rw [brc_congr hN T (show (-1 : ℤ) * (j : ℤ) = -(j : ℤ) by ring) hne (by omega)]

lemma specMu_eq_level {N R : ℕ} (e : N = R) (hN : 0 < N) (m : ℕ) (hm : ((m : ℕ) : ℤ) ≠ 0)
    (U : ℕ) : specMu R m U = surfaceSpectralMeasure hN (bandRadialCoefficient hN (U : ℝ) m hm) := by
  subst e
  have h1 : ∀ n ∈ ({(m : ℤ)} : Finset ℤ), n ≠ 0 := by
    intro n hn
    rw [Finset.mem_singleton.mp hn]
    exact hm
  unfold specMu FI.repoMu
  rw [dif_pos ⟨hN, h1⟩, bcv_eq_sum', Finset.sum_singleton, dif_pos hm]
  simp [FI.one]

lemma specNu_eq_level {N R : ℕ} (e : N = R) (hN : 0 < N) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) :
    specNu R (-1) J β U = surfaceSpectralMeasure hN
      (bandCoefficientVector hN (U : ℝ) (jIdx (-1) J) (fun n => starRingEnd ℂ (jCoef β n))
        (jIdx_ne_zero (Or.inr rfl) J)) := by
  subst e
  unfold specNu FI.repoMu
  rw [dif_pos ⟨hN, jIdx_ne_zero (Or.inr rfl) J⟩]

lemma sum_eq_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (J : ℝ) (β : ℕ → ℂ)
    (Φ : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] Lp ℂ 2 (quotientArea N)) (y : Lp ℂ 2 (quotientArea N)) :
    ∑ j ∈ Jd J, β j * Inner.inner ℂ (Φ (bneg hN T j)) y =
      Inner.inner ℂ (Φ (bandCoefficientVector hN T (jIdx (-1) J)
        (fun n => starRingEnd ℂ (jCoef β n)) (jIdx_ne_zero (Or.inr rfl) J))) y := by
  rw [bcv_jIdx_neg, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, Complex.conj_conj]

lemma extF_coe {N : ℕ} (hN : 0 < N) (F : MultFamily) (U : ℕ)
    (r : spectrum ℝ (bandLaplacian hN (U : ℝ))) : F hN (U : ℝ) r = extF F hN U (r : ℝ) := by
  unfold extF
  rw [dif_pos r.2]

set_option maxHeartbeats 800000 in
lemma mu_integral {N R : ℕ} (e : N = R) (hN : 0 < N) (hR : 0 < R) (F : MultFamily) (m : ℕ)
    (hm : ((m : ℕ) : ℤ) ≠ 0) (U : ℕ) (ρ : ℝ → ℝ) :
    ∫ r, ‖F hN (U : ℝ) r‖ * ρ r ∂scalarMeasure (bandLaplacian hN (U : ℝ))
        (bandLaplacian_isSelfAdjoint hN (U : ℝ)) (bandRadialCoefficient hN (U : ℝ) m hm) =
      ∫ r, ‖extF F hR U r‖ * ρ r ∂specMu R m U := by
  subst e
  have h := integral_band_eq hN (U : ℝ) _
    (Erdos287.KuznetsovRadial.bandRadialCoefficient_projection hN (U : ℝ) _ hm)
    (fun x => ‖extF F hN U x‖ * ρ x)
  rw [specMu_eq_level rfl hN m hm U]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun r => ?_)) h
  show ‖F hN (U : ℝ) r‖ * ρ r = ‖extF F hN U r‖ * ρ r
  rw [extF_coe hN F U r]

set_option maxHeartbeats 800000 in
lemma nu_integral {N R : ℕ} (e : N = R) (hN : 0 < N) (hR : 0 < R) (F : MultFamily) (J : ℝ)
    (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ) :
    ∫ r, ‖F hN (U : ℝ) r‖ / ρ r ∂scalarMeasure (bandLaplacian hN (U : ℝ))
        (bandLaplacian_isSelfAdjoint hN (U : ℝ)) (bandCoefficientVector hN (U : ℝ) (jIdx (-1) J)
          (fun n => starRingEnd ℂ (jCoef β n)) (jIdx_ne_zero (Or.inr rfl) J)) =
      ∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R (-1) J β U := by
  subst e
  have h := integral_band_eq hN (U : ℝ) _
    (bandCoefficientVector_projection hN (U : ℝ) (jIdx (-1) J) (fun n => starRingEnd ℂ (jCoef β n))
      (jIdx_ne_zero (Or.inr rfl) J))
    (fun x => ‖extF F hN U x‖ / ρ x)
  rw [specNu_eq_level rfl hN J β U]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun r => ?_)) h
  show ‖F hN (U : ℝ) r‖ / ρ r = ‖extF F hN U r‖ / ρ r
  rw [extF_coe hN F U r]

set_option maxHeartbeats 800000 in

theorem cauchy_level {N R : ℕ} (e : N = R) (hN : 0 < N) (hR : 0 < R) (F : MultFamily) (m : ℕ)
    (hm : ((m : ℕ) : ℤ) ≠ 0) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ) (hρc : Continuous ρ)
    (hρ : ∀ r, 0 < ρ r)
    (Φ : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] Lp ℂ 2 (quotientArea N))
    (hΦ : ∀ x, surfaceSpectralProjection hN (Icc 0 (U : ℝ)) measurableSet_Icc x = x →
      scalarMeasure (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) (Φ x) =
        scalarMeasure (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) x) :
    ‖∑ j ∈ Jd J, β j * Inner.inner ℂ (Φ (bneg hN (U : ℝ) j))
        (complexContinuousCalculus (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ))
          (F hN (U : ℝ)) (bandRadialCoefficient hN (U : ℝ) m hm))‖ ≤
      Real.sqrt (∫ r, ‖extF F hR U r‖ * ρ r ∂specMu R m U) *
        Real.sqrt (∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R (-1) J β U) := by
  rw [sum_eq_inner, ← mu_integral e hN hR F m hm U ρ, ← nu_integral e hN hR F J β U ρ,
    ← hΦ _ (bandCoefficientVector_projection hN (U : ℝ) _ _ _)]
  exact cauchy_core _ _ (F hN (U : ℝ)) ρ hρc hρ _ _

lemma surface_ae_spectrum {N : ℕ} (hN : 0 < N) (T : ℝ) (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) :
    ∀ᵐ r ∂surfaceSpectralMeasure hN u, r ∈ spectrum ℝ (bandLaplacian hN T) := by
  rw [← Erdos287.SpectralProbe.surface_band_realScalarMeasure hN T u hu
    (bandLaplacian_isSelfAdjoint hN T)]
  have hS : MeasurableSet (spectrum ℝ (bandLaplacian hN T)) :=
    (spectrum.isCompact (bandLaplacian hN T)).isClosed.measurableSet
  exact (ae_map_iff measurable_subtype_coe.aemeasurable hS).mpr (Eventually.of_forall fun r => r.2)

end CauchyOppAux

theorem specMu_ae_spectrum {R : ℕ} (hR : 0 < R) (n : ℤ) (hn : n ≠ 0) (U : ℕ) :
    ∀ᵐ r ∂specMu R n U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) := by
  have h1 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact hn
  unfold specMu FI.repoMu
  rw [dif_pos ⟨hR, h1⟩]
  exact CauchyOppAux.surface_ae_spectrum hR _ _
    (Erdos287.SpectralProbe.bandCoefficientVector_projection hR _ _ _ _)

theorem specNu_ae_spectrum {R : ℕ} (hR : 0 < R) {s : ℤ} (hs : s = 1 ∨ s = -1) (J : ℝ) (β : ℕ → ℂ)
    (U : ℕ) : ∀ᵐ r ∂specNu R s J β U, r ∈ spectrum ℝ (bandLaplacian hR (U : ℝ)) := by
  unfold specNu FI.repoMu
  rw [dif_pos ⟨hR, jIdx_ne_zero hs J⟩]
  exact CauchyOppAux.surface_ae_spectrum hR _ _
    (Erdos287.SpectralProbe.bandCoefficientVector_projection hR _ _ _ _)

set_option maxHeartbeats 800000 in

theorem cauchy_opp_gen (F : MultFamily) (R m : ℕ) (J : ℝ) (β : ℕ → ℂ) (U : ℕ) (ρ : ℝ → ℝ)
    (hR : 0 < R) (hm : 0 < m) (hJ : 1/2 ≤ J) (hρc : Continuous ρ) (hρ : ∀ r, 0 < ρ r) :
    ‖∑ j ∈ Jd J, β j * oppTermF F R m U j‖ ≤
      Real.sqrt (∫ r, ‖extF F hR U r‖ * ρ r ∂specMu R m U) *
        Real.sqrt (∫ r, ‖extF F hR U r‖ / ρ r ∂specNu R (-1) J β U) := by
  rcases Nat.lt_or_ge R 2 with h | h
  · obtain rfl : R = 1 := by omega
    have hsum : ∑ j ∈ Jd J, β j * oppTermF F 1 m U j =
        ∑ j ∈ Jd J, β j * Inner.inner ℂ
          ((LinearMap.id : Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea 1) →ₗ[ℂ]
            Lp ℂ 2 (Erdos287.MaassPoincare.quotientArea 1)) (CauchyOppAux.bneg hR (U : ℝ) j))
          (complexContinuousCalculus (bandLaplacian hR (U : ℝ)) (bandLaplacian_isSelfAdjoint hR (U : ℝ))
            (F hR (U : ℝ)) (bandRadialCoefficient hR (U : ℝ) (m : ℤ) (by omega))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold oppTermF CauchyOppAux.bneg
      by_cases hj0 : 0 < j
      · rw [dif_pos ⟨hR, hm, hj0⟩, if_pos rfl, dif_pos hj0]
        rfl
      · rw [dif_neg (fun h => hj0 h.2.2), dif_neg hj0, LinearMap.id_apply, inner_zero_left]
    rw [hsum]
    exact CauchyOppAux.cauchy_level rfl hR hR F m (by omega) J β U ρ hρc hρ LinearMap.id
      (fun x _ => rfl)
  · have hN : 0 < R * 1 := Nat.mul_pos hR Nat.one_pos
    have hR1 : R ≠ 1 := by omega
    have hsum : ∑ j ∈ Jd J, β j * oppTermF F R m U j =
        ∑ j ∈ Jd J, β j * Inner.inner ℂ
          ((Erdos287.MaassPoincare.CuspTransport.unitary (frickeData R) hR).toLinearEquiv.toLinearMap
            (CauchyOppAux.bneg hN (U : ℝ) j))
          (complexContinuousCalculus (bandLaplacian hN (U : ℝ)) (bandLaplacian_isSelfAdjoint hN (U : ℝ))
            (F hN (U : ℝ)) (bandRadialCoefficient hN (U : ℝ) (m : ℤ) (by omega))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      unfold oppTermF CauchyOppAux.bneg
      by_cases hj0 : 0 < j
      · rw [dif_pos ⟨hR, hm, hj0⟩, if_neg hR1, dif_pos hj0]
        rfl
      · rw [dif_neg (fun h => hj0 h.2.2), dif_neg hj0, map_zero, inner_zero_left]
    rw [hsum]
    exact CauchyOppAux.cauchy_level (Nat.mul_one R) hN hR F m (by omega) J β U ρ hρc hρ _
      (fun x hx => Erdos287.SpectralProbe.band_scalarMeasure_unitary (frickeData R) hR Nat.one_pos
        (U : ℝ) (bandLaplacian_isSelfAdjoint hN (U : ℝ)) x hx)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/JSide.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set
open scoped ComplexConjugate
open Erdos287.BesselTransform (LogTest)
open Erdos287.MaassPoincare (surfaceSpectralMeasure)
open Erdos287.SpectralProbe (bandCoefficientVector)

lemma jside_band_restrict {N : ℕ} (hN : 0 < N) (T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0)).restrict (Icc 0 T) =
      surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0) := by
  conv_rhs => rw [← Erdos287.SpectralProbe.bandCoefficientVector_projection hN T I a hn0]
  rw [Erdos287.SpectralProbe.surfaceSpectralMeasure_projection]

lemma jside_exc {N : ℕ} (hN : 0 < N) (U : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in excBand, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (U : ℝ) I (fun n => conj (a n)) hn0)) ≤
        100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos U with hU | hU
  · subst hU
    rw [← jside_band_restrict hN ((0 : ℕ) : ℝ),
      Measure.restrict_restrict (show MeasurableSet excBand from measurableSet_Icc)]
    have hempty : excBand ∩ Icc (0 : ℝ) ((0 : ℕ) : ℝ) = ∅ := by
      ext r
      simp only [excBand, mem_inter_iff, mem_Icc, Nat.cast_zero, mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.1, h.2.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    positivity
  · have hU' : (1 / 4 : ℝ) ≤ (U : ℝ) := by
      have : (1 : ℝ) ≤ U := by exact_mod_cast hU
      linarith
    have hsub : excBand ⊆ Icc 0 (1 / 4 : ℝ) := by
      intro r hr
      exact ⟨by linarith [hr.1], hr.2⟩
    rw [← Erdos287.SpectralProbe.bandCoefficientVector_surfaceMeasure_restrict hN hU' I
      (fun n => conj (a n)) hn0 excBand measurableSet_Icc hsub]
    exact Erdos287.ClassicalDI.Selberg.fixed_exceptional_surface_large_sieve hN I a hP hn0 hnP

lemma jside_reg {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in regBand, regW 1 r
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hw : (fun r => regW 1 r) = Erdos287.SpectralProbe.decayingRegularSurfaceWeight := by
    funext r
    simp only [regW, div_one, Erdos287.SpectralProbe.decayingRegularSurfaceWeight,
      Erdos287.SpectralProbe.regularSurfaceWeight]
  rw [hw, ← jside_band_restrict hN U,
    Measure.restrict_restrict (show MeasurableSet regBand from measurableSet_Ici)]
  have hset : regBand ∩ Icc 0 U = Icc (1 / 4) U := by
    ext r
    simp only [regBand, mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith, h2⟩
  rw [hset]
  exact Erdos287.SpectralProbe.fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP

theorem b_jSide : JSide repoSpecData := by
  refine ⟨100000000 + Real.exp 301000, by positivity, ?_⟩
  intro R s J β U hR hJ hs
  have hn0 := jIdx_ne_zero hs J
  have hJ0 : 0 < J := by linarith
  have hs1 : s.natAbs = 1 := by rcases hs with rfl | rfl <;> rfl
  have hnP : ∀ n ∈ jIdx s J, (n.natAbs : ℝ) ≤ 2 * J := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj2 : j ≤ ⌊2 * J⌋₊ := (Finset.mem_Ioc.mp hj).2
    rw [Int.natAbs_mul, hs1, one_mul, Int.natAbs_natCast]
    exact (Nat.cast_le.mpr hj2).trans (Nat.floor_le (by linarith))
  have hsum : ∑ n ∈ jIdx s J, ‖jCoef β n‖ ^ 2 = Anorm J β ^ 2 := by
    unfold jIdx Anorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖β j‖)]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j _
      simp only [jCoef, Int.natAbs_mul, hs1, one_mul, Int.natAbs_natCast]
    · intro x _ y _ hxy
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> decide
      exact_mod_cast mul_left_cancel₀ hs0 hxy
  have hν : repoSpecData.ν R s J β U = surfaceSpectralMeasure hR
      (bandCoefficientVector hR (U : ℝ) (jIdx s J) (fun n => conj (jCoef β n)) hn0) := by
    show FI.repoMu R (jIdx s J) (fun n => conj (jCoef β n)) (U : ℝ) = _
    unfold FI.repoMu
    rw [dite_eq_left_of_eq_true (eq_true ⟨hR, hn0⟩)]
  rw [hν]
  have h1 := jside_exc hR U (jIdx s J) (jCoef β) hJ0 hn0 hnP
  have h2 := jside_reg hR (U : ℝ) (jIdx s J) (jCoef β) hJ0 hn0 hnP
  rw [hsum] at h1 h2
  have he : (fun r => excW (XJ R J) r) =
      fun r => (max (1 : ℝ) ((R : ℝ) / J)) ^ (2 * Real.sqrt (1 / 4 - r)) := rfl
  rw [he]
  calc _ ≤ 100000000 * (1 + J / R) * Anorm J β ^ 2 + Real.exp 301000 * (1 + J / R) * Anorm J β ^ 2 := by
        exact add_le_add h1 h2
    _ = _ := by ring

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/RegWindowsAux.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set
open scoped ComplexConjugate

lemma geoProfile_eq_repo (g h : ℝ → ℂ) (α β x : ℝ) :
    geoProfile g h α β x = Erdos287.KuznetsovRadial.geometricProfile g h α β x := rfl

lemma logMass_eq_repo (g : ℝ → ℂ) : logMass g = Erdos287.PoincareBound.logMass g := rfl

lemma S_eq_repo (q : ℕ) [NeZero q] (a b : ZMod q) : S q a b = Erdos287.Kloosterman.sum q a b := rfl

lemma geometricProfile_neg_neg (g h : ℝ → ℂ) (x : ℝ) :
    Erdos287.KuznetsovRadial.geometricProfile g h (-1) (-1) x =
      Erdos287.KuznetsovRadial.geometricProfile g h 1 1 x := by
  unfold Erdos287.KuznetsovRadial.geometricProfile
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [← integral_neg_eq_self (fun s => Erdos287.KuznetsovRadial.geometricProfileKernel g h 1 1 x r s)]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [Erdos287.KuznetsovRadial.geometricProfileKernel, neg_sq]
  rw [show (s * (-1 * r + -1 * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) =
      -s * (1 * r + 1 * (x ^ 2 / (r * (1 + s ^ 2)))) by ring]

lemma kloosterman_neg_neg (q : ℕ) [NeZero q] (a : ZMod q) :
    Erdos287.Kloosterman.sum q (-a) (-a) = Erdos287.Kloosterman.sum q a a := by
  have h := Erdos287.Kloosterman.sum_mul_unit q a (-a) (-1)
  simp only [Units.val_neg, Units.val_one, mul_neg, mul_one, neg_neg] at h
  exact h

noncomputable def gramTerm (q : ℕ) [NeZero q] (m : ℕ) (ψ : ℝ → ℂ) : ℂ :=
  (starRingEnd ℂ) (S q (m : ZMod q) (m : ZMod q)) * (((1 : ℝ) / (q : ℝ) : ℝ) : ℂ) *
    geoProfile ψ ψ 1 1 ((m : ℝ) / (q : ℝ))

lemma gramTerm_congr {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') (m : ℕ) (ψ : ℝ → ℂ) :
    gramTerm q m ψ = gramTerm q' m ψ := by
  subst h; rfl

lemma gramM_eq_sum (R m : ℕ) (u : ℝ) (ψ : ℝ → ℂ) :
    GramM R m u ψ = (logMass ψ : ℂ) + ∑ i ∈ Finset.range ⌊(m : ℝ) / u⌋₊,
      if R ∣ i + 1 then gramTerm (i + 1) m ψ else 0 := rfl

lemma active_iff_le_floor {u a : ℝ} (hu : 0 < u) (ha : 0 < a) (q : ℕ) :
    u / a * (u / a) * (q : ℝ) ^ 2 ≤ 1 ↔ q ≤ ⌊a / u⌋₊ := by
  rw [Nat.le_floor_iff (div_nonneg ha.le hu.le), le_div_iff₀ hu]
  have hx : u / a * (u / a) * (q : ℝ) ^ 2 = (u * q / a) ^ 2 := by
    field_simp
  rw [hx]
  have h0 : 0 ≤ u * q / a := by positivity
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 : 1 < u * q / a := by
      rw [lt_div_iff₀ ha]
      linarith
    nlinarith
  · intro h
    have h1 : u * q / a ≤ 1 := by
      rw [div_le_one ha]
      linarith
    nlinarith

lemma repo_term_eq_gramTerm (n : ℤ) (hn : n ≠ 0) (ψ : ℝ → ℂ) (q : ℕ) [NeZero q] :
    (starRingEnd ℂ) (Erdos287.Kloosterman.sum q (n : ZMod q) (n : ZMod q)) *
      Erdos287.MaassPoincare.modulusGram n n
        (Erdos287.PoincareBound.sqrtProfile ψ (n.natAbs : ℝ))
        (Erdos287.PoincareBound.sqrtProfile ψ (n.natAbs : ℝ)) q =
      gramTerm q n.natAbs ψ := by
  have ha : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Erdos287.KuznetsovRadial.modulusGram_sqrtProfile_eq_geometricProfile n n ψ ψ ha ha q hq,
    Real.sqrt_mul_self ha.le, Erdos287.KuznetsovRadial.signedFrequencyRatio]
  unfold gramTerm
  rw [geoProfile_eq_repo, S_eq_repo, Complex.real_smul]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hs : n.sign = -1 := Int.sign_eq_neg_one_of_neg hneg
    have hz : (n : ZMod q) = -((n.natAbs : ℕ) : ZMod q) := by
      have hh : n = -((n.natAbs : ℕ) : ℤ) := by omega
      conv_lhs => rw [hh]
      simp only [Int.cast_neg, Int.cast_natCast]
    rw [hs, hz, kloosterman_neg_neg]
    push_cast
    rw [geometricProfile_neg_neg]
    ring
  · have hs : n.sign = 1 := Int.sign_eq_one_of_pos hpos
    have hz : (n : ZMod q) = ((n.natAbs : ℕ) : ZMod q) := by
      have hh : n = ((n.natAbs : ℕ) : ℤ) := by omega
      conv_lhs => rw [hh]
      simp only [Int.cast_natCast]
    rw [hs, hz]
    push_cast
    ring

theorem scaledSingle_norm_sq_eq_gramM {R : ℕ} (hR : 0 < R) (n : ℤ) (hn : n ≠ 0) {u P : ℝ}
    (hu : 0 < u) (hP : 0 < P) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hcut : ∀ s, ψ s ≠ 0 → u ≤ s ∧ s ≤ 2 * u) (hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0)
    (hnP : ∀ m ∈ ({n} : Finset ℤ), (m.natAbs : ℝ) ≤ 2 * P) :
    ((‖Erdos287.PoincareBound.scaledCombinationL2 hR {n} (fun _ => 1) ψ hψ hu hP hcut hn0 hnP‖ ^ 2 : ℝ) : ℂ) =
      GramM R n.natAbs u ψ := by
  classical
  have ha : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hb : 0 < u / (n.natAbs : ℝ) := div_pos hu ha
  have hφ : Continuous (Erdos287.PoincareBound.sqrtProfile ψ (n.natAbs : ℝ)) :=
    Erdos287.PoincareBound.sqrtProfile_continuous hψ _
  have hcut' : ∀ y, Erdos287.PoincareBound.sqrtProfile ψ (n.natAbs : ℝ) y ≠ 0 →
      u / (n.natAbs : ℝ) ≤ y ∧ y ≤ 2 * u / (n.natAbs : ℝ) := by
    intro y hy
    have hy' : ψ ((n.natAbs : ℝ) * y) ≠ 0 := by
      intro h0
      apply hy
      simp only [Erdos287.PoincareBound.sqrtProfile, h0, mul_zero]
    obtain ⟨h1, h2⟩ := hcut _ hy'
    constructor
    · rw [div_le_iff₀ ha]; linarith
    · rw [le_div_iff₀ ha]; linarith
  have hvec : Erdos287.PoincareBound.scaledCombinationL2 hR {n} (fun _ => 1) ψ hψ hu hP hcut hn0 hnP =
      Erdos287.MaassPoincare.poincareL2 hR n hφ hb hcut' := by
    have heq := Erdos287.SpectralProbe.combinationL2_eq_sum hR {n} (fun _ => 1)
      (Erdos287.PoincareBound.scaledProfile ψ)
      (fun _ _ => Erdos287.PoincareBound.sqrtProfile_continuous hψ _)
      (div_pos hu (mul_pos (by norm_num : (0 : ℝ) < 2) hP))
      (Erdos287.PoincareBound.scaledProfile_heightSupport {n} hu hP hcut hn0 hnP)
    change Erdos287.PoincareBound.scaledCombinationL2 hR {n} (fun _ => 1) ψ hψ hu hP hcut hn0 hnP = _
      at heq
    rw [heq]
    let i : ({n} : Finset ℤ) := ⟨n, Finset.mem_singleton_self n⟩
    have hi (j : ({n} : Finset ℤ)) : j = i := Subtype.ext (Finset.mem_singleton.mp j.property)
    rw [Fintype.sum_eq_single i (fun j hj => False.elim (hj (hi j)))]
    simp only [one_smul]
    rfl
  have hnorm : ((‖Erdos287.MaassPoincare.poincareL2 hR n hφ hb hcut'‖ ^ 2 : ℝ) : ℂ) =
      Inner.inner ℂ (Erdos287.MaassPoincare.poincareL2 hR n hφ hb hcut')
        (Erdos287.MaassPoincare.poincareL2 hR n hφ hb hcut') := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hvec, hnorm, Erdos287.MaassPoincare.poincareL2_inner_geometric_kloosterman hR n n hφ hφ hb hb
    hcut' hcut', if_pos rfl, Erdos287.KuznetsovRadial.diagonalGram_sqrtProfile ψ ψ ha, gramM_eq_sum]
  congr 1
  · rw [logMass_eq_repo]
    unfold Erdos287.PoincareBound.logMass
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp only [Complex.real_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  · rw [← Finset.sum_filter]
    simp_rw [repo_term_eq_gramTerm n hn ψ]
    apply Finset.sum_bij (fun (q : Erdos287.MaassPoincare.Modulus R) _ => q.val - 1)
    · intro q hq
      have hq' : u / (n.natAbs : ℝ) * (u / (n.natAbs : ℝ)) * ((q.val : ℕ) : ℝ) ^ 2 ≤ 1 := by
        simpa only [Erdos287.MaassPoincare.activeModuliFinset, Set.Finite.mem_toFinset,
          Erdos287.MaassPoincare.activeModuli, Set.mem_setOf_eq] using hq
      have hle := (active_iff_le_floor hu ha q.val).mp hq'
      have h1 := q.property.1
      rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel h1]
      exact ⟨by omega, q.property.2⟩
    · intro q1 _ q2 _ h
      have h1 := q1.property.1
      have h2 := q2.property.1
      exact Subtype.ext (by omega)
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨⟨i + 1, Nat.succ_pos i, hi.2⟩, (Set.Finite.mem_toFinset _).mpr ?_, by simp⟩
      exact (active_iff_le_floor hu ha (i + 1)).mpr (by omega)
    · intro q _
      exact gramTerm_congr (Nat.sub_add_cancel q.property.1).symm _ _

theorem scaledSingle_norm_sq_eq_norm_gramM {R : ℕ} (hR : 0 < R) (n : ℤ) (hn : n ≠ 0) {u P : ℝ}
    (hu : 0 < u) (hP : 0 < P) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (hcut : ∀ s, ψ s ≠ 0 → u ≤ s ∧ s ≤ 2 * u) (hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0)
    (hnP : ∀ m ∈ ({n} : Finset ℤ), (m.natAbs : ℝ) ≤ 2 * P) :
    ‖Erdos287.PoincareBound.scaledCombinationL2 hR {n} (fun _ => 1) ψ hψ hu hP hcut hn0 hnP‖ ^ 2 =
      ‖GramM R n.natAbs u ψ‖ := by
  rw [← scaledSingle_norm_sq_eq_gramM hR n hn hu hP ψ hψ hcut hn0 hnP, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

lemma logMass_ofReal_mul (c : ℝ) (ψ : ℝ → ℂ) :
    logMass (fun s => (c : ℂ) * ψ s) = c ^ 2 * logMass ψ := by
  unfold logMass
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma geoProfile_ofReal_mul (c : ℝ) (ψ : ℝ → ℂ) (α β x : ℝ) :
    geoProfile (fun s => (c : ℂ) * ψ s) (fun s => (c : ℂ) * ψ s) α β x =
      ((c ^ 2 : ℝ) : ℂ) * geoProfile ψ ψ α β x := by
  unfold geoProfile
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [geoKernel, map_mul, Complex.conj_ofReal, Complex.real_smul]
  push_cast
  ring

lemma gramM_ofReal_mul (R m : ℕ) (u c : ℝ) (ψ : ℝ → ℂ) :
    GramM R m u (fun s => (c : ℂ) * ψ s) = ((c ^ 2 : ℝ) : ℂ) * GramM R m u ψ := by
  unfold GramM
  rw [logMass_ofReal_mul]
  simp_rw [geoProfile_ofReal_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl ?_
    intro i _
    split_ifs <;> ring

lemma norm_probe_le (s : ℝ) : ‖Erdos287.SpectralProbe.probe s‖ ≤ 5 / 3 := by
  unfold Erdos287.SpectralProbe.probe
  rw [Complex.norm_real, Real.norm_of_nonneg (Erdos287.SpectralProbe.probeR_nonneg s)]
  unfold Erdos287.SpectralProbe.probeR
  have hm := Erdos287.SpectralProbe.mass_lower
  have hr := (Erdos287.SpectralProbe.raw_bounds s).2
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma norm_scaledProbe_le (u s : ℝ) : ‖Erdos287.SpectralProbe.scaledProbe u s‖ ≤ 5 / 3 :=
  norm_probe_le _

lemma isProbe_three_fifths {u : ℝ} {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    (hcut : ∀ s, ψ s ≠ 0 → u ≤ s ∧ s ≤ 2 * u) (hnorm : ∀ s, ‖ψ s‖ ≤ 5 / 3) :
    IsProbe u (fun s => (((3 : ℝ) / 5 : ℝ) : ℂ) * ψ s) := by
  refine ⟨continuous_const.mul hψ, ?_, ?_⟩
  · intro y hy
    exact hcut y (right_ne_zero_of_mul hy)
  · intro y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have := hnorm y
    linarith

lemma isProbe_scaledProbe {u : ℝ} (hu : 0 < u) :
    IsProbe u (fun s => (((3 : ℝ) / 5 : ℝ) : ℂ) * Erdos287.SpectralProbe.scaledProbe u s) :=
  isProbe_three_fifths (Erdos287.SpectralProbe.scaledProbe_continuous u)
    (fun _ hs => Erdos287.SpectralProbe.scaledProbe_support hu hs) (norm_scaledProbe_le u)

lemma isProbe_chirpedProbe (t : ℝ) {u : ℝ} (hu : 0 < u) :
    IsProbe u (fun s => (((3 : ℝ) / 5 : ℝ) : ℂ) * Erdos287.SpectralProbe.chirpedProbe t u s) :=
  isProbe_three_fifths (Erdos287.SpectralProbe.chirpedProbe_continuous t hu)
    (fun _ hs => Erdos287.SpectralProbe.chirpedProbe_support t hu hs)
    (fun s => by rw [Erdos287.SpectralProbe.norm_chirpedProbe]; exact norm_scaledProbe_le u s)

lemma norm_gramM_le_of_three_fifths {R m : ℕ} {u B : ℝ} {ψ : ℝ → ℂ}
    (h : ‖GramM R m u (fun s => (((3 : ℝ) / 5 : ℝ) : ℂ) * ψ s)‖ ≤ B) :
    ‖GramM R m u ψ‖ ≤ 25 / 9 * B := by
  rw [gramM_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  have h0 := norm_nonneg (GramM R m u ψ)
  nlinarith

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/CRK/HoloGen.lean (this project)
section
namespace BlueMod.CRK

open scoped ComplexConjugate
open Erdos287.HolomorphicPoincare (nAtiveSpectralBasis spectralCoefficient)
open Erdos287.HolomorphicSieve (cuspTranslate)


set_option maxHeartbeats 800000 in
noncomputable def neumannSpecW (w : ℕ → ℂ) (N n m : ℕ) [NeZero N] : ℂ :=
  ∑' k : ℕ, w k *
    ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))

set_option maxHeartbeats 800000 in
noncomputable def mixedNeumannSpecW (w : ℕ → ℂ) {u v : ℕ} [NeZero (u * v)]
    (A : Erdos287.CuspNormalizer.Data u v) (hu : 0 < u) (n m : ℕ) : ℂ :=
  ∑' k : ℕ, w k *
    ∑' i : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient (cuspTranslate A.inverse hu
            ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i)) m))

section HoloGenAux

open Erdos287.HolomorphicSieve (Forms qCoefficient peterssonVector
  fixed_holomorphic_large_sieve_factorial halfPower_square)
open Erdos287.HolomorphicPoincare (spectralCoefficient_eq_normalizedCoefficient)

set_option maxHeartbeats 800000 in
lemma hg_spectral_norm_sq {N k : ℕ} (f : Forms N k) {n : ℕ} (hn : 0 < n) :
    ‖spectralCoefficient f n‖ ^ 2 = ‖qCoefficient f n‖ ^ 2 / (4 * Real.pi * n) ^ (k - 1) := by
  have hp : (0 : ℝ) < 4 * Real.pi * n := mul_pos (by positivity) (by exact_mod_cast hn)
  rw [Erdos287.HolomorphicPoincare.spectralCoefficient, norm_div, div_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _), halfPower_square (k - 1) _ hp]

set_option maxHeartbeats 800000 in
lemma hg_specPet_eq (N : ℕ) [NeZero N] {m : ℕ} (hm : 0 < m) (w : ℕ) :
    Exc.specPet N m w = ∑' i : (nAtiveSpectralBasis N (2 * w)).index,
      ((2 * w - 2).factorial : ℝ) *
        ‖spectralCoefficient ((nAtiveSpectralBasis N (2 * w)).forms i) m‖ ^ 2 := by
  unfold Exc.specPet
  rw [dif_pos (NeZero.pos N)]
  refine tsum_congr fun i => ?_
  rw [hg_spectral_norm_sq _ hm, Exc.repoPetScale]
  ring

set_option maxHeartbeats 800000 in
lemma hg_sieve_sum {ι : Type*} {N k : ℕ} [NeZero N] (f : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i))) (I : Finset ℕ) (b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P)
    (S : Finset ι) :
    ∑ i ∈ S, (k.factorial : ℝ) * ‖∑ n ∈ I, b n * spectralCoefficient (f i) n‖ ^ 2 ≤
      400 * (1 + P / N) * ∑ n ∈ I, ‖b n‖ ^ 2 := by
  rw [← Finset.mul_sum]
  simpa only [spectralCoefficient_eq_normalizedCoefficient] using
    fixed_holomorphic_large_sieve_factorial (NeZero.pos N) f hf S I b hP hn hnP

set_option maxHeartbeats 800000 in
lemma hg_cs_real {ι : Type*} (c : ℝ) (hc : 0 ≤ c) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (hxs : Summable fun i => c * x i ^ 2) (Y : ℝ)
    (hys : ∀ S : Finset ι, ∑ i ∈ S, c * y i ^ 2 ≤ Y) :
    Summable (fun i => c * (x i * y i)) ∧
      ∑' i, c * (x i * y i) ≤ Real.sqrt (∑' i, c * x i ^ 2) * Real.sqrt Y := by
  have hX0 : 0 ≤ ∑' i, c * x i ^ 2 := tsum_nonneg fun i => mul_nonneg hc (sq_nonneg _)
  have hfin : ∀ S : Finset ι, ∑ i ∈ S, c * (x i * y i) ≤
      Real.sqrt (∑' i, c * x i ^ 2) * Real.sqrt Y := by
    intro S
    have h1 : ∑ i ∈ S, c * x i ^ 2 ≤ ∑' i, c * x i ^ 2 :=
      hxs.sum_le_tsum S (fun i _ => mul_nonneg hc (sq_nonneg _))
    have h2 := hys S
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S x y
    have hL : 0 ≤ ∑ i ∈ S, c * (x i * y i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg hc (mul_nonneg (hx i) (hy i))
    have hA : 0 ≤ ∑ i ∈ S, c * x i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg hc (sq_nonneg _)
    have hsq : (∑ i ∈ S, c * (x i * y i)) ^ 2 ≤ (∑' i, c * x i ^ 2) * Y := by
      rw [← Finset.mul_sum]
      calc (c * ∑ i ∈ S, x i * y i) ^ 2 = c ^ 2 * (∑ i ∈ S, x i * y i) ^ 2 := by ring
        _ ≤ c ^ 2 * ((∑ i ∈ S, x i ^ 2) * ∑ i ∈ S, y i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
        _ = (∑ i ∈ S, c * x i ^ 2) * (∑ i ∈ S, c * y i ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ (∑' i, c * x i ^ 2) * Y := mul_le_mul h1 h2
          (Finset.sum_nonneg fun i _ => mul_nonneg hc (sq_nonneg _)) hX0
    rw [← Real.sqrt_mul hX0]
    exact (le_of_eq (Real.sqrt_sq hL).symm).trans (Real.sqrt_le_sqrt hsq)
  exact ⟨summable_of_sum_le (fun i => mul_nonneg hc (mul_nonneg (hx i) (hy i))) hfin,
    Real.tsum_le_of_sum_le (fun i => mul_nonneg hc (mul_nonneg (hx i) (hy i))) hfin⟩

set_option maxHeartbeats 800000 in
lemma hg_core {ι : Type*} {N k : ℕ} [NeZero N] (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i)))
    (hg : Orthonormal ℂ (fun i => peterssonVector (g i))) {m : ℕ} (hm : 0 < m)
    (I : Finset ℕ) (b : ℕ → ℂ) {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun i => ‖(k.factorial : ℂ) * (spectralCoefficient (f i) m *
        conj (∑ n ∈ I, b n * spectralCoefficient (g i) n))‖) ∧
    ∑' i, ‖(k.factorial : ℂ) * (spectralCoefficient (f i) m *
        conj (∑ n ∈ I, b n * spectralCoefficient (g i) n))‖ ≤
      Real.sqrt (∑' i, (k.factorial : ℝ) * ‖spectralCoefficient (f i) m‖ ^ 2) *
        Real.sqrt (400 * (1 + P / N) * ∑ n ∈ I, ‖b n‖ ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hxs : Summable fun i => (k.factorial : ℝ) * ‖spectralCoefficient (f i) m‖ ^ 2 := by
    refine summable_of_sum_le (fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (c := 400 * (1 + (m : ℝ) / N) * ‖(1 : ℂ)‖ ^ 2) fun S => ?_
    have h := hg_sieve_sum f hf {m} (fun _ => 1) hmR (by simpa using hm)
      (by intro n hn; rw [Finset.mem_singleton] at hn; subst hn; linarith) S
    simpa only [Finset.sum_singleton, one_mul] using h
  have h := hg_cs_real (k.factorial : ℝ) (Nat.cast_nonneg _)
    (fun i => ‖spectralCoefficient (f i) m‖)
    (fun i => ‖∑ n ∈ I, b n * spectralCoefficient (g i) n‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hxs _ (hg_sieve_sum g hg I b hP hn hnP)
  simpa only [norm_mul, Complex.norm_natCast, Complex.norm_conj] using h

set_option maxHeartbeats 800000 in
lemma hg_swap {ι : Type*} {N k : ℕ} [NeZero N] (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i)))
    (hg : Orthonormal ℂ (fun i => peterssonVector (g i))) {m : ℕ} (hm : 0 < m)
    (I : Finset ℕ) (β : ℕ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    ∑ j ∈ I, β j * ∑' i, (k.factorial : ℂ) *
        (spectralCoefficient (f i) m * conj (spectralCoefficient (g i) j)) =
      ∑' i, (k.factorial : ℂ) * (spectralCoefficient (f i) m *
        conj (∑ n ∈ I, conj (β n) * spectralCoefficient (g i) n)) := by
  have hs : ∀ j ∈ I, Summable fun i => β j * ((k.factorial : ℂ) *
      (spectralCoefficient (f i) m * conj (spectralCoefficient (g i) j))) := by
    intro j hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast hn j hj
    have h := (hg_core f g hf hg hm {j} (fun _ => 1) hjR (by simpa using hn j hj)
      (by intro n hn'; rw [Finset.mem_singleton] at hn'; subst hn'; linarith)).1
    simp only [Finset.sum_singleton, one_mul] at h
    exact (Summable.of_norm h).mul_left (β j)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun i => ?_
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_conj]
  ring

set_option maxHeartbeats 800000 in
lemma hg_perk {ι : Type*} {N w : ℕ} [NeZero N] (hw : 2 ≤ w) (f g : ι → Forms N w)
    (hf : Orthonormal ℂ (fun i => peterssonVector (f i)))
    (hg : Orthonormal ℂ (fun i => peterssonVector (g i))) {m : ℕ} (hm : 0 < m)
    (I : Finset ℕ) (β : ℕ → ℂ) {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖∑ j ∈ I, β j * ∑' i, ((w - 2).factorial : ℂ) *
        (spectralCoefficient (f i) m * conj (spectralCoefficient (g i) j))‖ ≤
      Real.sqrt (∑' i, ((w - 2).factorial : ℝ) * ‖spectralCoefficient (f i) m‖ ^ 2) *
        Real.sqrt (400 * (1 + P / N) * ∑ n ∈ I, ‖β n‖ ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [hg_swap f g hf hg hm I β hn]
  have h := hg_core f g hf hg hm I (fun n => conj (β n)) hP hn hnP
  simp only [Complex.norm_conj] at h
  exact (norm_tsum_le_tsum_norm h.1).trans h.2

set_option maxHeartbeats 800000 in
noncomputable def hgCol {N : ℕ} {ι : ℕ → Type} (f g : ∀ k, ι k → Forms N (2 * (k + 1)))
    (m j k : ℕ) : ℂ :=
  ∑' i, ((2 * (k + 1) - 2).factorial : ℂ) *
    (spectralCoefficient (f k i) m * conj (spectralCoefficient (g k i) j))

set_option maxHeartbeats 800000 in
lemma hg_main {N : ℕ} [NeZero N] (ι : ℕ → Type) (f g : ∀ k, ι k → Forms N (2 * (k + 1)))
    (hf : ∀ k, Orthonormal ℂ (fun i => peterssonVector (f k i)))
    (hg : ∀ k, Orthonormal ℂ (fun i => peterssonVector (g k i)))
    (w : ℕ → ℂ) (W : ℝ) (m : ℕ) (J : ℝ) (β : ℕ → ℂ) (B : ℝ) (hm : 0 < m) (hJ : 1 / 2 ≤ J)
    (hB : 0 ≤ B)
    (hX : ∀ k, ∑' i, ((2 * (k + 1) - 2).factorial : ℝ) *
      ‖spectralCoefficient (f k i) m‖ ^ 2 ≤ B)
    (hw : Summable (fun k => ‖w k‖)) (hW : ∑' k, ‖w k‖ ≤ W) :
    ‖∑ j ∈ Jd J, β j * ∑' k, w k * ∑' i, ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient (f k i) m * conj (spectralCoefficient (g k i) j))‖ ≤
      20 * W * Real.sqrt (1 + B) * Real.sqrt (1 + J / N) * Anorm J β := by
  show ‖∑ j ∈ Jd J, β j * ∑' k, w k * hgCol f g m j k‖ ≤ _
  have hJ0 : 0 < J := by linarith
  have hJd : ∀ n ∈ Jd J, 0 < n ∧ (n : ℝ) ≤ 2 * J := by
    intro n hn
    rw [Jd, Finset.mem_Ioc] at hn
    refine ⟨by omega, ?_⟩
    exact (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
  have hJN : 0 ≤ 1 + J / N := add_nonneg zero_le_one (div_nonneg hJ0.le (Nat.cast_nonneg _))
  set D : ℝ := Real.sqrt (1 + B) * (20 * Real.sqrt (1 + J / N) * Anorm J β) with hD
  have hD0 : 0 ≤ D := by rw [hD, Anorm]; positivity
  have hper : ∀ k, ‖∑ j ∈ Jd J, β j * hgCol f g m j k‖ ≤ D := by
    intro k
    have h := hg_perk (by omega : 2 ≤ 2 * (k + 1)) (f k) (g k) (hf k) (hg k) hm (Jd J) β hJ0
      (fun n hn => (hJd n hn).1) (fun n hn => (hJd n hn).2)
    refine h.trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hX k])) (le_of_eq ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h400 : Real.sqrt 400 = 20 := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Anorm, Real.sqrt_mul (mul_nonneg (by norm_num) hJN), Real.sqrt_mul (by norm_num), h400]
  have hcol : ∀ j ∈ Jd J, Summable (fun k => β j * (w k * hgCol f g m j k)) := by
    intro j hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast (hJd j hj).1
    set C : ℝ := Real.sqrt (1 + B) * Real.sqrt (400 * (1 + j / N) * 1) with hC
    have hb : ∀ k, ‖hgCol f g m j k‖ ≤ C := by
      intro k
      have h := hg_perk (by omega : 2 ≤ 2 * (k + 1)) (f k) (g k) (hf k) (hg k) hm {j}
        (fun _ => 1) hjR (by simpa using (hJd j hj).1)
        (by intro n hn; rw [Finset.mem_singleton] at hn; subst hn; linarith)
      simp only [Finset.sum_singleton, one_mul, norm_one, one_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hX k]))
        (Real.sqrt_nonneg _))
    refine Summable.mul_left (β j) ?_
    refine Summable.of_norm_bounded (hw.mul_right C) fun k => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
  have hswap : ∑ j ∈ Jd J, β j * ∑' k, w k * hgCol f g m j k =
      ∑' k, w k * ∑ j ∈ Jd J, β j * hgCol f g m j k := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hcol]
    refine tsum_congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hswap]
  have hle : ∀ k, ‖w k * ∑ j ∈ Jd J, β j * hgCol f g m j k‖ ≤ ‖w k‖ * D := by
    intro k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hper k) (norm_nonneg _)
  have hsum : Summable fun k => ‖w k‖ * D := hw.mul_right D
  calc ‖∑' k, w k * ∑ j ∈ Jd J, β j * hgCol f g m j k‖
      ≤ ∑' k, ‖w k * ∑ j ∈ Jd J, β j * hgCol f g m j k‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum)
    _ ≤ ∑' k, ‖w k‖ * D :=
        Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum) hsum
    _ = (∑' k, ‖w k‖) * D := tsum_mul_right
    _ ≤ W * D := mul_le_mul_of_nonneg_right hW hD0
    _ = 20 * W * Real.sqrt (1 + B) * Real.sqrt (1 + J / N) * Anorm J β := by rw [hD]; ring

end HoloGenAux

set_option maxHeartbeats 800000 in
theorem holo_ord_gen : ∃ K : ℝ, 0 < K ∧ ∀ (w : ℕ → ℂ) (W : ℝ) (m : ℕ) (J : ℝ) (β : ℕ → ℂ) (B : ℝ),
    0 < m → 1 / 2 ≤ J → 0 ≤ B → (∀ k : ℕ, 1 ≤ k → Exc.specPet 1 m k ≤ B) →
    Summable (fun k => ‖w k‖) → ∑' k, ‖w k‖ ≤ W →
      ‖∑ j ∈ Jd J, β j * neumannSpecW w 1 m j‖ ≤
        K * W * Real.sqrt (1 + B) * Real.sqrt (1 + J / 1) * Anorm J β := by
  refine ⟨20, by norm_num, ?_⟩
  intro w W m J β B hm hJ hB hspec hw hW
  have key := hg_main (N := 1) (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).index)
    (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms)
    (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).forms)
    (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).orthonormal)
    (fun k => (nAtiveSpectralBasis 1 (2 * (k + 1))).orthonormal)
    w W m J β B hm hJ hB
    (fun k => (hg_specPet_eq 1 hm (k + 1)).symm.le.trans (hspec (k + 1) (by omega))) hw hW
  refine key.trans (le_of_eq ?_)
  rw [Nat.cast_one]

set_option maxHeartbeats 800000 in
theorem holo_mixed_gen : ∃ K : ℝ, 0 < K ∧ ∀ (w : ℕ → ℂ) (W : ℝ) (R m : ℕ) (hR : 1 < R) (J : ℝ)
    (β : ℕ → ℂ) (B : ℝ), 0 < m → 1 / 2 ≤ J → 0 ≤ B → (∀ k : ℕ, 1 ≤ k → Exc.specPet R m k ≤ B) →
    Summable (fun k => ‖w k‖) → ∑' k, ‖w k‖ ≤ W →
      ‖∑ j ∈ Jd J, β j * (haveI : NeZero (R * 1) := ⟨by omega⟩
          mixedNeumannSpecW w (Exc.frickeData R) (by omega : 0 < R) m j)‖ ≤
        K * W * Real.sqrt (1 + B) * Real.sqrt (1 + J / R) * Anorm J β := by
  refine ⟨20, by norm_num, ?_⟩
  intro w W R m hR J β B hm hJ hB hspec hw hW
  haveI : NeZero (R * 1) := ⟨by omega⟩
  have hR0 : 0 < R := by omega
  have key := hg_main (N := R * 1) (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).index)
    (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms)
    (fun k i => cuspTranslate (Exc.frickeData R).inverse hR0
      ((nAtiveSpectralBasis (R * 1) (2 * (k + 1))).forms i))
    (fun k => (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).orthonormal)
    (fun k => Erdos287.HolomorphicSieve.orthonormal_cuspTranslate (Exc.frickeData R).inverse hR0 _
      (nAtiveSpectralBasis (R * 1) (2 * (k + 1))).orthonormal)
    w W m J β B hm hJ hB
    (fun k => (hg_specPet_eq (R * 1) hm (k + 1)).symm.le.trans
      (by rw [Nat.mul_one]; exact hspec (k + 1) (by omega))) hw hW
  refine key.trans (le_of_eq ?_)
  rw [Nat.mul_one]

end BlueMod.CRK
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/ProfileOppReg.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem profile_opp_reg (R : ℕ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hr : 1/4 ≤ r) : ‖specMult R (-1) Y g U r‖ ≤ Dg g * regW 1 r := by
  have hC : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * Erdos287.BesselTransform.derivativeBudget g := by
    have h1 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have h2 := Erdos287.BesselTransform.derivativeBudget_nonneg g
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) h2
  have hW : regW 1 r = Erdos287.SpectralProbe.decayingRegularSurfaceWeight r := by
    unfold regW Erdos287.SpectralProbe.decayingRegularSurfaceWeight
      Erdos287.SpectralProbe.regularSurfaceWeight
    rw [div_one]
  have hW0 : 0 ≤ Erdos287.SpectralProbe.decayingRegularSurfaceWeight r :=
    Erdos287.SpectralProbe.decayingRegularSurfaceWeight_nonneg r
  have hDg : Dg g = 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
      Erdos287.BesselTransform.derivativeBudget g) := by
    unfold Dg; ring
  have hfin : ∀ x : ℝ, x ≤ (Real.exp 200 * (1 + Real.log (2 * Y)) *
      Erdos287.BesselTransform.derivativeBudget g) *
        Erdos287.SpectralProbe.decayingRegularSurfaceWeight r → x ≤ Dg g * regW 1 r := by
    intro x hx
    have hp := mul_nonneg hC hW0
    rw [hDg, hW]
    linarith
  unfold specMult
  rw [dif_pos hR]
  split_ifs with hr' hs
  · exact absurd hs (by decide)
  · exact hfin _ (Erdos287.SpectralProbe.oppositeRegularProfile_upper hR (U : ℝ) g hY ⟨r, hr'⟩ hr)
  · rw [norm_zero]
    exact hfin _ (mul_nonneg hC hW0)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/ProfileSameReg.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory
open Erdos287.BesselTransform (LogTest)

theorem profile_same_reg (R : ℕ) (Y : ℝ) (g : LogTest Y) (U : ℕ) (r : ℝ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hr : 1/4 ≤ r) : ‖specMult R 1 Y g U r‖ ≤ Dg g * regW 1 r := by
  have hC : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * Erdos287.BesselTransform.derivativeBudget g := by
    have h1 : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have h2 := Erdos287.BesselTransform.derivativeBudget_nonneg g
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) h2
  have hW : regW 1 r = Erdos287.SpectralProbe.decayingRegularSurfaceWeight r := by
    unfold regW Erdos287.SpectralProbe.decayingRegularSurfaceWeight
      Erdos287.SpectralProbe.regularSurfaceWeight
    rw [div_one]
  have hW0 : 0 ≤ Erdos287.SpectralProbe.decayingRegularSurfaceWeight r :=
    Erdos287.SpectralProbe.decayingRegularSurfaceWeight_nonneg r
  have hDg : Dg g = 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) *
      Erdos287.BesselTransform.derivativeBudget g) := by
    unfold Dg; ring
  have hfin : ∀ x : ℝ, x ≤ (Real.exp 200 * (1 + Real.log (2 * Y)) *
      Erdos287.BesselTransform.derivativeBudget g) *
        Erdos287.SpectralProbe.decayingRegularSurfaceWeight r → x ≤ Dg g * regW 1 r := by
    intro x hx
    have hp := mul_nonneg hC hW0
    rw [hDg, hW]
    linarith
  unfold specMult
  rw [dif_pos hR]
  split_ifs with hr' hs
  · have hb := Erdos287.SpectralProbe.sameSignRegularProfile_upper hR (U : ℝ) g hY ⟨r, hr'⟩
    have he : repoSameMult g r =
        Erdos287.SpectralProbe.sameSignRegularProfile hR (U : ℝ) g hY ⟨r, hr'⟩ := by
      unfold repoSameMult
      rw [if_pos hr]
      rfl
    rw [he]
    exact hfin _ hb
  · exact absurd rfl hs
  · rw [norm_zero]
    exact hfin _ (mul_nonneg hC hW0)

end BlueMod.Exc
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Exceptional/BridgeFields/RegWindows.lean (this project)
section
namespace BlueMod.Exc

open MeasureTheory Set
open scoped ComplexConjugate
open Erdos287.BesselTransform (LogTest)
open Erdos287.SpectralProbe (regularSurfaceWeight regularSurfaceWeight_nonneg regularSurfaceWeight_le_one
  regularSurfaceWeight_continuous integrable_regularSurfaceWeight lowRegularWindow highRegularWindow
  measurableSet_lowRegularWindow measurableSet_highRegularWindow regularWindow_cover lowRegularWindow_disjoint_high
  highRegularWindow_pairwiseDisjoint bandCoefficientVector subbandCoefficientVector regular_surface_window_integral
  bandScalarMeasure_fixed_projection_ae surfaceSubband_fixed_band surfaceSpectralProjection_idempotent
  continuous_high_spectral_bound continuous_low_spectral_bound highAverageProfile lowAverageProfile
  subband_high_probe_identity subband_low_probe_identity surfaceSpectralProjection_norm_le chirpedVector lowVector
  scaledProbe chirpedProbe)
open Erdos287.MaassPoincare (surfaceSpectralMeasure surfaceSpectralProjection)
open Erdos287.KuznetsovRadial (bandLaplacian bandLaplacian_isSelfAdjoint)
open Erdos287.SpectralResolution (scalarMeasure complexContinuousCalculus)

private lemma pka6ae43_regW_eq (T r : ℝ) :
    regW T r = regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4) / T) ^ 4 := rfl

private lemma pka6ae43_regW_nonneg {T : ℝ} (hT : 0 < T) (r : ℝ) : 0 ≤ regW T r := by
  rw [pka6ae43_regW_eq]
  exact div_nonneg (regularSurfaceWeight_nonneg r) (by positivity)

private lemma pka6ae43_regW_le_regular {T : ℝ} (hT : 0 < T) (r : ℝ) : regW T r ≤ regularSurfaceWeight r := by
  rw [pka6ae43_regW_eq]
  apply div_le_self (regularSurfaceWeight_nonneg r)
  apply one_le_pow₀
  have : 0 ≤ Real.sqrt (r - 1 / 4) / T := by positivity
  linarith

private lemma pka6ae43_regW_continuous {T : ℝ} (hT : 0 < T) : Continuous (regW T) := by
  have he : regW T = fun r => regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4) / T) ^ 4 := rfl
  rw [he]
  exact regularSurfaceWeight_continuous.div (by fun_prop) (fun r => by positivity)

private lemma pka6ae43_integrable_regW (μ : Measure ℝ) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T) :
    Integrable (regW T) μ := by
  apply Integrable.of_bound (pka6ae43_regW_continuous hT).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pka6ae43_regW_nonneg hT r)]
    exact (pka6ae43_regW_le_regular hT r).trans (regularSurfaceWeight_le_one r))

private lemma pka6ae43_regW_high {T : ℝ} (hT : 0 < T) {r : ℝ} (j : ℕ) (hj : (j : ℝ) ≤ Real.sqrt (r - 1 / 4)) :
    regW T r ≤ (1 / (1 + (j : ℝ) / T) ^ 4) * regularSurfaceWeight r := by
  have hp : (1 + (j : ℝ) / T) ^ 4 ≤ (1 + Real.sqrt (r - 1 / 4) / T) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    have := div_le_div_of_nonneg_right hj hT.le
    linarith
  rw [pka6ae43_regW_eq, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (regularSurfaceWeight_nonneg r) (by positivity) hp

private noncomputable def pka6ae43_tele (T : ℝ) (k : ℕ) : ℝ := 1 / (1 + (k : ℝ) / T) ^ 2

private lemma pka6ae43_window_coeff {T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    (1 / (1 + (j : ℝ) / T) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) ≤ 3 * T ^ 2 * (pka6ae43_tele T j - pka6ae43_tele T (j + 1)) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (j : ℝ) / T := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 / T := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := by rw [hd, div_le_one hT0]; exact hT
  have hTd : T * d = 1 := by rw [hd]; field_simp
  have hjx : (j : ℝ) = T * x := by rw [hx]; field_simp
  have hx1 : (((j + 1 : ℕ) : ℝ)) / T = x + d := by rw [hx, hd]; push_cast; ring
  have hA : 0 < 1 + x := by linarith
  have hB : 0 < 1 + x + d := by linarith
  have hL : (1 / (1 + (j : ℝ) / T) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) = (T * x + 3 / 2) / (1 + x) ^ 4 := by
    rw [← hx, hjx]; ring
  have hR : 3 * T ^ 2 * (pka6ae43_tele T j - pka6ae43_tele T (j + 1)) =
      3 * T * (2 * (1 + x) + d) / ((1 + x) ^ 2 * (1 + x + d) ^ 2) := by
    unfold pka6ae43_tele
    rw [hx1, ← hx]
    have e1 : 3 * T ^ 2 * ((1 + x + d) ^ 2 - (1 + x) ^ 2) = 3 * T * (2 * (1 + x) + d) := by
      linear_combination (3 * T * (2 * (1 + x) + d)) * hTd
    rw [← e1]
    field_simp
    ring
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (1 + x + d) ^ 2 ≤ 4 * (1 + x) ^ 2 := by nlinarith
  have hlin : 4 * (T * x + 3 / 2) ≤ 3 * T * (2 * (1 + x) + d) := by
    have h1 : 0 ≤ T * x := by positivity
    nlinarith
  have hTx : 0 ≤ T * x + 3 / 2 := by positivity
  have key : (T * x + 3 / 2) * (1 + x + d) ^ 2 ≤ 3 * T * (2 * (1 + x) + d) * (1 + x) ^ 2 := by
    calc (T * x + 3 / 2) * (1 + x + d) ^ 2 ≤ (T * x + 3 / 2) * (4 * (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hTx
      _ = (4 * (T * x + 3 / 2)) * (1 + x) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlin (by positivity)
  calc (T * x + 3 / 2) * ((1 + x) ^ 2 * (1 + x + d) ^ 2)
      = (1 + x) ^ 2 * ((T * x + 3 / 2) * (1 + x + d) ^ 2) := by ring
    _ ≤ (1 + x) ^ 2 * (3 * T * (2 * (1 + x) + d) * (1 + x) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

private lemma pka6ae43_tele_sum_le {T : ℝ} (hT : 0 < T) (K : ℕ) :
    (∑ j ∈ Finset.range K, (pka6ae43_tele T j - pka6ae43_tele T (j + 1))) ≤ 1 := by
  rw [Finset.sum_range_sub']
  have h0 : pka6ae43_tele T 0 = 1 := by simp [pka6ae43_tele]
  have hK : 0 ≤ pka6ae43_tele T K := by unfold pka6ae43_tele; positivity
  linarith

private lemma pka6ae43_regW_integral_of_windows (μ : Measure ℝ) [IsFiniteMeasure μ] (U : ℝ) {T G : ℝ}
    (hT : 1 ≤ T) (hG : 0 ≤ G)
    (hlow : (∫ r in lowRegularWindow U, regularSurfaceWeight r ∂μ) ≤ Real.exp 260000 * G)
    (hhigh : ∀ j : ℕ, (∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ) ≤
      25 * (1 + ((j : ℝ) + 1 / 2)) * G) :
    (∫ r in Icc (1 / 4) U, regW T r ∂μ) ≤ (Real.exp 260000 + 75 * T ^ 2) * G := by
  have hT0 : 0 < T := by linarith
  have hiW := integrable_regularSurfaceWeight μ
  have hiD := pka6ae43_integrable_regW μ hT0
  have hlowD : (∫ r in lowRegularWindow U, regW T r ∂μ) ≤ Real.exp 260000 * G :=
    (integral_mono hiD.integrableOn hiW.integrableOn (fun r => pka6ae43_regW_le_regular hT0 r)).trans hlow
  have hhighD (j : ℕ) : (∫ r in highRegularWindow U j, regW T r ∂μ) ≤
      75 * T ^ 2 * (pka6ae43_tele T j - pka6ae43_tele T (j + 1)) * G := by
    have hα : 0 ≤ 1 / (1 + (j : ℝ) / T) ^ 4 := by positivity
    calc
      _ ≤ (1 / (1 + (j : ℝ) / T) ^ 4) * ∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ := by
        rw [← integral_const_mul]
        apply integral_mono_ae hiD.integrableOn (hiW.const_mul _).integrableOn
        filter_upwards [ae_restrict_mem (measurableSet_highRegularWindow U j)] with r hr
        exact pka6ae43_regW_high hT0 j hr.2.2.1
      _ ≤ (1 / (1 + (j : ℝ) / T) ^ 4) * (25 * (1 + ((j : ℝ) + 1 / 2)) * G) :=
        mul_le_mul_of_nonneg_left (hhigh j) hα
      _ = (25 * G) * ((1 / (1 + (j : ℝ) / T) ^ 4) * (1 + ((j : ℝ) + 1 / 2))) := by ring
      _ ≤ (25 * G) * (3 * T ^ 2 * (pka6ae43_tele T j - pka6ae43_tele T (j + 1))) :=
        mul_le_mul_of_nonneg_left (pka6ae43_window_coeff hT j) (by positivity)
      _ = _ := by ring
  let K := Nat.floor (Real.sqrt (max U 0)) + 1
  have hsplit : (∫ r in Icc (1 / 4) U, regW T r ∂μ) =
      (∫ r in lowRegularWindow U, regW T r ∂μ) +
        ∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, regW T r ∂μ := by
    rw [regularWindow_cover, setIntegral_union (by
      simp only [disjoint_iUnion_right]
      intro j hj
      exact lowRegularWindow_disjoint_high U j)
      (Finset.measurableSet_biUnion _ (fun j _ => measurableSet_highRegularWindow U j))
      hiD.integrableOn hiD.integrableOn]
    rw [integral_biUnion_finset _ (fun j _ => measurableSet_highRegularWindow U j)
      (fun i _ j _ hij => highRegularWindow_pairwiseDisjoint U hij) (fun _ _ => hiD.integrableOn)]
  have hsum : (∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, regW T r ∂μ) ≤ 75 * T ^ 2 * G := by
    calc
      _ ≤ ∑ j ∈ Finset.range K, 75 * T ^ 2 * (pka6ae43_tele T j - pka6ae43_tele T (j + 1)) * G :=
        Finset.sum_le_sum (fun j _ => hhighD j)
      _ = (75 * T ^ 2 * G) * ∑ j ∈ Finset.range K, (pka6ae43_tele T j - pka6ae43_tele T (j + 1)) := by
        rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ (75 * T ^ 2 * G) * 1 := mul_le_mul_of_nonneg_left (pka6ae43_tele_sum_le hT0 K) (by positivity)
      _ = _ := by ring
  rw [hsplit]
  calc _ ≤ Real.exp 260000 * G + 75 * T ^ 2 * G := add_le_add hlowD hsum
    _ = _ := by ring

private lemma pka6ae43_high_window_le {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ)) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) {τ : ℝ} (hτ : 0 ≤ τ)
    (hfreq : ∀ r ∈ B, 10 ≤ Real.sqrt (r - 1 / 4) ∧ |τ - Real.sqrt (r - 1 / 4)| ≤ 1 / 2) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        (25 * (1 + τ)) * ‖chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  have hprobe : complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (highAverageProfile (bandLaplacian hN T) τ) v =
        surfaceSpectralProjection hN B hB (chirpedVector hN I (fun n => conj (a n)) P hP hn0 hnP τ) :=
    subband_high_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP τ
  calc
    _ ≤ (25 * (1 + τ)) * ‖complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (highAverageProfile (bandLaplacian hN T) τ) v‖ ^ 2 :=
      continuous_high_spectral_bound _ _ v hτ hrange
    _ ≤ _ := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (by positivity)

private lemma pka6ae43_low_window_le {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ)) (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hfreq : ∀ r ∈ B, Real.sqrt (r - 1 / 4) ≤ 10) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        Real.exp 260000 * ‖lowVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      Real.sqrt (r.val - 1 / 4) ≤ 10 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  have hprobe : complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (lowAverageProfile (bandLaplacian hN T)) v =
        surfaceSpectralProjection hN B hB (lowVector hN I (fun n => conj (a n)) P hP hn0 hnP) :=
    subband_low_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP
  calc
    _ ≤ Real.exp 260000 * ‖complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (lowAverageProfile (bandLaplacian hN T)) v‖ ^ 2 :=
      continuous_low_spectral_bound _ _ v hrange
    _ ≤ _ := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN B hB _) 2) (Real.exp_pos _).le

private lemma pka6ae43_conj_one : (fun m : ℤ => conj (FI.one m)) = FI.one := by
  funext m
  simp [FI.one]

theorem b_regWindows : RegWindows repoSpecData := by
  refine ⟨25 / 9 * (Real.exp 260000 + 75), 1 / 10000, by positivity, by norm_num, by norm_num, ?_⟩
  intro R n U T B hR hn hT hGram
  have hB0 : 0 ≤ B := by
    have h := hGram (1 / 1000) (fun _ => 0) (by norm_num) (by norm_num)
      ⟨continuous_const, fun y hy => (hy rfl).elim, fun y => by simp⟩
    exact (norm_nonneg _).trans h
  have hG : 0 ≤ 25 / 9 * B := by positivity
  have hn0 : ∀ m ∈ ({n} : Finset ℤ), m ≠ 0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hnP : ∀ m ∈ ({n} : Finset ℤ), (m.natAbs : ℝ) ≤ 2 * (n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith
  have hμ : repoSpecData.μ R n U =
      surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0) := by
    show FI.repoMu R {n} FI.one (U : ℝ) = _
    unfold FI.repoMu
    rw [dite_eq_left ⟨hR, hn0⟩]
  rw [hμ]
  have hsupp : ∀ᵐ r ∂surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0),
      r ∈ Icc 0 (U : ℝ) :=
    Erdos287.SpectralProbe.surfaceSpectralMeasure_fixed_projection_ae hR _ measurableSet_Icc _
      (Erdos287.SpectralProbe.bandCoefficientVector_projection hR _ _ _ hn0)
  have hset : (∫ r in regBand, regW T r ∂surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0)) =
      ∫ r in Icc (1 / 4) (U : ℝ), regW T r
        ∂surfaceSpectralMeasure hR (bandCoefficientVector hR (U : ℝ) {n} FI.one hn0) := by
    apply setIntegral_congr_set
    filter_upwards [hsupp] with r hr
    exact ⟨fun h => ⟨h, hr.2⟩, fun h => h.1⟩
  rw [hset]
  refine (pka6ae43_regW_integral_of_windows _ (U : ℝ) hT hG ?_ ?_).trans ?_
  ·
    have hlow := pka6ae43_low_window_le hR (U : ℝ) (lowRegularWindow U) (measurableSet_lowRegularWindow U)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) {n} FI.one hP hn0 hnP
      (fun r hr => hr.2)
    rw [pka6ae43_conj_one] at hlow
    have hgram : ‖lowVector hR {n} FI.one (n.natAbs : ℝ) hP hn0 hnP‖ ^ 2 =
        ‖GramM R n.natAbs 10000 (scaledProbe 10000)‖ :=
      scaledSingle_norm_sq_eq_norm_gramM hR n hn (by norm_num) hP _
        (Erdos287.SpectralProbe.scaledProbe_continuous _)
        (fun s hs => Erdos287.SpectralProbe.scaledProbe_support (by norm_num) hs) hn0 hnP
    have hb := norm_gramM_le_of_three_fifths
      (hGram 10000 _ (by norm_num) (by norm_num) (isProbe_scaledProbe (by norm_num : (0 : ℝ) < 10000)))
    rw [hgram] at hlow
    exact hlow.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  ·
    intro j
    have hhigh := pka6ae43_high_window_le hR (U : ℝ) (highRegularWindow U j) (measurableSet_highRegularWindow U j)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) {n} FI.one hP hn0 hnP
      (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) (fun r hr => by
        refine ⟨hr.2.1.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hr.2.2.1, hr.2.2.2])
    rw [pka6ae43_conj_one] at hhigh
    have hgram : ‖chirpedVector hR {n} FI.one (n.natAbs : ℝ) hP hn0 hnP ((j : ℝ) + 1 / 2)‖ ^ 2 =
        ‖GramM R n.natAbs (1 / 1000) (chirpedProbe ((j : ℝ) + 1 / 2) (1 / 1000))‖ :=
      scaledSingle_norm_sq_eq_norm_gramM hR n hn (by norm_num) hP _
        (Erdos287.SpectralProbe.chirpedProbe_continuous _ (by norm_num))
        (fun s hs => Erdos287.SpectralProbe.chirpedProbe_support _ (by norm_num) hs) hn0 hnP
    have hb := norm_gramM_le_of_three_fifths
      (hGram (1 / 1000) _ (by norm_num) (by norm_num)
        (isProbe_chirpedProbe ((j : ℝ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 1000)))
    rw [hgram] at hhigh
    exact hhigh.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  ·
    have h2 : 1 ≤ (1 + T) ^ 2 := by nlinarith
    have h3 : T ^ 2 ≤ (1 + T) ^ 2 := by nlinarith
    have he := Real.exp_pos 260000
    have h1 : Real.exp 260000 + 75 * T ^ 2 ≤ (Real.exp 260000 + 75) * (1 + T) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h2 he.le]
    calc (Real.exp 260000 + 75 * T ^ 2) * (25 / 9 * B)
        ≤ (Real.exp 260000 + 75) * (1 + T) ^ 2 * (25 / 9 * B) := mul_le_mul_of_nonneg_right h1 hG
      _ = _ := by ring

end BlueMod.Exc
end

