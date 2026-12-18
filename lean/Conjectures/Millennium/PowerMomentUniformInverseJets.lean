import Conjectures.Millennium.PowerMomentRank
import Conjectures.Millennium.MovingRealPowerBump
import Conjectures.Millennium.MovingSupportSmoothIntegral
import Conjectures.Millennium.SmoothMatrixInversionOnSet

/- SPDX-License-Identifier: Apache-2.0
OpenAI, NavierStokesAndEuler, commit f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
NavierStokes/SmoothPowerMomentMatrix.lean, Family.compact_inverse_jets_bound.
License: https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS, without warranties or conditions of any kind.
Independent port for the Goldbach signature. Modifications: rather than
constructing the upstream family, use actual bump-density measures to
invoke the registered PowerMomentRank, factor smoothness through the
registered moving-integral and pointwise inversion results, and take a
finite absolute sum of bounds obtained directly by continuity. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace JetMeasures16

private theorem bumpDet {n : ℕ} (a l u : Fin n → ℝ) (b : Fin n → ℝ → ℝ)
    (ha : Function.Injective a) (hl : ∀ j, 0 < l j)
    (hsep : ∀ i j, i < j → u i < l j)
    (hc : ∀ j, Continuous (b j)) (hpos : ∀ j t, 0 ≤ b j t)
    (hnz : ∀ j, ∃ t, b j t ≠ 0)
    (hs : ∀ j, Function.support (b j) ⊆ Set.Icc (l j) (u j)) :
    Matrix.det (fun i j : Fin n => ∫ t, t ^ a i * b j t) ≠ 0 := by
  let μ : Fin n → Measure ℝ :=
    fun j => volume.withDensity (fun t => ENNReal.ofReal (b j t))
  have hk (j : Fin n) : HasCompactSupport (b j) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hs j)
  let _ : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    isFiniteMeasure_withDensity_ofReal
      ((hc j).integrable_of_hasCompactSupport (hk j)).hasFiniteIntegral
  have convertIntegral (j : Fin n) (g : ℝ → ℝ) :
      (∫ t in Set.Icc (l j) (u j), g t ∂μ j) = ∫ t, g t * b j t := by
    dsimp only [μ]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (hc j).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Icc]
    have he (t : ℝ) : (ENNReal.ofReal (b j t)).toReal • g t = g t * b j t := by
      rw [ENNReal.toReal_ofReal (hpos j t), smul_eq_mul, mul_comm]
    simp only [he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hb : b j t = 0 := by
      by_contra hne
      exact ht (hs j hne)
    exact mul_eq_zero_of_right _ hb
  have hmass (j : Fin n) : μ j (Set.Icc (l j) (u j)) ≠ 0 := by
    obtain ⟨t, ht⟩ := hnz j
    have h : 0 < ∫ x, b j x :=
      (hc j).integral_pos_of_hasCompactSupport_nonneg_ne_zero (hk j) (hpos j) ht
    intro hzero
    have he := convertIntegral j (fun _ => 1)
    rw [setIntegral_measure_zero _ hzero] at he
    exact h.ne (by simpa only [one_mul] using he)
  have hdet := Conjectures.Millennium.PowerMomentRank n a l u μ ha hl hsep hmass
  simp_rw [convertIntegral] at hdet
  exact hdet

end JetMeasures16

theorem Conjectures.Millennium.PowerMomentUniformInverseJets : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E], ∀ (n : ℕ) (U : Set E) (a l u : E → Fin n → ℝ) (b : E → Fin n → ℝ → ℝ),
    (∀ i, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun p => a p i) U) →
    (∀ j, ContinuousOn (fun p => l p j) U) → (∀ j, ContinuousOn (fun p => u p j) U) →
    (∀ j, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun z : E × ℝ => b z.1 j z.2) (Set.prod U Set.univ)) →
    (∀ p ∈ U, Function.Injective (a p)) → (∀ p ∈ U, ∀ j, 0 < l p j) →
    (∀ p ∈ U, ∀ i j, i < j → u p i < l p j) →
    (∀ p ∈ U, ∀ j t, 0 ≤ b p j t) → (∀ p ∈ U, ∀ j, ∃ t, b p j t ≠ 0) →
    (∀ p ∈ U, ∀ j, Function.support (b p j) ⊆ Set.Icc (l p j) (u p j)) → IsOpen U →
    let M : E → Matrix (Fin n) (Fin n) ℝ := fun p i j => ∫ t, t ^ a p i * b p j t
    ∀ K : Set E, IsCompact K → K ⊆ U → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ p ∈ K,
    ‖iteratedFDeriv ℝ k (fun q i j => ((M q)⁻¹) i j) p‖ ≤ C) := by
  classical
  intro E _ _ _ n U a l u b ha hl hu hb hinj hpos hsep hnonneg hne hs hop M K hK hsub m
  have hdet (p : E) (hp : p ∈ U) : (M p).det ≠ 0 := by
    refine JetMeasures16.bumpDet (a p) (l p) (u p) (b p) (hinj p hp) (hpos p hp)
      (hsep p hp) ?_ (hnonneg p hp) (hne p hp) (hs p hp)
    intro j
    have hslice : Set.MapsTo (fun t : ℝ => (p, t)) Set.univ (U ×ˢ Set.univ) :=
      fun _ _ => ⟨hp, Set.mem_univ _⟩
    exact continuousOn_univ.mp
      ((hb j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hslice)
  have hpow := Conjectures.Millennium.MovingRealPowerBump E n U a l u b ha hl hu hb
    hinj hpos hsep hnonneg hne hs hop
  have hM : ContDiffOn ℝ ∞ (fun p i j => M p i j) U := by
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    refine Conjectures.Millennium.MovingSupportSmoothIntegral E U
      (fun z => z.2 ^ a z.1 i * b z.1 j z.2) (fun p => l p j) (fun p => u p j)
      hop (hpow i j) (hl j) (hu j) ?_
    intro p hp t ht
    exact hs p hp j (right_ne_zero_of_mul ht)
  have hi := Conjectures.Millennium.SmoothMatrixInversionOnSet E n U M hM hdet
  have hj (k : ℕ) := hK.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := k) hi hop (by simp)).mono hsub)
  choose C hC using hj
  refine ⟨∑ r ∈ Finset.range (m + 1), |C r|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro k hk p hp
  refine (hC k p hp).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun r => |C r|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
