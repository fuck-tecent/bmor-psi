import Mathlib
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack39
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack62
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack63

/-
Adapted for version 4.36 from github.com/Galuisss/erdos-287-lean,
revision 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef.
Copyright the Erdos287 contributors. Apache-2.0, see LICENSE.
Selected declarations, adjusted proofs and imports.
-/

-- Adapted from Erdos287.SpectralProbe.ExceptionalBalance
section
namespace Erdos287.SpectralProbe

set_option maxHeartbeats 2600000 in
lemma exceptional_growth_balance {Y A B r θ : ℝ} (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (hr : 0 ≤ r) (hrθ : r ≤ θ) :
    Y ^ (2 * r) ≤ (max 1 (Y ^ 2 / (A * B))) ^ θ * A ^ r * B ^ r := by
  have ha : A ^ r ≠ 0 := (Real.rpow_pos_of_pos hA r).ne'
  have hb : B ^ r ≠ 0 := (Real.rpow_pos_of_pos hB r).ne'
  have heq : (Y ^ 2 / (A * B)) ^ r * A ^ r * B ^ r = Y ^ (2 * r) := by
    calc
      _ = ((Y ^ 2) ^ r / (A ^ r * B ^ r)) * (A ^ r * B ^ r) := by
        rw [Real.div_rpow (sq_nonneg Y) (mul_nonneg hA.le hB.le), Real.mul_rpow hA.le hB.le]
        ring
      _ = (Y ^ 2) ^ r := div_mul_cancel₀ _ (mul_ne_zero ha hb)
      _ = Y ^ (2 * r) := by
        rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
        norm_num
  rw [← heq]
  have hh : (Y ^ 2 / (A * B)) ^ r ≤ (max 1 (Y ^ 2 / (A * B))) ^ θ :=
    (Real.rpow_le_rpow (div_nonneg (sq_nonneg Y) (mul_nonneg hA.le hB.le)) (le_max_right _ _) hr).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hrθ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hA.le _))
    (Real.rpow_nonneg hB.le _)

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.PositiveLevels
section
namespace Erdos287.SpectralProbe

noncomputable section

set_option maxHeartbeats 2600000 in
def succPositiveLevel : ℕ ↪ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  inj' := by
    intro a b h
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) h
    change a + 1 = b + 1 at hh
    omega

set_option maxHeartbeats 2600000 in
def positiveLevelRange (B : ℕ) : Finset ℕ+ := (Finset.range B).map succPositiveLevel

set_option maxHeartbeats 2600000 in
theorem mem_positiveLevelRange (B : ℕ) (l : ℕ+) :
    l ∈ positiveLevelRange B ↔ (l : ℕ) ≤ B := by
  classical
  constructor
  · intro hl
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hl
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) he
    change i + 1 = (l : ℕ) at hh
    have hi' := Finset.mem_range.mp hi
    omega
  · intro hl
    apply Finset.mem_map.mpr
    refine ⟨(l : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
    · have hp := l.pos
      omega
    · apply Subtype.ext
      change (l : ℕ) - 1 + 1 = (l : ℕ)
      have hp := l.pos
      omega

set_option maxHeartbeats 2600000 in
theorem positiveLevelRange_card (B : ℕ) : (positiveLevelRange B).card = B := by
  simp only [positiveLevelRange, Finset.card_map, Finset.card_range]

set_option maxHeartbeats 2600000 in
theorem mem_positiveLevelRange_floor (B : ℝ) (l : ℕ+) :
    l ∈ positiveLevelRange ⌊B⌋₊ ↔ (l : ℝ) ≤ B := by
  rw [mem_positiveLevelRange, Nat.le_floor_iff' l.pos.ne']

set_option maxHeartbeats 2600000 in
theorem sum_eq_sum_of_nonzero_support {α β : Type*} [AddCommMonoid β]
    (I J : Finset α) (f : α → β)
    (hIJ : ∀ i ∈ I, f i ≠ 0 → i ∈ J) (hJI : ∀ i ∈ J, f i ≠ 0 → i ∈ I) :
    ∑ i ∈ I, f i = ∑ i ∈ J, f i := by
  classical
  have hI : (∑ i ∈ I, f i) = ∑ i ∈ I ∪ J, f i := by
    apply Finset.sum_subset Finset.subset_union_left
    intro i hi hnot
    by_contra hfi
    exact hnot (hJI i ((Finset.mem_union.mp hi).resolve_left hnot) hfi)
  have hJ : (∑ i ∈ J, f i) = ∑ i ∈ I ∪ J, f i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i hi hnot
    by_contra hfi
    exact hnot (hIJ i ((Finset.mem_union.mp hi).resolve_right hnot) hfi)
  exact hI.trans hJ.symm

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.TwoExchange.ProductMultiplicity
section
namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

set_option maxHeartbeats 2600000 in
lemma product_level_fiber_card_le (A B : Finset ℕ+) (l : ℕ+) :
    ((A ×ˢ B).filter (fun p => p.1 * p.2 = l)).card ≤ (l : ℕ).divisors.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : ℕ+ × ℕ+ => (p.1 : ℕ))
  · intro p hp
    have he := (Finset.mem_filter.mp hp).2
    apply Nat.mem_divisors.mpr
    refine ⟨⟨(p.2 : ℕ), ?_⟩, l.pos.ne'⟩
    exact (congrArg (fun n : ℕ+ => (n : ℕ)) he).symm
  · intro p hp q hq he
    have hfirst : p.1 = q.1 := Subtype.ext he
    apply Prod.ext hfirst
    have hh := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    rw [hfirst] at hh
    exact mul_left_cancel hh

set_option maxHeartbeats 2600000 in
theorem sum_product_levels_le_divisors (A B J : Finset ℕ+) (f : ℕ+ → ℝ)
    (hmap : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ J) (hf : ∀ l ∈ J, 0 ≤ f l) :
    (∑ p ∈ A ×ˢ B, f (p.1 * p.2)) ≤ ∑ l ∈ J, ((l : ℕ).divisors.card : ℝ) * f l := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
  apply Finset.sum_le_sum
  intro l hl
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (product_level_fiber_card_le A B l)) (hf l hl)

end

end Erdos287.SpectralProbe.TwoExchange
end

-- Adapted from Erdos287.SpectralProbe.MixedHolomorphicColumns
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory HolomorphicSieve HolomorphicPoincare

open scoped ComplexConjugate

set_option maxHeartbeats 1000000 in
lemma factorial_finite_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (S : Finset ι) (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    (k.factorial : ℝ) * (∑ j ∈ S,
      ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) ≤
      400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let A := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let B := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let c : ℝ := k.factorial
  let x : ι → ℝ := fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖
  let y : ι → ℝ := fun j => ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hx : c * (∑ j ∈ S, x j ^ 2) ≤ 400 * A := by
    simpa only [A, mul_assoc] using fixed_holomorphic_large_sieve_factorial
      (NeZero.pos N) f hf S I a hP hn hnP
  have hy : c * (∑ j ∈ S, y j ^ 2) ≤ 400 * B := by
    simpa only [B, mul_assoc] using fixed_holomorphic_large_sieve_factorial
      (NeZero.pos N) g hg S J b hQ hm hmQ
  have hxy := Finset.sum_mul_sq_le_sq_mul_sq S x y
  have hs : (c * ∑ j ∈ S, x j * y j) ^ 2 ≤
      (400 * Real.sqrt A * Real.sqrt B) ^ 2 := by
    calc
      _ = c ^ 2 * (∑ j ∈ S, x j * y j) ^ 2 := by ring
      _ ≤ c ^ 2 * ((∑ j ∈ S, x j ^ 2) * (∑ j ∈ S, y j ^ 2)) :=
        mul_le_mul_of_nonneg_left hxy (sq_nonneg c)
      _ = (c * (∑ j ∈ S, x j ^ 2)) * (c * (∑ j ∈ S, y j ^ 2)) := by ring
      _ ≤ (400 * A) * (400 * B) := mul_le_mul hx hy
        (mul_nonneg hc (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  exact (sq_le_sq₀ (mul_nonneg hc (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (by positivity)).mp hs

set_option maxHeartbeats 1000000 in
lemma summable_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) := by
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply summable_of_sum_le (c := (400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2)) / k.factorial)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro S
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using factorial_finite_cross_columns f g hf hg S I J a b hP hQ hn hm hnP hmQ

set_option maxHeartbeats 1000000 in
lemma factorial_full_cross_columns {ι : Type*} {N k : ℕ} [NeZero N]
    (f g : ι → Forms N (k + 2))
    (hf : Orthonormal ℂ (fun j => peterssonVector (f j)))
    (hg : Orthonormal ℂ (fun j => peterssonVector (g j)))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    (k.factorial : ℝ) * (∑' j,
      ‖∑ n ∈ I, a n * normalizedCoefficient (f j) n‖ *
      ‖∑ m ∈ J, b m * normalizedCoefficient (g j) m‖) ≤
      400 * Real.sqrt ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro S
  rw [← Finset.mul_sum]
  exact factorial_finite_cross_columns f g hf hg S I J a b hP hQ hn hm hnP hmQ

set_option maxHeartbeats 1000000 in
lemma summable_norm_mixed_holomorphic_columns {u v k : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u)
    (B : NativeSpectralBasis (u * v) (k + 2))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun j : B.index => ‖(k.factorial : ℂ) *
      ((∑ n ∈ J, b n * spectralCoefficient (B.forms j) n) *
        conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))‖) := by
  have hs := summable_cross_columns B.forms (fun j => cuspTranslate w.inverse hu (B.forms j))
    B.orthonormal (orthonormal_cuspTranslate w.inverse hu B.forms B.orthonormal)
    J I b a hQ hP hm hn hmQ hnP
  simpa only [norm_mul, Complex.norm_natCast, Complex.norm_conj,
    spectralCoefficient_eq_normalizedCoefficient] using hs.mul_left (k.factorial : ℝ)

set_option maxHeartbeats 1000000 in
theorem norm_mixed_holomorphic_columns_le {u v k : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u)
    (B : NativeSpectralBasis (u * v) (k + 2))
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖∑' j : B.index, (k.factorial : ℂ) *
      ((∑ n ∈ J, b n * spectralCoefficient (B.forms j) n) *
        conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))‖ ≤
      400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  apply (norm_tsum_le_tsum_norm
    (summable_norm_mixed_holomorphic_columns w hu B I J a b hP hQ hn hm hnP hmQ)).trans
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_conj,
    spectralCoefficient_eq_normalizedCoefficient, tsum_mul_left]
  have hh := factorial_full_cross_columns B.forms (fun j => cuspTranslate w.inverse hu (B.forms j))
    B.orthonormal (orthonormal_cuspTranslate w.inverse hu B.forms B.orthonormal)
    J I b a hQ hP hm hn hmQ hnP
  convert hh using 1 <;> ring

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.SingleExchange.MatrixRestriction
section
namespace Erdos287.SpectralProbe.SingleExchange

noncomputable section

open MeasureTheory Set Filter SpectralResolution

open scoped Topology

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1600000 in
lemma matrixIntegral_indicator (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (s : Set (spectrum ℝ M)) (hs : MeasurableSet s) (f : C(spectrum ℝ M, ℂ)) (u v : H) :
    spectrumMatrixSpectralIntegral M hM (s.indicator f) u v =
      inner ℂ (spectralProjection M hM s hs u)
        (complexContinuousCalculus M hM f (spectralProjection M hM s hs v)) := by
  let P := spectralProjection M hM s hs
  have hre (w : H) : (∫ r, (f r).re ∂scalarMeasure M hM (P w)) =
      ∫ r, (s.indicator f r).re ∂scalarMeasure M hM w := by
    rw [scalarMeasure_spectralProjection, ← integral_indicator hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ s <;> simp [hr]
  have him (w : H) : (∫ r, (f r).im ∂scalarMeasure M hM (P w)) =
      ∫ r, (s.indicator f r).im ∂scalarMeasure M hM w := by
    rw [scalarMeasure_spectralProjection, ← integral_indicator hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr : r ∈ s <;> simp [hr]
  rw [complexContinuousCalculus_pairing_spectrum]
  change _ = spectrumMatrixSpectralIntegral M hM f (P u) (P v)
  simp only [spectrumMatrixSpectralIntegral, polarizedValue, ← P.map_add, ← P.map_sub,
    ← P.map_smul, hre, him]

set_option maxHeartbeats 1600000 in
lemma matrixIntegral_three_terms (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F G Q : spectrum ℝ M → ℂ) (u v : H)
    (hF : ∀ w ∈ polarizationVectors u v, Integrable F (scalarMeasure M hM w))
    (hG : ∀ w ∈ polarizationVectors u v, Integrable G (scalarMeasure M hM w))
    (hQ : ∀ w ∈ polarizationVectors u v, Integrable Q (scalarMeasure M hM w)) :
    spectrumMatrixSpectralIntegral M hM (fun r => F r + G r - Q r) u v =
      spectrumMatrixSpectralIntegral M hM F u v + spectrumMatrixSpectralIntegral M hM G u v -
        spectrumMatrixSpectralIntegral M hM Q u v := by
  have hre (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ r, (F r + G r - Q r).re ∂scalarMeasure M hM w) =
        (∫ r, (F r).re ∂scalarMeasure M hM w) + (∫ r, (G r).re ∂scalarMeasure M hM w) -
          (∫ r, (Q r).re ∂scalarMeasure M hM w) := by
    simp only [Complex.add_re, Complex.sub_re]
    have hFr : Integrable (fun r => (F r).re) (scalarMeasure M hM w) := by simpa using (hF w hw).re
    have hGr : Integrable (fun r => (G r).re) (scalarMeasure M hM w) := by simpa using (hG w hw).re
    have hQr : Integrable (fun r => (Q r).re) (scalarMeasure M hM w) := by simpa using (hQ w hw).re
    simpa only [Pi.add_apply] using (integral_sub (hFr.add hGr) hQr).trans
      (congrArg (fun x => x - ∫ r, (Q r).re ∂scalarMeasure M hM w) (integral_add hFr hGr))
  have him (w : H) (hw : w ∈ polarizationVectors u v) :
      (∫ r, (F r + G r - Q r).im ∂scalarMeasure M hM w) =
        (∫ r, (F r).im ∂scalarMeasure M hM w) + (∫ r, (G r).im ∂scalarMeasure M hM w) -
          (∫ r, (Q r).im ∂scalarMeasure M hM w) := by
    simp only [Complex.add_im, Complex.sub_im]
    have hFr : Integrable (fun r => (F r).im) (scalarMeasure M hM w) := by simpa using (hF w hw).im
    have hGr : Integrable (fun r => (G r).im) (scalarMeasure M hM w) := by simpa using (hG w hw).im
    have hQr : Integrable (fun r => (Q r).im) (scalarMeasure M hM w) := by simpa using (hQ w hw).im
    simpa only [Pi.add_apply] using (integral_sub (hFr.add hGr) hQr).trans
      (congrArg (fun x => x - ∫ r, (Q r).im ∂scalarMeasure M hM w) (integral_add hFr hGr))
  simp only [spectrumMatrixSpectralIntegral, polarizedValue,
    hre (u + v) (by simp [polarizationVectors]), him (u + v) (by simp [polarizationVectors]),
    hre (u - v) (by simp [polarizationVectors]), him (u - v) (by simp [polarizationVectors]),
    hre (u + Complex.I • v) (by simp [polarizationVectors]), him (u + Complex.I • v) (by simp [polarizationVectors]),
    hre (u - Complex.I • v) (by simp [polarizationVectors]), him (u - Complex.I • v) (by simp [polarizationVectors])]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
lemma integrable_indicator_continuous (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℂ)) (s : Set (spectrum ℝ M)) (hs : MeasurableSet s) (w : H) :
    Integrable (s.indicator f) (scalarMeasure M hM w) := by
  have hf : Integrable f (scalarMeasure M hM w) :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall f.norm_coe_le_norm)
  exact hf.indicator hs

end Generic

end

end Erdos287.SpectralProbe.SingleExchange
end

-- Adapted from Erdos287.SpectralProbe.Conjugation.Coefficients
section
namespace Erdos287.SpectralProbe.Conjugation

noncomputable section

open MeasureTheory MaassPoincare KuznetsovRadial

open MaassPoincare.Conjugation

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
lemma negate_nonzero (I : Finset ℤ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    ∀ n ∈ I.image (fun n => -n), n ≠ 0 := by
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  exact neg_ne_zero.mpr (hn0 m hm)

set_option maxHeartbeats 1600000 in
def negateIndexEquiv (I : Finset ℤ) : I ≃ I.image (fun n => -n) where
  toFun n := ⟨-n.val, Finset.mem_image.mpr ⟨n.val, n.property, rfl⟩⟩
  invFun n := ⟨-n.val, by
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp n.property
    rw [← he, neg_neg]
    exact hm⟩
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)

set_option maxHeartbeats 1600000 in
lemma bandCoefficientVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN T (I.image (fun n => -n)) (fun n => conj (a (-n)))
      (negate_nonzero I hn0) = conjugate (bandCoefficientVector hN T I a hn0) := by
  unfold bandCoefficientVector
  change (∑ n : I.image (fun n => -n), conj (a (-n.val)) •
      bandRadialCoefficient hN T n.val _) =
    antiunitary (∑ n : I, a n.val • bandRadialCoefficient hN T n.val _)
  rw [map_sum]
  symm
  apply Fintype.sum_equiv (negateIndexEquiv I)
  intro n
  change conjugate (a n.val • bandRadialCoefficient hN T n.val _) =
    conj (a (-(-n.val))) • bandRadialCoefficient hN T (-n.val) _
  rw [conjugate_smul, bandRadialCoefficient_conjugate hN T n.val (hn0 n.val n.property), neg_neg]

end

end Erdos287.SpectralProbe.Conjugation
end

-- Adapted from Erdos287.SpectralProbe.ExceptionalGrowth
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option maxHeartbeats 1600000 in
def exceptionalGrowthProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => Y ^ (2 * Real.sqrt (1 / 4 - r.val)),
    (Real.continuous_const_rpow hY.ne').comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)))⟩

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.ExceptionalBilinear
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
def exceptionalRootWeight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ Real.sqrt (1 / 4 - r.val), by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))⟩

set_option maxHeartbeats 1600000 in
lemma exceptionalRootWeight_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) (r : spectrum ℝ R) :
    exceptionalRootWeight R N P r ^ 2 = exceptionalWeightProfile R N P r := by
  change (max (1 : ℝ) ((N : ℝ) / P) ^ Real.sqrt (1 / 4 - r.val)) ^ 2 =
    max (1 : ℝ) ((N : ℝ) / P) ^ (2 * Real.sqrt (1 / 4 - r.val))
  rw [← Real.rpow_mul_natCast (le_trans zero_le_one (le_max_left _ _))]
  congr 1
  push_cast
  ring

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.RegularBilinear
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
def regularCoefficientVector {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  subbandCoefficientVector hN U (Icc (1 / 4) U) measurableSet_Icc I a hn0

set_option maxHeartbeats 1600000 in
lemma regularCoefficientVector_band {N : ℕ} (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc (regularCoefficientVector hN U I a hn0) =
      regularCoefficientVector hN U I a hn0 :=
  surfaceSubband_fixed_band hN U (Icc (1 / 4) U) measurableSet_Icc
    (fun r hr => ⟨by linarith [hr.1], hr.2⟩) _

set_option maxHeartbeats 1600000 in
theorem continuous_integrable_scalar_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : E →L[ℂ] E) (hM : IsSelfAdjoint M) (v : E) (F : C(spectrum ℝ M, ℝ)) :
    Integrable (fun r => F r) (scalarMeasure M hM v) :=
  ((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num)

set_option maxHeartbeats 1600000 in
theorem regular_profile_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (regularCoefficientVector hN U I a hn0)) ≤
        C * Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  letI : CompactSpace (spectrum ℝ M) :=
    (fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (B : E →L[ℂ] E) => (inferInstance : CompactSpace (spectrum ℝ B))) _ M
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := regularCoefficientVector hN U I a hn0
  letI : IsFiniteMeasure (scalarMeasure M hM v) := scalarMeasure_isFiniteMeasure M hM v
  let D : C(spectrum ℝ M, ℝ) := ⟨fun r => decayingRegularSurfaceWeight r.val,
    decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val⟩
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => ‖f r‖, f.continuous.norm⟩
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v (regularCoefficientVector_band hN U I a hn0)
    (Icc (1 / 4) U) measurableSet_Icc (surfaceSpectralProjection_idempotent hN _ _ _)
  have hdom : (∫ r, ‖f r‖ ∂scalarMeasure M hM v) ≤ C * ∫ r, D r ∂scalarMeasure M hM v := by
    erw [← integral_const_mul]
    apply integral_mono_ae
      (continuous_integrable_scalar_local M hM v F)
      ((continuous_integrable_scalar_local M hM v D).const_mul C)
    filter_upwards [hmem] with r hr
    exact hpoint r hr
  have hD : (∫ r, D r ∂scalarMeasure M hM v) ≤ Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have he : (∫ r, D r ∂scalarMeasure M hM v) =
        ∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂surfaceSpectralMeasure hN
          (bandCoefficientVector hN U I (fun n => conj (a n)) hn0) :=
      integral_band_scalarMeasure_projection hN U hM (Icc (1 / 4) U) measurableSet_Icc
        (fun r hr => ⟨by linarith [hr.1], hr.2⟩) _ decayingRegularSurfaceWeight
          decayingRegularSurfaceWeight_continuous.stronglyMeasurable
    rw [he]
    exact fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP
  apply hdom.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hD hC

set_option maxHeartbeats 1600000 in
theorem regular_bilinear_spectral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ Icc (1 / 4) U →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    ‖inner ℂ (regularCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) f
        (regularCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (C * Real.exp 301000) ^ 2 * ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := regular_profile_integral_bound hN U I a hP hn0 hnP f hC hpoint
  have hb := regular_profile_integral_bound hN U J b hQ hm0 hmQ f hC hpoint
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg (f r))) (by positivity)
  have hcs := complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (regularCoefficientVector hN U I a hn0) (regularCoefficientVector hN U J b hm0)
  apply hcs.trans
  convert hmul using 1; ring

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.ExceptionalRealMean
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option maxHeartbeats 1600000 in
def spectralLevelWindow (L : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊2 * L⌋₊).filter (fun N => L < (N : ℝ))

set_option maxHeartbeats 1600000 in
lemma spectralLevelWindow_pos {L : ℝ} {N : ℕ} (hN : N ∈ spectralLevelWindow L) : 0 < N :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.SameSignRegularBound
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

set_option maxHeartbeats 1600000 in
theorem same_sign_regular_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (I J : Finset ℤ) (a b : ℤ → ℂ)
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (regularCoefficientVector hN U I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (sameSignRegularProfile hN U g hY) (regularCoefficientVector hN U J b hm0))‖ ^ 2 ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  apply regular_bilinear_spectral_bound hN U I J a b hP hQ hn0 hm0 hnP hmQ
    (sameSignRegularProfile hN U g hY) (diRegularBudget_nonneg g hY)
  intro r _
  exact sameSignRegularProfile_upper hN U g hY r

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.MellinTwist
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

set_option maxHeartbeats 2600000 in
def spectralTwist (a : ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  a n * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n.natAbs : ℝ) : ℂ))

set_option maxHeartbeats 2600000 in
lemma spectralTwist_norm (a : ℤ → ℂ) (t : ℝ) (n : ℤ) : ‖spectralTwist a t n‖ = ‖a n‖ := by
  rw [spectralTwist, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_sub, one_mul, neg_zero,
    Real.exp_zero, mul_one]

set_option maxHeartbeats 2600000 in
lemma spectralTwist_mass (I : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    (∑ n ∈ I, ‖spectralTwist a t n‖ ^ 2) = ∑ n ∈ I, ‖a n‖ ^ 2 := by simp only [spectralTwist_norm]

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.ExceptionalNorm
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

open scoped Topology

set_option maxHeartbeats 900000 in
def exceptionalHalfGrowthProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ M, ℝ) :=
  ⟨fun r => Y ^ Real.sqrt (1 / 4 - r.val),
    (Real.continuous_const_rpow hY.ne').comp
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))⟩

set_option maxHeartbeats 900000 in
lemma exceptionalHalfGrowthProfile_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (Y : ℝ) (hY : 0 < Y) (r : spectrum ℝ M) :
    exceptionalHalfGrowthProfile M Y hY r ^ 2 = Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  change (Y ^ Real.sqrt (1 / 4 - r.val)) ^ 2 = _
  rw [← Real.rpow_mul_natCast hY.le]
  congr 1
  push_cast
  ring

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.CoefficientFilters
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

set_option maxHeartbeats 900000 in
def bandCoefficientAt {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) : Lp ℂ 2 (quotientArea N) :=
  if hn : n ≠ 0 then bandRadialCoefficient hN U n hn else 0

set_option maxHeartbeats 900000 in
lemma bandCoefficientVector_eq_sum {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    bandCoefficientVector hN U I a hn0 = ∑ n ∈ I, a n • bandCoefficientAt hN U n := by
  classical
  unfold bandCoefficientVector
  calc
    _ = ∑ n : I, a n • bandCoefficientAt hN U n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [bandCoefficientAt, dif_pos (hn0 n n.property)]
    _ = _ := by rw [Finset.sum_coe_sort I (fun n => a n • bandCoefficientAt hN U n)]

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.LevelMellinSum
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter BesselTransform

open scoped Topology

set_option maxHeartbeats 2600000 in
def positiveKloostermanCoefficient (q : ℕ+) (n m : ℤ) : ℂ := by
  letI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  exact star (Kloosterman.sum (q : ℕ) (n : ZMod (q : ℕ)) (m : ZMod (q : ℕ))) / ((q : ℕ) : ℂ)

set_option maxHeartbeats 2600000 in
def levelKloostermanCoefficient (l c : ℕ+) (n m : ℤ) : ℂ :=
  positiveKloostermanCoefficient (l * c) n m

set_option maxHeartbeats 2600000 in
theorem levelKloostermanCoefficient_comm (l c : ℕ+) (n m : ℤ) :
    levelKloostermanCoefficient l c n m = levelKloostermanCoefficient c l n m := by
  exact congrArg (fun q : ℕ+ ↦ positiveKloostermanCoefficient q n m) (mul_comm l c)

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.LevelModuli
section
namespace Erdos287.SpectralProbe

noncomputable section

open MaassPoincare KuznetsovRadial

set_option maxHeartbeats 2600000 in
def levelModulusEquiv (c : ℕ+) : ℕ+ ≃ Modulus (c : ℕ) where
  toFun l := ⟨(l : ℕ) * (c : ℕ), Nat.mul_pos l.pos c.pos, dvd_mul_left _ _⟩
  invFun q := ⟨q.val / (c : ℕ), Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) c.pos⟩
  left_inv l := by apply Subtype.ext; exact Nat.mul_div_cancel _ c.pos
  right_inv q := by apply Subtype.ext; exact Nat.div_mul_cancel q.property.2

set_option maxHeartbeats 2600000 in
theorem levelModulusEquiv_val (c l : ℕ+) :
    ((levelModulusEquiv c) l).val = (l : ℕ) * (c : ℕ) := rfl

set_option maxHeartbeats 2600000 in
theorem levelModulusEquiv_physicalArgument (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m) :
    ordinaryPhysicalArgument n m ((levelModulusEquiv c) l) =
      4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)) := by
  have hnA : (n.natAbs : ℝ) = (n : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hn.le]
  have hmA : (m.natAbs : ℝ) = (m : ℝ) := by rw [Nat.cast_natAbs, abs_of_nonneg hm.le]
  simp only [ordinaryPhysicalArgument, levelModulusEquiv_val, hnA, hmA, Nat.cast_mul]

set_option maxHeartbeats 2600000 in
def levelOrdinaryGeometricTerm {N : ℕ} (q : Modulus N) (n m : ℤ) (φ : ℝ → ℂ) : ℂ :=
  star (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
    ((1 / (q.val : ℝ) : ℝ) • φ (ordinaryPhysicalArgument n m q))

set_option maxHeartbeats 2600000 in
theorem levelModulusEquiv_geometricTerm (c l : ℕ+) {n m : ℤ} (hn : 0 < n) (hm : 0 < m)
    (φ : ℝ → ℂ) :
    levelKloostermanCoefficient l c n m *
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ))) =
      levelOrdinaryGeometricTerm ((levelModulusEquiv c) l) n m φ := by
  unfold levelOrdinaryGeometricTerm
  rw [levelModulusEquiv_physicalArgument c l hn hm]
  change (star (Kloosterman.sum ((levelModulusEquiv c) l).val _ _) /
    (((levelModulusEquiv c) l).val : ℂ)) * _ = _
  rw [Complex.real_smul]
  push_cast
  ring!

set_option maxHeartbeats 2600000 in
def physicalLevelMultipliers (c : ℕ+) {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    {d : ℝ} (hd : 0 < d) : Finset ℕ+ :=
  (ordinaryPhysicalModuli (c : ℕ) hn hm hd).map (levelModulusEquiv c).symm.toEmbedding

set_option maxHeartbeats 2600000 in
theorem ordinaryPhysicalGeometricSum_eq_multipliers (c : ℕ+) {n m : ℤ}
    (hn : 0 < n) (hm : 0 < m) {d : ℝ} (hd : 0 < d) (φ : ℝ → ℂ) :
    (∑ l ∈ physicalLevelMultipliers c hn.ne' hm.ne' hd,
      levelKloostermanCoefficient l c n m *
        φ (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((l : ℝ) * (c : ℝ)))) =
      ordinaryPhysicalGeometricSum (c : ℕ) hn.ne' hm.ne' hd φ := by
  classical
  rw [physicalLevelMultipliers, Finset.sum_map]
  unfold ordinaryPhysicalGeometricSum
  apply Finset.sum_congr rfl
  intro q hq
  change levelKloostermanCoefficient ((levelModulusEquiv c).symm q) c n m * _ =
    levelOrdinaryGeometricTerm q n m φ
  have he := levelModulusEquiv_geometricTerm c ((levelModulusEquiv c).symm q) hn hm φ
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using he

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.SourceWindowMean
section
namespace Erdos287.SpectralProbe

noncomputable section

open Finset Set

set_option maxHeartbeats 2600000 in
def positiveSpectralWindowEmbedding (C : ℝ) : (spectralLevelWindow C) ↪ ℕ+ where
  toFun v := ⟨v.val, spectralLevelWindow_pos v.property⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun n : ℕ+ ↦ (n : ℕ)) h

set_option maxHeartbeats 2600000 in
def positiveSpectralWindow (C : ℝ) : Finset ℕ+ :=
  (spectralLevelWindow C).attach.map (positiveSpectralWindowEmbedding C)

set_option maxHeartbeats 2600000 in
theorem mem_positiveSpectralWindow (C : ℝ) (c : ℕ+) :
    c ∈ positiveSpectralWindow C ↔ (c : ℕ) ∈ spectralLevelWindow C := by
  classical
  constructor
  · intro hc
    obtain ⟨v, hv, he⟩ := mem_map.mp hc
    have hh := congrArg (fun n : ℕ+ ↦ (n : ℕ)) he
    change v.val = (c : ℕ) at hh
    exact hh ▸ v.property
  · intro hc
    apply mem_map.mpr
    refine ⟨⟨(c : ℕ), hc⟩, by simp, ?_⟩
    apply Subtype.ext
    rfl

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.TwoExchange.ProductWindows
section
namespace Erdos287.SpectralProbe.TwoExchange

noncomputable section

set_option maxHeartbeats 2600000 in
lemma mem_positiveSpectralWindow_real (C : ℝ) (l : ℕ+) :
    l ∈ positiveSpectralWindow C ↔ C < (l : ℝ) ∧ (l : ℝ) ≤ 2 * C := by
  rw [mem_positiveSpectralWindow, spectralLevelWindow, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff' l.pos.ne']
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨l.pos, h.2⟩, h.1⟩⟩

end

end Erdos287.SpectralProbe.TwoExchange
end

-- Adapted from Erdos287.SpectralProbe.MixedHolomorphicMatrixBound
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial BesselTransform HolomorphicPoincare HolomorphicSieve DoubleHeight

open scoped ComplexConjugate

set_option maxHeartbeats 1400000 in
def mixedNeumannColumnTerm {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  neumannPeterssonWeight g k *
    ∑' j : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        ((∑ n ∈ J, b n * spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j) n) *
          conj (∑ m ∈ I, a m * spectralCoefficient (cuspTranslate w.inverse hu
            ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))

set_option maxHeartbeats 1400000 in
def mixedNeumannColumnPairing {u v : ℕ} [NeZero (u * v)] (w : CuspNormalizer.Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, mixedNeumannColumnTerm w hu g I J a b k

set_option maxHeartbeats 1400000 in
lemma norm_mixedNeumannColumnTerm_le {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) (k : ℕ) :
    ‖mixedNeumannColumnTerm w hu g I J a b k‖ ≤ ‖neumannPeterssonWeight g k‖ *
      (400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2)) := by
  unfold mixedNeumannColumnTerm
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  exact norm_mixed_holomorphic_columns_le w hu (nAtiveSpectralBasis (u * v) (2 * k + 2))
    I J a b hP hQ hn hm hnP hmQ

set_option maxHeartbeats 1400000 in
lemma summable_norm_mixedNeumannColumnTerm {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    Summable (fun k : ℕ => ‖mixedNeumannColumnTerm w hu g I J a b k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_mixedNeumannColumnTerm_le w hu g I J a b hP hQ hn hm hnP hmQ)
    ((summable_norm_neumannPeterssonWeight g).mul_right _)

set_option maxHeartbeats 1400000 in
theorem mixedNeumannColumnPairing_bound {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖mixedNeumannColumnPairing w hu g I J a b‖ ≤
      400 * derivativeBudget g * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  let C := 400 * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs := summable_norm_mixedNeumannColumnTerm w hu g I J a b hP hQ hn hm hnP hmQ
  calc
    _ ≤ ∑' k : ℕ, ‖mixedNeumannColumnTerm w hu g I J a b k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖neumannPeterssonWeight g k‖ * C := hs.tsum_le_tsum
      (norm_mixedNeumannColumnTerm_le w hu g I J a b hP hQ hn hm hnP hmQ)
      ((summable_norm_neumannPeterssonWeight g).mul_right C)
    _ = (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) * C := tsum_mul_right
    _ ≤ derivativeBudget g * C := mul_le_mul_of_nonneg_right (tsum_norm_neumannPeterssonWeight_le g) hC
    _ = _ := by dsimp [C]; ring

set_option maxHeartbeats 1400000 in
lemma summable_mixed_basis_pair {u v k n m : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) (B : NativeSpectralBasis (u * v) (k + 2))
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun j : B.index => (k.factorial : ℂ) *
      (spectralCoefficient (B.forms j) n * conj (spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m))) := by
  have hP : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := summable_norm_mixed_holomorphic_columns w hu B {m} {n} (fun _ => 1) (fun _ => 1) hP hQ
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hm)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hn)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
  simpa only [Finset.sum_singleton, one_mul] using hs.of_norm

set_option maxHeartbeats 1400000 in
lemma summable_mixedNeumannSpectralTerm {u v n m : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun k : ℕ => neumannPeterssonWeight g k *
      ∑' j : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
        ((2 * (k + 1) - 2).factorial : ℂ) *
          (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j) n *
            conj (spectralCoefficient (cuspTranslate w.inverse hu
              ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))) := by
  have hP : (0 : ℝ) < m := by exact_mod_cast hm
  have hQ : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := summable_norm_mixedNeumannColumnTerm w hu g {m} {n} (fun _ => 1) (fun _ => 1) hP hQ
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hm)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; exact hn)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
    (by intro r hr; rcases Finset.mem_singleton.mp hr with rfl; linarith)
  have hc := hs.of_norm
  change Summable (fun k : ℕ => mixedNeumannColumnTerm w hu g {m} {n} (fun _ => 1) (fun _ => 1) k) at hc
  simpa only [mixedNeumannColumnTerm, Finset.sum_singleton, one_mul] using hc

set_option maxHeartbeats 1400000 in
lemma mixedNeumannColumnTerm_eq_matrix {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m) (k : ℕ) :
    mixedNeumannColumnTerm w hu g I J a b k =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * (neumannPeterssonWeight g k *
        ∑' j : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
          ((2 * (k + 1) - 2).factorial : ℂ) *
            (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j) n *
              conj (spectralCoefficient (cuspTranslate w.inverse hu
                ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms j)) m))) := by
  classical
  let B := nAtiveSpectralBasis (u * v) (2 * (k + 1))
  let f : ℂ := (2 * (k + 1) - 2).factorial
  let ρ : B.index → ℕ → ℂ := fun j n => spectralCoefficient (B.forms j) n
  let σ : B.index → ℕ → ℂ := fun j m => spectralCoefficient (cuspTranslate w.inverse hu (B.forms j)) m
  have hs (n : ℕ) (hnJ : n ∈ J) (m : ℕ) (hmI : m ∈ I) :
      Summable (fun j : B.index => f * (ρ j n * conj (σ j m))) := by
    dsimp only [B, f, ρ, σ]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    exact summable_mixed_basis_pair w hu (nAtiveSpectralBasis (u * v) (2 * k + 2)) (hm n hnJ) (hn m hmI)
  have hexp (j : B.index) : f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m)) =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * (f * (ρ j n * conj (σ j m))) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hmI
    apply Finset.sum_congr rfl
    intro n hnJ
    simp only [starRingEnd_apply]
    ring
  have hi : (∑' j : B.index, f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m))) =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * ∑' j : B.index, f * (ρ j n * conj (σ j m)) := by
    calc
      _ = ∑' j : B.index, ∑ m ∈ I, ∑ n ∈ J,
          (star (a m) * b n) * (f * (ρ j n * conj (σ j m))) := tsum_congr hexp
      _ = _ := by
        rw [Summable.tsum_finsetSum (s := I) (fun m hmI =>
          summable_sum (fun n hnJ => (hs n hnJ m hmI).mul_left _))]
        apply Finset.sum_congr rfl
        intro m hmI
        rw [Summable.tsum_finsetSum (s := J) (fun n hnJ => (hs n hnJ m hmI).mul_left _)]
        simp only [tsum_mul_left]
  unfold mixedNeumannColumnTerm
  change neumannPeterssonWeight g k *
    (∑' j : B.index, f * ((∑ n ∈ J, b n * ρ j n) * conj (∑ m ∈ I, a m * σ j m))) = _
  rw [hi]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hmI
  apply Finset.sum_congr rfl
  intro n hnJ
  dsimp only [B, f, ρ, σ]
  ring

set_option maxHeartbeats 1400000 in
theorem mixedNeumannColumnPairing_eq_matrix {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m) :
    mixedNeumannColumnPairing w hu g I J a b =
      ∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m := by
  unfold mixedNeumannColumnPairing mixedNeumannHolomorphicSpectrum
  simp_rw [mixedNeumannColumnTerm_eq_matrix w hu g I J a b hn hm]
  rw [Summable.tsum_finsetSum (s := I) (fun m hmI => summable_sum (fun n hnJ =>
    (summable_mixedNeumannSpectralTerm w hu g (hm n hnJ) (hn m hmI)).mul_left _))]
  apply Finset.sum_congr rfl
  intro m hmI
  rw [Summable.tsum_finsetSum (s := J) (fun n hnJ =>
    (summable_mixedNeumannSpectralTerm w hu g (hm n hnJ) (hn m hmI)).mul_left _)]
  simp only [tsum_mul_left]

set_option maxHeartbeats 1400000 in
theorem mixedNeumannHolomorphicSpectrum_bilinear_bound {u v : ℕ} [NeZero (u * v)]
    (w : CuspNormalizer.Data u v) (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (I J : Finset ℕ) (a b : ℕ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn : ∀ n ∈ I, 0 < n) (hm : ∀ m ∈ J, 0 < m)
    (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m : ℝ) ≤ 2 * Q) :
    ‖∑ m ∈ I, ∑ n ∈ J, (star (a m) * b n) * mixedNeumannHolomorphicSpectrum w hu g n m‖ ≤
      400 * derivativeBudget g * Real.sqrt ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt ((1 + Q / (u * v : ℕ)) * ∑ n ∈ J, ‖b n‖ ^ 2) := by
  rw [← mixedNeumannColumnPairing_eq_matrix w hu g I J a b hn hm]
  exact mixedNeumannColumnPairing_bound w hu g I J a b hP hQ hn hm hnP hmQ

end

end Erdos287.SpectralProbe
end

-- Adapted from Erdos287.SpectralProbe.ExchangeBudget.Measurable
section
namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 1800000 in
def regularPairing {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ :=
  inner ℂ (regularCoefficientVector hN U I a hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (sameSignRegularProfile hN U g hY) (regularCoefficientVector hN U I b hn0))

set_option maxHeartbeats 1800000 in
def holomorphicPairing {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℤ) (a b : ℤ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, (b n * conj (a m)) * neumannHolomorphicSpectrum g N n.natAbs m.natAbs

end

end Erdos287.SpectralProbe.ExchangeBudget
end

-- Adapted from Erdos287.SpectralProbe.ExchangeBudget.Pointwise
section
namespace Erdos287.SpectralProbe.ExchangeBudget

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

open scoped ComplexConjugate

set_option maxHeartbeats 1600000 in
def coefficientMass (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

set_option maxHeartbeats 1600000 in
lemma coefficientMass_nonneg (I : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ coefficientMass I a := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

set_option maxHeartbeats 1600000 in
lemma coefficientMass_twist (I : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    coefficientMass I (spectralTwist a t) = coefficientMass I a := spectralTwist_mass I a t

set_option maxHeartbeats 1600000 in
lemma coefficientMass_conj (I : Finset ℤ) (a : ℤ → ℂ) :
    coefficientMass I (fun n => conj (a n)) = coefficientMass I a := by
  simp only [coefficientMass, Complex.norm_conj]

set_option maxHeartbeats 1600000 in
lemma norm_regularPairing_le {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) {N : ℕ}
    (hN : 0 < N) (U : ℝ) (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖regularPairing g hY hN U I a b hn0‖ ≤
      Real.exp 301200 * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + P / N) * A := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := derivativeBudget_nonneg g
  have hlog : 0 ≤ 1 + Real.log (2 * Y) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    linarith
  have hs := same_sign_regular_bilinear_bound hN U g hY I I a b hP hP hn0 hn0 hnP hnP
  change ‖regularPairing g hY hN U I a b hn0‖ ^ 2 ≤ _ at hs
  change _ ≤ _ ^ 2 * ((1 + P / N) * coefficientMass I a) *
    ((1 + P / N) * coefficientMass I b) at hs
  rw [ha, hb] at hs
  have he : Real.exp 301200 = Real.exp 200 * Real.exp 301000 := by
    rw [← Real.exp_add]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  convert hs using 1
  rw [he]
  ring

set_option maxHeartbeats 1600000 in
lemma natAbs_cast_of_pos {n : ℤ} (hn : 0 < n) : (n.natAbs : ℤ) = n := by
  rw [Int.natCast_natAbs, abs_of_pos hn]

set_option maxHeartbeats 1600000 in
lemma sum_natAbs_image (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (F : ℕ → ℂ) :
    (∑ n ∈ I.image Int.natAbs, F n) = ∑ n ∈ I, F n.natAbs := by
  classical
  apply Finset.sum_image
  intro n hnI m hmI hnm
  calc
    n = (n.natAbs : ℤ) := (natAbs_cast_of_pos (hn n hnI)).symm
    _ = (m.natAbs : ℤ) := congrArg Nat.cast hnm
    _ = m := natAbs_cast_of_pos (hn m hmI)

set_option maxHeartbeats 1600000 in
lemma sum_natAbs_image_real (I : Finset ℤ) (hn : ∀ n ∈ I, 0 < n) (F : ℕ → ℝ) :
    (∑ n ∈ I.image Int.natAbs, F n) = ∑ n ∈ I, F n.natAbs := by
  classical
  apply Finset.sum_image
  intro n hnI m hmI hnm
  calc
    n = (n.natAbs : ℤ) := (natAbs_cast_of_pos (hn n hnI)).symm
    _ = (m.natAbs : ℤ) := congrArg Nat.cast hnm
    _ = m := natAbs_cast_of_pos (hn m hmI)

set_option maxHeartbeats 1600000 in
lemma norm_holomorphicPairing_le {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℤ) (a b : ℤ → ℂ) {P A : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hA : 0 ≤ A) (ha : coefficientMass I a = A) (hb : coefficientMass I b = A) :
    ‖holomorphicPairing g N I a b‖ ≤ 400 * derivativeBudget g * (1 + P / N) * A := by
  classical
  let J := I.image Int.natAbs
  have hJ (n : ℕ) (hnJ : n ∈ J) : ∃ m ∈ I, m.natAbs = n := Finset.mem_image.mp hnJ
  have hJn : ∀ n ∈ J, 0 < n := by
    intro n hnJ
    obtain ⟨m, hm, rfl⟩ := hJ n hnJ
    exact Int.natAbs_pos.mpr (hn m hm).ne'
  have hJP : ∀ n ∈ J, (n : ℝ) ≤ 2 * P := by
    intro n hnJ
    obtain ⟨m, hm, rfl⟩ := hJ n hnJ
    exact hnP m hm
  have he : holomorphicPairing g N I a b =
      ∑ n ∈ J, ∑ m ∈ J, (b (n : ℤ) * conj (a (m : ℤ))) * neumannHolomorphicSpectrum g N n m := by
    dsimp only [J, holomorphicPairing]
    simp_rw [sum_natAbs_image I hn]
    apply Finset.sum_congr rfl
    intro n hnI
    apply Finset.sum_congr rfl
    intro m hmI
    rw [natAbs_cast_of_pos (hn n hnI), natAbs_cast_of_pos (hn m hmI)]
  have hm (c : ℤ → ℂ) : (∑ n ∈ J, ‖c (n : ℤ)‖ ^ 2) = coefficientMass I c := by
    rw [sum_natAbs_image_real I hn]
    apply Finset.sum_congr rfl
    intro n hnI
    rw [natAbs_cast_of_pos (hn n hnI)]
  rw [he]
  have hs := neumannHolomorphicSpectrum_bilinear_bound (N := N) g J
    (fun n => b (n : ℤ)) (fun n => a (n : ℤ)) hP hJn hJP
  rw [hm b, hm a, hb, ha] at hs
  convert hs using 1
  rw [mul_assoc (400 * derivativeBudget g * (1 + P / N)), Real.mul_self_sqrt hA]

end

end Erdos287.SpectralProbe.ExchangeBudget
end

-- Adapted from Erdos287.SpectralProbe.ExchangeBudget.Signed
section
namespace Erdos287.SpectralProbe.ExchangeBudget.Signed

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution BesselTransform

open scoped Topology ComplexConjugate

set_option maxHeartbeats 2000000 in
def spectralError {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) (N : ℕ+) (U : ℝ)
    (I : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : ℂ := by
  letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  exact regularPairing g hY N.pos U I (fun n => conj (a n)) (fun n => conj (b n)) hn0 -
    holomorphicPairing g (N : ℕ) I a b

end

end Erdos287.SpectralProbe.ExchangeBudget.Signed
end
