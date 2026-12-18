import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterAbsoluteRightBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterZeroMultiplicity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterGammaGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped Classical

theorem characterGamma_growth_bounds : ∃ C : ℝ, 0 < C ∧
    (∀ (χ : PrimitiveComplexCharacter) (s : ℂ), (1 / 2 : ℝ) ≤ s.re → s.re ≤ 7 / 4 →
      ‖DirichletCharacter.gammaFactor χ.character s‖ ≤ C) ∧
    (∀ (χ : PrimitiveComplexCharacter) (s : ℂ), -(3 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 →
      ‖χ.gammaInverse s‖ ≤ C * Real.exp (Real.pi * |s.im|)) := by
  obtain ⟨C, hC, hp, hi⟩ := gammaReal_growth_bounds
  refine ⟨C, hC, ?_, ?_⟩
  · intro χ s hs hs'
    by_cases hc : χ.character.Even
    · simpa only [DirichletCharacter.gammaFactor, hc, ↓reduceIte] using hp s hs (by linarith)
    · simpa only [DirichletCharacter.gammaFactor, hc, ↓reduceIte] using
        hp (s + 1) (by simp; linarith) (by simp; linarith)
  · intro χ s hs hs'
    by_cases hc : χ.character.Even
    · simpa only [PrimitiveComplexCharacter.gammaInverse, DirichletCharacter.gammaFactor, hc, ↓reduceIte]
        using hi s hs (by linarith)
    · simpa only [PrimitiveComplexCharacter.gammaInverse, DirichletCharacter.gammaFactor, hc, ↓reduceIte,
        (add_im), one_im, add_zero] using hi (s + 1) (by simp; linarith) (by simp; linarith)

theorem PrimitiveComplexCharacter.L_reflection_product (χ : PrimitiveComplexCharacter)
    (s : ℂ) (hs : s.re < 1) :
    χ.L s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
      @DirichletCharacter.rootNumber χ.modulus ⟨χ.positive.ne'⟩ χ.character *
      χ.inverse.L (1 - s) * DirichletCharacter.gammaFactor χ.inverse.character (1 - s) *
      χ.gammaInverse s := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hpos : 0 < (1 - s).re := by simp; linarith
  have hgne : DirichletCharacter.gammaFactor χ.inverse.character (1 - s) ≠ 0 := by
    intro hz
    have hh := χ.inverse.gammaInverse_ne_zero _ hpos
    apply hh
    change (DirichletCharacter.gammaFactor χ.inverse.character (1 - s))⁻¹ = 0
    rw [hz, inv_zero]
  have hLi := congrFun χ.inverse.L_eq_completed_mul_all (1 - s)
  change χ.inverse.L (1 - s) = χ.inverse.completed (1 - s) /
    DirichletCharacter.gammaFactor χ.inverse.character (1 - s) at hLi
  have hCi := (eq_div_iff hgne).mp hLi
  have hfun := χ.primitive.completedLFunction_one_sub (1 - s)
  have harg : 1 - (1 - s) = s := by ring
  have hexp : (1 - s) - 1 / 2 = 1 / 2 - s := by ring
  rw [harg, hexp] at hfun
  have hL := congrFun χ.L_eq_completed_mul_all s
  change χ.L s = χ.completed s * χ.gammaInverse s at hL
  rw [hL]
  change χ.completed s = (χ.modulus : ℂ) ^ (1 / 2 - s) *
    DirichletCharacter.rootNumber χ.character * χ.inverse.completed (1 - s) at hfun
  rw [hfun, ← hCi]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterGammaFactorialGrowth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (s : ℂ), (1 / 2 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 2 →
      ‖Complex.Gammaℝ s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gamma_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro N s hs hs'
  have hg := hbound N (s / 2) (by simp; linarith) (by simp; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hp : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
    simp
    linarith
  rw [Complex.Gammaℝ_def, norm_mul]
  exact (mul_le_mul hp hg (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem characterGamma_factorial_growth : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (N : ℕ) (s : ℂ),
      (1 / 2 : ℝ) ≤ s.re → s.re ≤ (N : ℝ) + 1 →
      ‖DirichletCharacter.gammaFactor χ.character s‖ ≤ C + ((N + 1).factorial : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := gammaReal_factorial_growth
  refine ⟨C, hC, ?_⟩
  intro χ N s hs hs'
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact hbound N s hs (by linarith)
  · exact hbound N (s + 1) (by simp; linarith) (by simp; linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothLeftContourWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter
open scoped Topology

noncomputable def leftContourLine (t : ℝ) : ℂ := -(1 / 2) + (t : ℂ) * I

@[simp] theorem leftContourLine_re (t : ℝ) : (leftContourLine t).re = -(1 / 2 : ℝ) := by
  simp [leftContourLine]

@[simp] theorem leftContourLine_im (t : ℝ) : (leftContourLine t).im = t := by
  simp [leftContourLine]

 theorem leftContourLine_continuous : Continuous leftContourLine := by
  unfold leftContourLine
  fun_prop

noncomputable def leftContourIntegrand (χ : PrimitiveComplexCharacter) (X t : ℝ) : ℂ :=
  (-deriv χ.L (leftContourLine t) / χ.L (leftContourLine t)) *
    smoothContourWeight X (leftContourLine t)

noncomputable def leftContourMajorant (t : ℝ) : ℝ := (1 + |t|) ^ (-(7 : ℝ))

theorem leftContourMajorant_nonneg (t : ℝ) : 0 ≤ leftContourMajorant t := Real.rpow_nonneg (by positivity) _

theorem leftContourMajorant_integrable : Integrable leftContourMajorant := by
  have hp : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(7 : ℝ))) :=
    integrable_one_add_norm (μ := volume) (E := ℝ)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 7)
  change Integrable (fun t : ℝ => (1 + |t|) ^ (-(7 : ℝ)))
  simpa only [Real.norm_eq_abs] using hp

theorem leftContourWeight_norm (X t : ℝ) (hX : 0 < X) :
    ‖smoothContourWeight X (leftContourLine t)‖ =
      ‖primeMeanMellin (leftContourLine t)‖ / Real.sqrt X := by
  rw [smoothContourWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    leftContourLine_re, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  ring

theorem leftContourIntegrand_continuous (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) : Continuous (leftContourIntegrand χ X) := by
  have hcL : Continuous χ.L := continuous_iff_continuousAt.mpr (fun z => (χ.L_analytic z).continuousAt)
  have hcd : Continuous (deriv χ.L) := continuous_iff_continuousAt.mpr (fun z => (χ.L_analytic z).deriv.continuousAt)
  have hn (t : ℝ) : χ.L (leftContourLine t) ≠ 0 := by
    apply χ.L_ne_zero_left_ne_origin _ (by simp) (by simp)
    intro he
    have hh := congrArg Complex.re he
    norm_num at hh
  exact ((hcd.comp leftContourLine_continuous).neg.div (hcL.comp leftContourLine_continuous) hn).mul
    ((smoothContourWeight_differentiable X hX).continuous.comp leftContourLine_continuous)

theorem leftContourIntegrand_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X : ℝ), 0 < X → ∀ t : ℝ,
      ‖leftContourIntegrand χ X t‖ ≤
        (C * (1 + Real.log (χ.modulus : ℝ)) / Real.sqrt X) * leftContourMajorant t := by
  obtain ⟨A, hA, hbound⟩ := character_logDeriv_left_bound
  obtain ⟨M, hM, hmellin⟩ := primeMeanMellin_decay
  refine ⟨A * M, mul_pos hA hM, ?_⟩
  intro χ X hX t
  have hq : 0 ≤ Real.log (χ.modulus : ℝ) := Real.log_nonneg (by exact_mod_cast χ.positive)
  have hl := hbound χ (leftContourLine t) (by simp)
  have hm := hmellin (leftContourLine t) (by norm_num) (by norm_num)
  simp only [leftContourLine_im] at hl hm
  have hscalar : 1 + Real.log (χ.modulus : ℝ) + |t| ≤
      (1 + Real.log (χ.modulus : ℝ)) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hexp : (1 + |t|) * Real.exp (-8 * Real.log (1 + |t|)) = leftContourMajorant t := by
    rw [leftContourMajorant, Real.rpow_def_of_pos (by positivity)]
    conv_lhs => arg 1; rw [← Real.exp_log (by positivity : 0 < 1 + |t|)]
    rw [← Real.exp_add]
    congr 1
    ring
  have hnorm : ‖leftContourIntegrand χ X t‖ =
      ‖logDeriv χ.L (leftContourLine t)‖ *
        (‖primeMeanMellin (leftContourLine t)‖ / Real.sqrt X) := by
    rw [leftContourIntegrand, norm_mul, leftContourWeight_norm X t hX]
    simp [logDeriv_apply, neg_div]
  rw [hnorm]
  calc
    _ ≤ (A * ((1 + Real.log (χ.modulus : ℝ)) * (1 + |t|))) *
        (M * Real.exp (-8 * Real.log (1 + |t|)) / Real.sqrt X) := by
      gcongr
      exact hl.trans (mul_le_mul_of_nonneg_left hscalar hA.le)
    _ = (A * M * (1 + Real.log (χ.modulus : ℝ)) / Real.sqrt X) * leftContourMajorant t := by
      rw [← hexp]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterCompletedZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem PrimitiveComplexCharacter.completed_order_ne_top (χ : PrimitiveComplexCharacter)
    (z : ℂ) : analyticOrderAt χ.completed z ≠ ⊤ := by
  intro h
  have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z χ.completed_analytic).mp h
  exact χ.completed_ne_zero_right 2 (by norm_num) (congrFun he 2)

theorem PrimitiveComplexCharacter.completed_zero_iff (χ : PrimitiveComplexCharacter)
    (z : ℂ) : χ.completed z = 0 ↔ z ∈ complexCharacterZeros χ := by
  constructor
  · intro hz
    have hpos : 0 < z.re := by
      by_contra h
      exact χ.completed_ne_zero_left z (not_lt.mp h) hz
    have hlt : z.re < 1 := by
      by_contra h
      exact χ.completed_ne_zero_right z (not_lt.mp h) hz
    refine ⟨hpos, hlt, ?_⟩
    have he := congrFun χ.L_eq_completed_mul_all z
    change χ.L z = χ.completed z * χ.gammaInverse z at he
    rw [he, hz, zero_mul]
  · rintro ⟨hpos, _, hzero⟩
    have he := congrFun χ.L_eq_completed_mul_all z
    change χ.L z = χ.completed z * χ.gammaInverse z at he
    rw [hzero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (χ.gammaInverse_ne_zero z hpos)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroCopies.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set
open scoped Classical

abbrev CharacterZeroCopy (χ : PrimitiveComplexCharacter) :=
  {p : ℂ × ℕ // p.1 ∈ complexCharacterZeros χ ∧ p.2 < analyticOrderNatAt χ.L p.1}

theorem characterZeroCopy_finite_height (χ : PrimitiveComplexCharacter) (T : ℝ) :
    {c : CharacterZeroCopy χ | |c.val.1.im| ≤ T}.Finite := by
  let V : Set (ℂ × ℕ) := ⋃ z ∈ {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T},
    ({z} ×ˢ {n : ℕ | n < analyticOrderNatAt χ.L z})
  have hV : V.Finite := (χ.strip_zeros_finite T).biUnion
    (fun z _ => (finite_singleton z).prod (finite_lt_nat _))
  apply (hV.preimage (fun _ _ _ _ h => Subtype.ext h)).subset
  intro c hc
  exact Set.mem_iUnion.mpr ⟨c.val.1, Set.mem_iUnion.mpr
    ⟨⟨c.property.1, hc⟩, ⟨rfl, c.property.2⟩⟩⟩

noncomputable def characterZeroEnumeration (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) : ComplexZeroEnumeration χ where
  zeros i := (e i).val.1
  in_strip i := ⟨(e i).property.1.1, (e i).property.1.2.1⟩
  actual_zero i := (e i).property.1.2.2
  finite_height T := (characterZeroCopy_finite_height χ T).preimage
    (fun _ _ _ _ h => e.injective h)

theorem characterZeroEnumeration_respectsMultiplicity (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) : (characterZeroEnumeration χ e).RespectsMultiplicity := by
  intro S z
  change (S.filter (fun i => (e i).val.1 = z)).card ≤ analyticOrderNatAt χ.L z
  rw [← Finset.card_range (analyticOrderNatAt χ.L z)]
  apply Finset.card_le_card_of_injOn (fun i => (e i).val.2)
  · intro i hi
    have hzi := (Finset.mem_filter.mp hi).2
    have hbound := (e i).property.2
    rw [hzi] at hbound
    exact Finset.mem_range.mpr hbound
  · intro i hi j hj hindex
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hindex

theorem characterZeroEnumeration_complete (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (z : ℂ) (hz : z ∈ complexCharacterZeros χ)
    (k : ℕ) (hk : k < analyticOrderNatAt χ.L z) :
    ∃! i : ℕ, (e i).val = (z, k) := by
  let c : CharacterZeroCopy χ := ⟨(z, k), hz, hk⟩
  refine ⟨e.symm c, ?_, ?_⟩
  · simp [c]
  · intro i hi
    apply e.injective
    apply Subtype.ext
    simpa [c] using hi

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroPartialSums.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology BigOperators Classical

theorem characterZeroEnumeration_fiber_card (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (T : ℝ) (z : ℂ)
    (hz : z ∈ criticalZerosUpTo χ T) :
    (((characterZeroEnumeration χ e).heightIndices T).filter
      (fun i => (characterZeroEnumeration χ e).zeros i = z)).card = analyticOrderNatAt χ.L z := by
  have hz' := mem_criticalZerosUpTo.mp hz
  let Z := characterZeroEnumeration χ e
  calc
    _ = (Finset.range (analyticOrderNatAt χ.L z)).card := by
      apply Finset.card_bij (fun i _ => (e i).val.2)
      · intro i hi
        have hzi : (e i).val.1 = z := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (hzi ▸ (e i).property.2)
      · intro i hi j hj he
        apply e.injective
        apply Subtype.ext
        exact Prod.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) he
      · intro k hk
        let c : CharacterZeroCopy χ := ⟨(z, k), hz'.1, Finset.mem_range.mp hk⟩
        refine ⟨e.symm c, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · change e.symm c ∈ Z.heightIndices T
          rw [Z.mem_heightIndices]
          change |(e (e.symm c)).val.1.im| ≤ T
          simpa [c] using hz'.2
        · change (e (e.symm c)).val.1 = z
          simp [c]
        · simp [c]
    _ = _ := Finset.card_range _

theorem characterZeroEnumeration_height_sum (χ : PrimitiveComplexCharacter)
    (e : ℕ ≃ CharacterZeroCopy χ) (T : ℝ) (W : ℂ → ℂ) :
    (∑ z ∈ criticalZerosUpTo χ T, (analyticOrderNatAt χ.L z : ℂ) * W z) =
      ∑ i ∈ (characterZeroEnumeration χ e).heightIndices T,
        W ((characterZeroEnumeration χ e).zeros i) := by
  let Z := characterZeroEnumeration χ e
  have hm : ∀ i ∈ Z.heightIndices T, Z.zeros i ∈ criticalZerosUpTo χ T := by
    intro i hi
    exact mem_criticalZerosUpTo.mpr
      ⟨⟨(Z.in_strip i).1, (Z.in_strip i).2, Z.actual_zero i⟩, (Z.mem_heightIndices T i).mp hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i => W (Z.zeros i))]
  apply Finset.sum_congr rfl
  intro z hz
  calc
    (analyticOrderNatAt χ.L z : ℂ) * W z =
        ∑ i ∈ (Z.heightIndices T).filter (fun i => Z.zeros i = z), W z := by
      simp [Z, characterZeroEnumeration_fiber_card χ e T z hz, nsmul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]

theorem ComplexZeroEnumeration.tendsto_heightIndices {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) : Tendsto Z.heightIndices atTop atTop := by
  apply tendsto_atTop.2
  intro S
  have hh : ∀ᶠ T : ℝ in atTop, ∀ i ∈ S, |(Z.zeros i).im| ≤ T :=
    (Filter.eventually_all_finset S).mpr (fun i _ => eventually_ge_atTop _)
  filter_upwards [hh] with T hT
  intro i hi
  exact (Z.mem_heightIndices T i).mpr (hT i hi)

theorem ComplexZeroEnumeration.tendsto_height_sum {χ : PrimitiveComplexCharacter}
    (Z : ComplexZeroEnumeration χ) (f : ℕ → ℂ) (hf : Summable f) :
    Tendsto (fun T : ℝ => ∑ i ∈ Z.heightIndices T, f i) atTop (𝓝 (∑' i, f i)) :=
  hf.hasSum.comp Z.tendsto_heightIndices

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedDiskZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators Classical

noncomputable def completedDiskZeros (χ : PrimitiveComplexCharacter) (R : ℝ) : Finset ℂ :=
  (criticalZerosUpTo χ (2 * R)).filter (fun z => ‖z‖ ≤ 2 * R)

@[simp] theorem mem_completedDiskZeros (χ : PrimitiveComplexCharacter) (R : ℝ) (z : ℂ) :
    z ∈ completedDiskZeros χ R ↔ ‖z‖ ≤ 2 * R ∧ χ.completed z = 0 := by
  rw [completedDiskZeros, Finset.mem_filter, mem_criticalZerosUpTo]
  constructor
  · rintro ⟨⟨hz, _⟩, hn⟩
    exact ⟨hn, (χ.completed_zero_iff z).mpr hz⟩
  · rintro ⟨hn, hz⟩
    exact ⟨⟨(χ.completed_zero_iff z).mp hz, (abs_im_le_norm z).trans hn⟩, hn⟩

theorem completed_disk_quotient_exists (χ : PrimitiveComplexCharacter) (R : ℝ) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, χ.completed z = finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (2 * R), g z ≠ 0) := by
  obtain ⟨g, hg, he, hne⟩ := remove_finite_analytic_zeros χ.completed χ.completed_analytic
    χ.completed_order_ne_top (completedDiskZeros χ R)
  refine ⟨g, hg, he, ?_⟩
  intro z hz
  by_cases hm : z ∈ completedDiskZeros χ R
  · exact hne z hm
  · intro hzero
    apply hm
    refine (mem_completedDiskZeros χ R z).mpr ⟨?_, ?_⟩
    · simpa using hz
    · rw [he, hzero, mul_zero]

theorem completedDiskZeros_mass_bound (χ : PrimitiveComplexCharacter) (R : ℝ) (hR : 0 ≤ R) :
    (∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℝ)) ≤
      (32 / Real.log (14 / 13)) * (2 * R + 1) * Real.log ((χ.modulus : ℝ) * (2 * R + 2)) := by
  have he : ∀ z ∈ completedDiskZeros χ R,
      (analyticOrderNatAt χ.completed z : ℝ) = (characterZeroOrder χ z : ℝ) := by
    intro z hz
    have hr := ((χ.completed_zero_iff z).mp ((mem_completedDiskZeros χ R z).mp hz).2).1
    rw [characterZeroOrder_eq_nat]
    congr 1
    exact (congrArg ENat.toNat (χ.L_order_eq_completed z hr)).symm
  rw [Finset.sum_congr rfl he]
  apply χ.full_zero_sum_rate (2 * R) (by positivity)
  intro z hz
  obtain ⟨hn, hz0⟩ := (mem_completedDiskZeros χ R z).mp hz
  have hz' := (χ.completed_zero_iff z).mp hz0
  exact ⟨hz'.1, hz'.2.1, (abs_im_le_norm z).trans hn⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CompletedFiniteLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def completedZeroPartialFraction (χ : PrimitiveComplexCharacter) (R : ℝ) (s : ℂ) : ℂ :=
  ∑ z ∈ completedDiskZeros χ R, (analyticOrderNatAt χ.completed z : ℂ) / (s - z)

theorem completed_logDeriv_remove_finite (χ : PrimitiveComplexCharacter) (R : ℝ)
    (g : ℂ → ℂ) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, χ.completed z = finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z)
    (s : ℂ) (hs : χ.completed s ≠ 0) :
    logDeriv χ.completed s - completedZeroPartialFraction χ R s = logDeriv g s := by
  have hsS : s ∉ completedDiskZeros χ R := fun h => hs ((mem_completedDiskZeros χ R s).mp h).2
  have hgn : g s ≠ 0 := by
    intro h
    exact hs (by rw [he, h, mul_zero])
  have hfun : χ.completed = fun z => finiteZeroPolynomial χ.completed (completedDiskZeros χ R) z * g z := funext he
  have hsplit : logDeriv χ.completed s =
      logDeriv (finiteZeroPolynomial χ.completed (completedDiskZeros χ R)) s + logDeriv g s := by
    conv_lhs => rw [hfun]
    exact logDeriv_fun_mul s (finiteZeroPolynomial_ne_zero _ _ s hsS) hgn
      (finiteZeroPolynomial_analytic _ _ s).differentiableAt (hg s).differentiableAt
  rw [hsplit, finiteZeroPolynomial_logDeriv _ _ s hsS]
  simp [completedZeroPartialFraction]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ImprimitiveEulerBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped BigOperators Topology

noncomputable def imprimitiveEulerFactor {q : ℕ} (χ : DirichletCharacter ℂ q)
    (p : ℕ) (s : ℂ) : ℂ := 1 - χ p * (p : ℂ) ^ (-s)

noncomputable def imprimitiveEulerProduct {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primeFactors, imprimitiveEulerFactor χ p s

theorem euler_tail_norm_le_half {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc
    _ ≤ ‖(p : ℂ) ^ (-s)‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ = (p : ℝ) ^ (-s.re) := by rw [Complex.norm_natCast_cpow_of_pos hp.pos]; simp
    _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hp2

theorem imprimitiveEulerFactor_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) : imprimitiveEulerFactor χ p s ≠ 0 := by
  intro h
  have hh := euler_tail_norm_le_half χ hp s hs
  have he : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hh
  norm_num at hh

theorem imprimitiveEulerFactor_hasDeriv {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) :
    HasDerivAt (imprimitiveEulerFactor χ p)
      ((χ p * (p : ℂ) ^ (-s)) * Complex.log (p : ℂ)) s := by
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh := (((hasDerivAt_id s).neg).const_cpow (.inl hn)).const_mul (χ p) |>.const_sub 1
  change HasDerivAt (fun x : ℂ => 1 - χ p * (p : ℂ) ^ (-x)) _ s
  convert hh using 1 <;> dsimp
  ring

theorem imprimitiveEulerFactor_logDeriv_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (imprimitiveEulerFactor χ p) s‖ ≤ Real.log p := by
  let u := χ p * (p : ℂ) ^ (-s)
  have hu : ‖u‖ ≤ 1 / 2 := euler_tail_norm_le_half χ hp s hs
  have hden : 0 < ‖1 - u‖ := norm_pos_iff.mpr (imprimitiveEulerFactor_ne_zero χ hp s hs)
  have hcomp : ‖u‖ ≤ ‖1 - u‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at hh
    linarith
  have hlog : ‖Complex.log (p : ℂ)‖ = Real.log p := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))]
  rw [logDeriv_apply, (imprimitiveEulerFactor_hasDeriv χ hp s).deriv, norm_div, norm_mul, hlog]
  apply (div_le_iff₀ hden).mpr
  change ‖u‖ * Real.log p ≤ Real.log p * ‖1 - u‖
  have hplog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  nlinarith [mul_le_mul_of_nonneg_right hcomp hplog]

theorem imprimitiveEulerProduct_logDeriv_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 0 < N) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖logDeriv (imprimitiveEulerProduct χ N) s‖ ≤ Real.log N := by
  have he : logDeriv (imprimitiveEulerProduct χ N) s =
      ∑ p ∈ N.primeFactors, logDeriv (imprimitiveEulerFactor χ p) s := by
    unfold imprimitiveEulerProduct
    rw [logDeriv_fun_prod]
    · intro p hp
      exact imprimitiveEulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) s hs
    · intro p hp
      exact (imprimitiveEulerFactor_hasDeriv χ (Nat.prime_of_mem_primeFactors hp) s).differentiableAt
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun p hp =>
    imprimitiveEulerFactor_logDeriv_bound χ (Nat.prime_of_mem_primeFactors hp) s hs)).trans
  exact sum_log_prime_divisors_le _ hN (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp)


theorem logDeriv_changeLevel_bound {q N : ℕ} [NeZero q] [NeZero N]
    (χ : DirichletCharacter ℂ q) (hN : q ∣ N) (s : ℂ) (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hN χ)) s -
      logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ Real.log N := by
  have he : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hN χ) =ᶠ[𝓝 s]
      (DirichletCharacter.LFunction χ) * imprimitiveEulerProduct χ N := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds (show s ∈ {w : ℂ | 1 < w.re} from hs)] with z hz
    change 1 < z.re at hz
    exact DirichletCharacter.LFunction_changeLevel hN χ (.inr (by intro h; simp [h] at hz))
  have hprod : imprimitiveEulerProduct χ N s ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p hp => imprimitiveEulerFactor_ne_zero χ (Nat.prime_of_mem_primeFactors hp) s hs.le)
  have hprodD : DifferentiableAt ℂ (imprimitiveEulerProduct χ N) s :=
    DifferentiableAt.fun_finsetProd (fun p hp =>
      (imprimitiveEulerFactor_hasDeriv χ (Nat.prime_of_mem_primeFactors hp) s).differentiableAt)
  have hl := (logDeriv_congr_nhds he).self_of_nhds
  rw [logDeriv_mul s (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (.inr (by intro h; simp [h] at hs)) hs.le) hprod
    (DirichletCharacter.differentiableAt_LFunction χ s (.inl (by intro h; simp [h] at hs))) hprodD] at hl
  rw [hl, add_sub_cancel_left]
  exact imprimitiveEulerProduct_logDeriv_bound χ N (NeZero.pos N) s hs.le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszVerticalWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

noncomputable def rieszMellinLine (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

@[simp] theorem rieszMellinLine_re (σ t : ℝ) : (rieszMellinLine σ t).re = σ := by
  simp [rieszMellinLine]

 theorem rieszMellinLine_continuous (σ : ℝ) : Continuous (rieszMellinLine σ) := by
  unfold rieszMellinLine
  fun_prop

theorem rieszMellinKernel_analyticAt_pos (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ rieszMellinKernel s := by
  have hs_ne : s ≠ 0 := by
    intro h
    have h_re : s.re = 0 := by
      simpa only [Complex.zero_re] using congrArg Complex.re h
    rw [h_re] at hs
    exact (lt_irrefl 0) hs
  have hs_add_one_ne : s + 1 ≠ 0 := by
    intro h
    have h_re : s.re + 1 = 0 := by
      simpa only [Complex.add_re, Complex.one_re, Complex.zero_re] using
        congrArg Complex.re h
    linarith
  have hden_ne : s * (s + 1) ≠ 0 := mul_ne_zero hs_ne hs_add_one_ne
  have hden : AnalyticAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    analyticAt_id.mul (analyticAt_id.add analyticAt_const)
  have hfrac := AnalyticAt.div (𝕜 := ℂ) (f := fun _ : ℂ => (1 : ℂ))
    (g := fun z : ℂ => z * (z + 1)) (x := s) analyticAt_const hden hden_ne
  have hkernel_eq : rieszMellinKernel =
      (fun z : ℂ => (1 : ℂ) / (z * (z + 1))) := by
    funext z
    rfl
  rw [hkernel_eq]
  exact hfrac

noncomputable def rieszVerticalWeight (X σ t : ℝ) : ℂ :=
  (X : ℂ) ^ rieszMellinLine σ t * rieszMellinKernel (rieszMellinLine σ t)

theorem rieszVerticalWeight_continuous (X σ : ℝ) (hX : 0 < X) (hσ : 0 < σ) :
    Continuous (rieszVerticalWeight X σ) := by
  apply Continuous.mul
  · exact (rieszMellinLine_continuous σ).const_cpow (.inl (by exact_mod_cast hX.ne'))
  · apply continuous_iff_continuousAt.mpr
    intro t
    exact ((rieszMellinKernel_analyticAt_pos _ (by simpa using hσ)).continuousAt).comp
      (rieszMellinLine_continuous σ).continuousAt

theorem rieszVerticalWeight_norm (X σ t : ℝ) (hX : 0 < X) :
    ‖rieszVerticalWeight X σ t‖ = X ^ σ * ‖rieszMellinKernel (rieszMellinLine σ t)‖ := by
  rw [rieszVerticalWeight, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
    rieszMellinLine_re]

theorem rieszVerticalWeight_integrable (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) :
    Integrable (rieszVerticalWeight X σ) := by
  have hk : Integrable (fun t => rieszMellinKernel (rieszMellinLine σ t)) :=
    rieszMellinKernel_verticalIntegrable σ hσ
  apply (hk.norm.const_mul (X ^ σ)).mono'
    (rieszVerticalWeight_continuous X σ hX (by linarith)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => (rieszVerticalWeight_norm X σ t hX).le)

theorem characterMangoldt_riesz_term_norm (χ : PrimitiveComplexCharacter)
    (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ := by
  simp [LSeries.norm_term_eq]

theorem characterMangoldt_riesz_term_continuous (χ : PrimitiveComplexCharacter)
    (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div ((rieszMellinLine_continuous σ).const_cpow
      (.inl (by exact_mod_cast hn))) (fun _ => Complex.cpow_ne_zero_iff.mpr
        (.inl (by exact_mod_cast hn)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszDirichletIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

noncomputable def characterRieszMean (χ : PrimitiveComplexCharacter) (X : ℝ) : ℂ :=
  ∑' n : ℕ, characterMangoldtCoefficient χ n * rieszPrimeTest (n / X)

noncomputable def characterRieszVerticalTerm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (characterMangoldtCoefficient χ) (rieszMellinLine σ t) n *
    rieszVerticalWeight X σ t

theorem characterRieszVerticalTerm_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (n : ℕ) (t : ℝ) :
    ‖characterRieszVerticalTerm χ X σ n t‖ =
      ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖ *
        ‖rieszVerticalWeight X σ t‖ := by
  rw [characterRieszVerticalTerm, norm_mul, characterMangoldt_riesz_term_norm]

theorem characterRieszVerticalTerm_integrable (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    Integrable (characterRieszVerticalTerm χ X σ n) := by
  apply ((rieszVerticalWeight_integrable X σ hX hσ).norm.const_mul
    ‖LSeries.term (characterMangoldtCoefficient χ) (σ : ℂ) n‖).mono'
  · exact ((characterMangoldt_riesz_term_continuous χ σ n).mul
      (rieszVerticalWeight_continuous X σ hX (by linarith))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => (characterRieszVerticalTerm_norm χ X σ n t).le)

theorem characterRieszVerticalTerm_summable_norm (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n => ∫ t : ℝ, ‖characterRieszVerticalTerm χ X σ n t‖) := by
  have hsum : LSeriesSummable (characterMangoldtCoefficient χ) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by simpa using hσ)
  have hs := hsum.norm.mul_right (∫ t : ℝ, ‖rieszVerticalWeight X σ t‖)
  apply hs.congr
  intro n
  simp only [characterRieszVerticalTerm_norm, integral_const_mul]

theorem characterMangoldt_riesz_term_inversion (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 ≤ σ) (n : ℕ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, characterRieszVerticalTerm χ X σ n t) =
      characterMangoldtCoefficient χ n * rieszPrimeTest (n / X) := by
  by_cases hn : n = 0
  · subst n
    simp [characterRieszVerticalTerm, characterMangoldtCoefficient]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkernel (t : ℝ) : characterRieszVerticalTerm χ X σ n t =
      characterMangoldtCoefficient χ n *
        (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
          rieszMellinKernel (rieszMellinLine σ t) := by
    rw [characterRieszVerticalTerm, LSeries.term_of_ne_zero hn, rieszVerticalWeight,
      Complex.cpow_neg, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hnR.le hX.le, inv_div]
    push_cast
    ring
  simp_rw [hkernel, mul_assoc]
  rw [integral_const_mul]
  have hinv := rieszPrimeTest_mellin_inversion σ ((n : ℝ) / X) hσ (div_pos hnR hX)
  change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ,
    (((n : ℝ) / X : ℝ) : ℂ) ^ (-rieszMellinLine σ t) *
      rieszMellinKernel (rieszMellinLine σ t)) = _ at hinv
  rw [← hinv]
  ring

theorem characterRieszMean_eq_vertical_logDerivative (χ : PrimitiveComplexCharacter)
    (X σ : ℝ) (hX : 0 < X) (hσ : 1 < σ) :
    characterRieszMean χ X =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
        (-logDeriv χ.L (rieszMellinLine σ t)) * rieszVerticalWeight X σ t := by
  unfold characterRieszMean
  calc
    _ = ∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t :=
      tsum_congr (fun n => (characterMangoldt_riesz_term_inversion χ X σ hX hσ.le n).symm)
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∑' n : ℕ, ∫ t : ℝ, characterRieszVerticalTerm χ X σ n t := tsum_mul_left
    _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, ∑' n : ℕ, characterRieszVerticalTerm χ X σ n t := by
      rw [integral_tsum_of_summable_integral_norm
        (characterRieszVerticalTerm_integrable χ X σ hX hσ.le)
        (characterRieszVerticalTerm_summable_norm χ X σ hσ)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      rw [show (∑' n : ℕ, characterRieszVerticalTerm χ X σ n t) =
        LSeries (characterMangoldtCoefficient χ) (rieszMellinLine σ t) * rieszVerticalWeight X σ t from tsum_mul_right]
      rw [χ.mangoldt_LSeries_eq _ (by simpa using hσ)]
      simp only [logDeriv_apply, neg_div]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszTailEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

theorem rieszMellinKernel_im_bound (s : ℂ) (ht : 0 < |s.im|) :
    ‖rieszMellinKernel s‖ ≤ 1 / |s.im| ^ 2 := by
  have hs : 0 < ‖s‖ := ht.trans_le (Complex.abs_im_le_norm s)
  have hs1 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have hprod : |s.im| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
    simpa only [pow_two] using mul_le_mul (Complex.abs_im_le_norm s) hs1 ht.le (norm_nonneg s)
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul]
  exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ht) hprod

noncomputable def rightRieszIntegrand (χ : PrimitiveComplexCharacter)
    (X σ t : ℝ) : ℂ :=
  -logDeriv χ.L (rieszMellinLine σ t) * rieszVerticalWeight X σ t

theorem rightRieszIntegrand_tail : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X σ T : ℝ), 0 < X → 1 < σ → σ ≤ 2 → 0 < T →
      ‖∫ t in Ioi T, rightRieszIntegrand χ X σ t‖ ≤
        (1 / (σ - 1) + C) * X ^ σ / T := by
  obtain ⟨C, hC, hb⟩ := character_logDeriv_right_pole_bound
  refine ⟨C, hC, ?_⟩
  intro χ X σ T hX hσ hσ2 hT
  let K := (1 / (σ - 1) + C) * X ^ σ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, rightRieszIntegrand χ X σ t‖ ≤
      ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := hT.trans ht
    have hlog := hb χ (rieszMellinLine σ t) (by simpa using hσ) (by simpa using hσ2)
    simp only [rieszMellinLine_re] at hlog
    have hkernel := rieszMellinKernel_im_bound (rieszMellinLine σ t) (by simpa [rieszMellinLine, abs_of_pos htp] using htp)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, abs_of_pos htp] at hkernel
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X σ t hX]
    calc
      _ ≤ (1 / (σ - 1) + C) * (X ^ σ * (1 / t ^ 2)) := by
        exact mul_le_mul hlog (mul_le_mul_of_nonneg_left hkernel (Real.rpow_nonneg hX.le _))
          (by positivity) (by positivity)
      _ = K * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg htp.le, Real.rpow_two]
        dsimp [K]
        ring
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  dsimp [K]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszLeftEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

noncomputable def rieszLineMajorant (t : ℝ) : ℝ := 9 * (1 + |t|) ^ (-(2 : ℝ))

theorem rieszLineMajorant_nonneg (t : ℝ) : 0 ≤ rieszLineMajorant t := by
  unfold rieszLineMajorant
  positivity

theorem rieszLineMajorant_integrable : Integrable rieszLineMajorant := by
  have hp : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (μ := volume) (E := ℝ)
      (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  change Integrable (fun t : ℝ => 9 * (1 + |t|) ^ (-(2 : ℝ)))
  simpa only [Real.norm_eq_abs] using hp.const_mul 9

theorem rieszMellinKernel_half_strip (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖rieszMellinKernel s‖ ≤ rieszLineMajorant s.im := by
  have h1 : 1 ≤ 2 * ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ 2 * ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith
  have hsp : 0 < ‖s‖ := by linarith
  have hsp1 : 0 < ‖s + 1‖ := by linarith
  have ht1 := Complex.abs_im_le_norm s
  have ht2 : |s.im| ≤ ‖s + 1‖ := by simpa using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |s.im| := by positivity
  have hp : (1 + |s.im|) ^ 2 ≤ 9 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |s.im| ≤ 3 * ‖s‖ by linarith)
      (show 1 + |s.im| ≤ 3 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  rw [rieszMellinKernel, norm_div, norm_one, norm_mul, rieszLineMajorant,
    Real.rpow_neg (by positivity : 0 ≤ 1 + |s.im|), Real.rpow_two, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith

theorem leftRieszIntegrand_segment_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a T M : ℝ), 0 < X → 1 / 2 ≤ a → 0 ≤ M →
      (∀ t ∈ Icc (-T) T, ‖logDeriv χ.L (rieszMellinLine a t)‖ ≤ M) →
      ‖∫ t in Icc (-T) T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
  let J := ∫ t : ℝ, rieszLineMajorant t
  have hJ : 0 ≤ J := integral_nonneg rieszLineMajorant_nonneg
  refine ⟨J + 1, by linarith, ?_⟩
  intro χ X a T M hX ha hM hb
  have hg : Integrable (fun t : ℝ => (M * X ^ a) * rieszLineMajorant t) :=
    rieszLineMajorant_integrable.const_mul _
  have hnorm : ‖∫ t in Icc (-T) T, rightRieszIntegrand χ X a t‖ ≤
      ∫ t in Icc (-T) T, (M * X ^ a) * rieszLineMajorant t := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hk := rieszMellinKernel_half_strip (rieszMellinLine a t) (by simpa using ha)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add] at hk
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X a t hX]
    have hh := mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le a))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hfull := setIntegral_le_integral hg
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by positivity) (rieszLineMajorant_nonneg t)))
    (s := Icc (-T) T)
  simp only [integral_const_mul] at hnorm hfull
  apply (hnorm.trans hfull).trans
  dsimp only [J] at hJ ⊢
  nlinarith [mul_nonneg hM (Real.rpow_nonneg hX.le a)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszContourRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set
open scoped Interval

noncomputable def rieszContourWeight (X : ℝ) (s : ℂ) : ℂ :=
  (X : ℂ) ^ s * rieszMellinKernel s

theorem rieszContourWeight_analyticAt (X : ℝ) (hX : 0 < X) (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (rieszContourWeight X) s := by
  exact ((differentiable_id.const_cpow (.inl (by exact_mod_cast hX.ne'))).analyticAt s).mul
    (rieszMellinKernel_analyticAt_pos s hs)

theorem rieszContour_rectangle_zero (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hne : ∀ s ∈ uIcc a b ×ℂ uIcc c d, χ.L s ≠ 0) :
    rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
      a b c d = 0 := by
  apply rectangleBoundaryIntegral_eq_zero
  intro s hs
  have hspos : 0 < s.re := ha.trans_le ((uIcc_of_le hab) ▸ hs.1).1
  have hl : AnalyticAt ℂ (fun s => -logDeriv χ.L s) s := by
    exact ((χ.L_analytic s).deriv.div (χ.L_analytic s) (hne s hs)).neg
  exact hl.mul (rieszContourWeight_analyticAt X hX s hspos)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszHorizontalEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem riesz_horizontal_segment_bound (χ : PrimitiveComplexCharacter)
    (X a b t M : ℝ) (hX : 1 ≤ X) (hab : a ≤ b) (ht : 0 < |t|) (hM : 0 ≤ M)
    (hb : ∀ σ ∈ Icc a b, ‖logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (M * X ^ b / t ^ 2) * (b - a) := by
  have hXp : 0 < X := by linarith
  have hpoint : ∀ σ ∈ Ι a b,
      ‖-logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * X ^ b / t ^ 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc a b := by
      have hh := uIoc_subset_uIcc hσ
      rwa [uIcc_of_le hab] at hh
    have hk := rieszMellinKernel_im_bound ((σ : ℂ) + (t : ℂ) * I) (by simpa using ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sq_abs] at hk
    have hx : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσ'.2
    rw [norm_mul, norm_neg, rieszContourWeight, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hXp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hh := mul_le_mul (hb σ hσ') (mul_le_mul hx hk (norm_nonneg _) (Real.rpow_nonneg hXp.le _))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hi

theorem rectangle_vertical_shift_norm_bound (f : ℂ → ℂ) (a b c d : ℝ)
    (hzero : rectangleBoundaryIntegral f a b c d = 0) :
    ‖∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)‖ ≤
      ‖∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)‖ := by
  let R := ∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)
  let L := ∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)
  let U := ∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)
  let D := ∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)
  have he : I * R = I * L + U - D := by
    dsimp [rectangleBoundaryIntegral] at hzero
    dsimp [R, L, U, D]
    linear_combination hzero
  change ‖R‖ ≤ ‖L‖ + ‖U‖ + ‖D‖
  calc
    ‖R‖ = ‖I * R‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖I * L + U - D‖ := by rw [he]
    _ ≤ ‖I * L + U‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖I * L‖ + ‖U‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/WeightedRieszRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem weightedRiesz_left_segment_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (f : ℂ → ℂ) (X a T M : ℝ), 0 < X → 1 / 2 ≤ a → 0 ≤ M →
      (∀ t ∈ Icc (-T) T, ‖f (rieszMellinLine a t)‖ ≤ M) →
      ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤ K * M * X ^ a := by
  let J := ∫ t : ℝ, rieszLineMajorant t
  have hJ : 0 ≤ J := integral_nonneg rieszLineMajorant_nonneg
  refine ⟨J + 1, by linarith, ?_⟩
  intro f X a T M hX ha hM hb
  have hg : Integrable (fun t : ℝ => (M * X ^ a) * rieszLineMajorant t) :=
    rieszLineMajorant_integrable.const_mul _
  have hnorm : ‖∫ t in Icc (-T) T, f (rieszMellinLine a t) * rieszVerticalWeight X a t‖ ≤
      ∫ t in Icc (-T) T, (M * X ^ a) * rieszLineMajorant t := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hk := rieszMellinKernel_half_strip (rieszMellinLine a t) (by simpa using ha)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add] at hk
    rw [norm_mul, rieszVerticalWeight_norm X a t hX]
    have hh := mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le a))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hfull := setIntegral_le_integral hg
    (Filter.Eventually.of_forall (fun t => mul_nonneg (by positivity) (rieszLineMajorant_nonneg t)))
    (s := Icc (-T) T)
  simp only [integral_const_mul] at hnorm hfull
  apply (hnorm.trans hfull).trans
  dsimp only [J] at hJ ⊢
  nlinarith [mul_nonneg hM (Real.rpow_nonneg hX.le a)]

theorem weightedRiesz_horizontal_segment_bound (f : ℂ → ℂ)
    (X a b t M : ℝ) (hX : 1 ≤ X) (hab : a ≤ b) (ht : 0 < |t|) (hM : 0 ≤ M)
    (hb : ∀ σ ∈ Icc a b, ‖f ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) :
    ‖∫ σ in a..b, f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (M * X ^ b / t ^ 2) * (b - a) := by
  have hXp : 0 < X := by linarith
  have hpoint : ∀ σ ∈ Ι a b,
      ‖f ((σ : ℂ) + (t : ℂ) * I) *
        rieszContourWeight X ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * X ^ b / t ^ 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc a b := by
      have hh := uIoc_subset_uIcc hσ
      rwa [uIcc_of_le hab] at hh
    have hk := rieszMellinKernel_im_bound ((σ : ℂ) + (t : ℂ) * I) (by simpa using ht)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, sq_abs] at hk
    have hx : X ^ σ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX hσ'.2
    rw [norm_mul, rieszContourWeight, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hXp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    have hh := mul_le_mul (hb σ hσ') (mul_le_mul hx hk (norm_nonneg _) (Real.rpow_nonneg hXp.le _))
      (by positivity) hM
    exact hh.trans_eq (by ring)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hi

theorem rectangle_vertical_shift_residue_norm_bound (f : ℂ → ℂ) (a b c d : ℝ)
    (z : ℂ) (hzero : rectangleBoundaryIntegral f a b c d = I * z) :
    ‖(∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) - z‖ ≤
      ‖∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)‖ +
      ‖∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)‖ := by
  let R := ∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)
  let L := ∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)
  let U := ∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)
  let D := ∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)
  have he : I * (R - z) = I * L + U - D := by
    dsimp [rectangleBoundaryIntegral] at hzero
    dsimp [R, L, U, D]
    linear_combination hzero
  change ‖R - z‖ ≤ ‖L‖ + ‖U‖ + ‖D‖
  calc
    ‖R - z‖ = ‖I * (R - z)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖I * L + U - D‖ := by rw [he]
    _ ≤ ‖I * L + U‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖I * L‖ + ‖U‖) + ‖D‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by rw [norm_mul, Complex.norm_I, one_mul]

end Ostmann

end OAI

end
