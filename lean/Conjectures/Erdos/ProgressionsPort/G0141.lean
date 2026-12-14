import Conjectures.Erdos.ProgressionsPort.G0137

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.NormalizedTwistUniformBoxHaar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_uniform_progression_haar_comparison (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      (residue : X → ZMod W.modulus) (center : X → ℝ)
      {η Q p Rrank : ℝ}, 0 < η → 0 ≤ Q →
      (Fintype.card (Σ j, J j) : ℝ) ≤ Q →
      (L : ℝ) ≤ Real.exp Q → η⁻¹ ≤ Real.exp Q →
      2 ≤ p → (2 * Q + 2) ^ 4 ≤ p →
      (W.cover : ℝ) ≤ Real.exp p →
      ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (start : X → ℤ) (K : ℝ), 1 ≤ K → K ≤ Real.exp p →
      ∀ (N : X → ℝ), (∀ i, 0 < N i) →
      ∀ (origin : X → ℤ) (lengths : X → ℕ), (∀ i, 0 < lengths i) →
      (∀ i, N i ≤ K * (q : ℝ) * (lengths i : ℝ)) →
      (Fintype.card X : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) N Rrank (U j) (poly j)) →
      ‖(𝔼 x ∈ translatedIntegerBox origin lengths,
        W.frozenTorus residue center (physicalGridFactorInput W.cover poly
          (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ)))) -
        W.frozenSingleSiteHaarReference U ν residue center‖ ≤
        2 * η + Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) := by
  obtain ⟨C, hC, hfourier⟩ := exists_normalizedTwist_uniform_box_fourier_comparison m
  refine ⟨C, hC, ?_⟩
  intro X _ _ J _ U ν _ _ poly hp hm periodCap coverCap L W residue center
    η Q p Rrank hη hQ hdim hL hηQ hp2 hfreq hcover q hq hqp start K hK hKp N hN
    origin lengths hlengths hNL hX hlarge hRrank hrank
  obtain ⟨F, inst, frequency, coeff, _, hfreqB, hmass, herr⟩ :=
    exists_ambient_torus_fourier_approximation (W.frozenTorus residue center) L 1
      (W.frozenTorus_lipschitz residue center) (W.norm_frozenTorus_le residue center)
      hη hQ hdim hL hηQ
  let := inst
  let : ∀ i, NeZero (lengths i) := fun i => ⟨(hlengths i).ne'⟩
  let μ := Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
  let chart : EuclideanJetLayers U (fun _ => Unit) → (Σ j, J j) → UnitAddCircle :=
    fun y a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩
  let f := W.frozenTorus residue center
  let g : ((Σ j, J j) → UnitAddCircle) → ℂ :=
    fun y => ∑ b, coeff b * ambientIntegerCharacter (frequency b) y
  let point (x : X → ℤ) := physicalGridFactorInput W.cover poly
    (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
  have hfg (y) : ‖f y - g y‖ ≤ η := herr y
  have hmean : ‖(𝔼 x ∈ translatedIntegerBox origin lengths, f (point x)) -
      (𝔼 x ∈ translatedIntegerBox origin lengths, g (point x))‖ ≤ η := by
    rw [← Finset.expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le (translatedIntegerBox_nonempty lengths origin) (fun x _ => hfg _))
  have hf : Integrable (fun y => f (chart y)) μ :=
    W.frozenSingleSiteHaarReference_integrable U ν residue center
  have hgi (b : F) : Integrable (fun y => coeff b * ambientIntegerCharacter (frequency b) (chart y)) μ :=
    (singleSiteHaar_ambientIntegerCharacter_integrable U ν (frequency b)).const_mul _
  have hg : Integrable (fun y => g (chart y)) μ := integrable_finsetSum _ (fun b _ => hgi b)
  have hint : ‖(∫ y, g (chart y) ∂μ) - ∫ y, f (chart y) ∂μ‖ ≤ η :=
    probability_integral_approximation μ _ _ hg hf (fun y => by
      simpa only [norm_sub_rev] using hfg (chart y))
  have hge : (∫ y, g (chart y) ∂μ) =
      ∑ b, coeff b * (if ∀ j, U j ≤ LinearMap.ker
        (integerRowLinear (fun i => frequency b ⟨j, i⟩)) then 1 else 0) := by
    rw [show (fun y => g (chart y)) =
      (fun y => ∑ b, coeff b * ambientIntegerCharacter (frequency b) (chart y)) from rfl,
       integral_finsetSum _ (fun b _ => hgi b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [integral_const_mul]
    exact congrArg (coeff b * ·) (singleSiteHaar_ambientIntegerCharacter_integral U ν (frequency b))
  have hcomp := hfourier W.cover W.cover_pos frequency coeff poly hp U hm p Rrank hp2 hcover
    (fun b i => (hfreqB b i).trans (Real.exp_le_exp.mpr hfreq)) q hq hqp start K hK hKp
    N hN origin lengths hlengths hNL hX hlarge hRrank hrank
  have hgpoint (x) : g (point x) = ∑ b, coeff b *
      (Real.fourierChar (MvPolynomial.eval
        (fun i => (start i : ℝ) + (q : ℝ) * (x i : ℝ))
        (normalizedTwistFrequencyPolynomial W.cover (frequency b) poly)) : ℂ) := by
    simp only [g, point, ambientIntegerCharacter, physicalGrid_character_eq_polynomial_phase]
  rw [← hge] at hcomp
  simp_rw [← hgpoint] at hcomp
  have hmass' : (∑ b, ‖coeff b‖) * Real.exp (-p) ≤
      Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) := by
    calc
      _ ≤ Real.exp (2 * Q * (2 * Q + 2) ^ 4) * Real.exp (-p) :=
        mul_le_mul_of_nonneg_right (by simpa using hmass) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; rfl
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 x ∈ translatedIntegerBox origin lengths, f (point x))
    (𝔼 x ∈ translatedIntegerBox origin lengths, g (point x)) (∫ y, f (chart y) ∂μ)
  have ht' := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 x ∈ translatedIntegerBox origin lengths, g (point x))
    (∫ y, g (chart y) ∂μ) (∫ y, f (chart y) ∂μ)
  change ‖(𝔼 x ∈ translatedIntegerBox origin lengths, f (point x)) -
    ∫ y, f (chart y) ∂μ‖ ≤ _
  linarith [hcomp.trans hmass']

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistUniformAmbientHaar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_uniform_ambient_haar_comparison (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      {η Q p Rrank : ℝ}, 0 < η → 0 ≤ Q →
      (Fintype.card (Σ j, J j) : ℝ) ≤ Q →
      (L : ℝ) ≤ Real.exp Q → η⁻¹ ≤ Real.exp Q →
      3 * Q + 16 ≤ p → (2 * Q + 2) ^ 4 ≤ p →
      (W.cover : ℝ) ≤ Real.exp p → (W.modulus : ℝ) ≤ Real.exp Q →
      ∀ (N : X → ℕ), (Fintype.card X : ℝ) ≤ p →
      (∀ i, Real.exp ((p + C) ^ C + 3 * Q + 16) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      ‖(𝔼 x ∈ integerBox N, W.eval N poly x) -
        (𝔼 x ∈ integerBox N, W.frozenSingleSiteHaarReference U ν
          (fun i => (x i : ZMod W.modulus)) (fun i => (x i : ℝ) / N i))‖ ≤
        2 * η + Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) +
          (L : ℝ) * Real.exp (-2 * Q) / 2 := by
  obtain ⟨C, hC, hlocal⟩ := exists_normalizedTwist_uniform_progression_haar_comparison m
  refine ⟨C, hC, ?_⟩
  intro X _ _ J _ U ν _ _ poly hp hm periodCap coverCap L W
    η Q p Rrank hη hQ hdim hL hηQ hpQ hfreq hcover hmod N hX hlarge hRrank hrank
  have hp2 : 2 ≤ p := by linarith
  have hpow : 0 ≤ (p + C) ^ C := pow_nonneg (by positivity) _
  have hNloc (i) : Real.exp (3 * Q + 16) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hlarge i)
  have hNpos (i) : 0 < (N i : ℝ) := (Real.exp_pos _).trans_le (hNloc i)
  let H (x : X → ℤ) := W.frozenSingleSiteHaarReference U ν
    (fun i => (x i : ZMod W.modulus)) (fun i => (x i : ℝ) / N i)
  obtain ⟨start, length, hpos, hlen, hscale, _, _, hdiam, _, hselect⟩ :=
    exists_correlated_integer_residue_box N W.modulus Q hQ W.modulus_pos hmod hNloc
      (fun x => W.eval N poly x - H x)
  let u (v : X → ℤ) (i : X) : ℤ := (start i : ℤ) + (W.modulus : ℤ) * v i
  let center (i : X) : ℝ := (start i : ℝ) / N i
  let residue (i : X) : ZMod W.modulus := (start i : ZMod W.modulus)
  let F (v : X → ℤ) := W.frozenSpatialEval center poly (u v)
  let H₀ := W.frozenSingleSiteHaarReference U ν residue center
  have hresidue (v) : (fun i => (u v i : ZMod W.modulus)) = residue := by
    funext i
    simp [u, residue]
  have hdist (v) (hv : v ∈ integerBox length) :
      dist (fun i => (u v i : ℝ) / N i) center ≤ Real.exp (-2 * Q) / 4 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simpa only [u, center, Real.dist_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      neg_mul] using hdiam v hv i
  have hFerr (v) (hv : v ∈ integerBox length) :
      ‖W.eval N poly (u v) - F v‖ ≤ (L : ℝ) * (Real.exp (-2 * Q) / 4) :=
    (W.eval_sub_frozenSpatialEval N center poly (u v)).trans
      (mul_le_mul_of_nonneg_left (hdist v hv) L.coe_nonneg)
  have hHerr (v) (hv : v ∈ integerBox length) :
      ‖H (u v) - H₀‖ ≤ (L : ℝ) * (Real.exp (-2 * Q) / 4) := by
    dsimp only [H, H₀]
    rw [hresidue]
    exact ((W.frozenSingleSiteHaarReference_lipschitz U ν residue).norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (hdist v hv) L.coe_nonneg)
  let : ∀ i, NeZero (length i) := fun i => ⟨(hpos i).ne'⟩
  have hmeanerr : ‖(𝔼 v ∈ integerBox length, (W.eval N poly (u v) - H (u v))) -
      (𝔼 v ∈ integerBox length, (F v - H₀))‖ ≤ (L : ℝ) * Real.exp (-2 * Q) / 2 := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le (integerBox_nonempty length)
    intro v hv
    have he : W.eval N poly (u v) - H (u v) - (F v - H₀) =
        (W.eval N poly (u v) - F v) - (H (u v) - H₀) := by ring
    rw [he]
    have hh := (norm_sub_le (W.eval N poly (u v) - F v) (H (u v) - H₀)).trans
      (add_le_add (hFerr v hv) (hHerr v hv))
    convert hh using 1; ring
  have hlong (i) : Real.exp ((p + C) ^ C) ≤ (length i : ℝ) := by
    calc
      _ = Real.exp ((p + C) ^ C + 3 * Q + 16) * Real.exp (-(3 * Q + 16)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ (N i : ℝ) * Real.exp (-(3 * Q + 16)) :=
        mul_le_mul_of_nonneg_right (hlarge i) (Real.exp_nonneg _)
      _ ≤ _ := hlen i
  have hzero : translatedIntegerBox (0 : X → ℤ) length = integerBox length := by
    ext v
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  have hcomp := hlocal U ν poly hp hm W residue center hη hQ hdim hL hηQ hp2 hfreq hcover
    W.modulus W.modulus_pos (hmod.trans (Real.exp_le_exp.mpr (by linarith)))
    (fun i => (start i : ℤ)) (Real.exp (3 * Q + 16))
    (Real.one_le_exp (by positivity)) (Real.exp_le_exp.mpr hpQ)
    (fun i => (N i : ℝ)) hNpos 0 length hpos hscale hX hlong hRrank hrank
  rw [hzero] at hcomp
  have hF (v) : F v = W.frozenTorus residue center (physicalGridFactorInput W.cover poly
      (fun i => (start i : ℝ) + (W.modulus : ℝ) * (v i : ℝ))) := by
    dsimp only [F, NormalizedPolynomialTwist.frozenSpatialEval]
    rw [hresidue]
    simp only [u, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  simp only [Int.cast_natCast] at hcomp
  simp_rw [← hF] at hcomp
  have hcomp' : ‖𝔼 v ∈ integerBox length, (F v - H₀)‖ ≤
      2 * η + Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const (integerBox_nonempty length)]
    simpa only [Int.cast_natCast] using hcomp
  change ‖(𝔼 x ∈ integerBox N, W.eval N poly x) - 𝔼 x ∈ integerBox N, H x‖ ≤ _
  rw [← Finset.expect_sub_distrib]
  apply hselect.trans
  change ‖𝔼 v ∈ integerBox length, (W.eval N poly (u v) - H (u v))‖ ≤ _
  have ht := norm_le_norm_sub_add
    (𝔼 v ∈ integerBox length, (W.eval N poly (u v) - H (u v)))
    (𝔼 v ∈ integerBox length, (F v - H₀))
  linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedTwistUniformAmbientBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

noncomputable def normalizedTwistAmbientRankInput {R : Type*} [Semiring R] (z : R) : R :=
  let Q := 2 * z + 4
  2 * Q * (2 * Q + 2) ^ 4 + (2 * Q + 2) ^ 4 + 4 * Q + 16

theorem normalizedTwistAmbient_error_budget {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    {L : ℝ≥0} (hL : (L : ℝ) ≤ Real.exp P) :
    let Q := 2 * max P E + 4
    let p := normalizedTwistAmbientRankInput (max P E)
    2 * Real.exp (-Q) + Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) +
      (L : ℝ) * Real.exp (-2 * Q) / 2 ≤ Real.exp (-E) := by
  dsimp only
  let Q := 2 * max P E + 4
  let p := normalizedTwistAmbientRankInput (max P E)
  have hz : 0 ≤ max P E := hP.trans (le_max_left _ _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPQ : P ≤ Q := by dsimp [Q]; linarith [le_max_left P E]
  have hEQ : E + 4 ≤ Q := by dsimp [Q]; linarith only [le_max_right P E, hE]
  have hp : 2 * Q * (2 * Q + 2) ^ 4 + Q ≤ p := by
    dsimp [p, normalizedTwistAmbientRankInput, Q]
    nlinarith [pow_nonneg (show 0 ≤ 2 * (2 * max P E + 4) + 2 by positivity) 4]
  have ht : Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) ≤ Real.exp (-Q) :=
    Real.exp_le_exp.mpr (by linarith)
  have hl : (L : ℝ) * Real.exp (-2 * Q) ≤ Real.exp (-Q) := by
    calc
      _ ≤ Real.exp Q * Real.exp (-2 * Q) :=
        mul_le_mul_of_nonneg_right (hL.trans (Real.exp_le_exp.mpr hPQ)) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he : 4 * Real.exp (-Q) ≤ Real.exp (-E) := by
    calc
      _ ≤ Real.exp 4 * Real.exp (-Q) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_nonneg _)
      _ = Real.exp (4 - Q) := by rw [← Real.exp_add]; rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  change 2 * Real.exp (-Q) + Real.exp (2 * Q * (2 * Q + 2) ^ 4 - p) +
    (L : ℝ) * Real.exp (-2 * Q) / 2 ≤ _
  linarith [Real.exp_pos (-Q)]

theorem exists_normalizedTwist_uniform_ambient_haar_budget (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      {P E Rrank : ℝ}, 0 ≤ P → 0 ≤ E →
      (Fintype.card X : ℝ) ≤ P → (Fintype.card (Σ j, J j) : ℝ) ≤ P →
      (L : ℝ) ≤ Real.exp P → (W.cover : ℝ) ≤ Real.exp P → (W.modulus : ℝ) ≤ Real.exp P →
      ∀ (N : X → ℕ),
      (∀ i, Real.exp ((max P E + A) ^ A) ≤ (N i : ℝ)) →
      Real.exp ((max P E + A) ^ A) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      ‖(𝔼 x ∈ integerBox N, W.eval N poly x) -
        (𝔼 x ∈ integerBox N, W.frozenSingleSiteHaarReference U ν
          (fun i => (x i : ZMod W.modulus)) (fun i => (x i : ℝ) / N i))‖ ≤
        Real.exp (-E) := by
  obtain ⟨C, hC, hcomp⟩ := exists_normalizedTwist_uniform_ambient_haar_comparison m
  let B : Polynomial ℕ := (normalizedTwistAmbientRankInput Polynomial.X + Polynomial.C C) ^ C +
    3 * (2 * Polynomial.X + 4) + 16
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget B
  refine ⟨A, hA, ?_⟩
  intro X _ _ J _ U ν _ _ poly hp hm periodCap coverCap L W P E Rrank
    hP hE hX hdim hL hcover hmod N hlarge hRrank hrank
  let z := max P E
  let Q := 2 * z + 4
  let p := normalizedTwistAmbientRankInput z
  have hz : 0 ≤ z := hP.trans (le_max_left _ _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hPQ : P ≤ Q := by dsimp [Q, z]; linarith [le_max_left P E]
  have hpQ : 3 * Q + 16 ≤ p := by
    change 3 * Q + 16 ≤ 2 * Q * (2 * Q + 2) ^ 4 + (2 * Q + 2) ^ 4 + 4 * Q + 16
    have hprod : 0 ≤ 2 * Q * (2 * Q + 2) ^ 4 := by positivity
    linarith [pow_nonneg (show 0 ≤ 2 * Q + 2 by positivity) 4]
  have hpFreq : (2 * Q + 2) ^ 4 ≤ p := by
    change (2 * Q + 2) ^ 4 ≤ 2 * Q * (2 * Q + 2) ^ 4 + (2 * Q + 2) ^ 4 + 4 * Q + 16
    have hprod : 0 ≤ 2 * Q * (2 * Q + 2) ^ 4 := by positivity
    linarith
  have hPp : P ≤ p := hPQ.trans (by linarith)
  have hb : (p + C) ^ C + 3 * Q + 16 ≤ (z + A) ^ A := by
    simpa [B, p, Q, normalizedTwistAmbientRankInput, Polynomial.eval₂_pow] using hbudget z hz
  have hpNonneg : 0 ≤ p := by linarith
  have hb' : (p + C) ^ C ≤ (z + A) ^ A := by linarith
  have h := hcomp U ν poly hp hm W (Real.exp_pos (-Q)) hQ (hdim.trans hPQ)
    (hL.trans (Real.exp_le_exp.mpr hPQ)) (by rw [Real.exp_neg, inv_inv]) hpQ hpFreq
    (hcover.trans (Real.exp_le_exp.mpr hPp)) (hmod.trans (Real.exp_le_exp.mpr hPQ)) N
    (hX.trans hPp) (fun i => (Real.exp_le_exp.mpr hb).trans (hlarge i))
    ((Real.exp_le_exp.mpr hb').trans hRrank) hrank
  exact h.trans (normalizedTwistAmbient_error_budget hP hE hL)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMajorCorrelationFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem uniform_majorPhase_correlation_eq
    {m d : ℕ} {X L : Type} [Fintype X] [DecidableEq X]
    [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (D : RationalFilteredNilmanifold L t e) (T : D.Niltest (fun _ : X => 1))
    (N : X → ℕ) (hN : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
    (g : integerBox N → ℂ) (heval : ∀ u, g u = T.eval u.val) :
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hN).correlation
      (fun u => majorPhaseSample J d poly Ψ c F β (fun _ => 1) u.val)
      (fun u => star (W.eval N poly u.val) * g u) =
    𝔼 u ∈ integerBox N,
      W.eval N poly u * majorPhaseSample J d poly Ψ c F β T.conjugate.eval u := by
  rw [← FiniteProbabilityWeights.uniformFinset_complexMean (integerBox N) hN]
  unfold FiniteProbabilityWeights.correlation FiniteProbabilityWeights.complexMean
  apply Finset.sum_congr rfl
  intro u _
  dsimp only
  rw [heval u]
  simp only [majorPhaseSample, Niltest.eval_conjugate, star_mul, star_star, mul_one]
  ring

attribute [local instance] NativeSampleModelFamily.lie NativeSampleModelFamily.algebra
  NativeSampleModelFamily.topology NativeSampleModelFamily.topologicalAdd
  NativeSampleModelFamily.continuousSMul NativeSampleModelFamily.hausdorff

theorem exists_native_major_correlation_family
    {m d t : ℕ} {X η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (N : X → ℕ) (hN : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : η → MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
    (g : η → integerBox N → ℂ) (p : ℝ) (hp : 2 ≤ p)
    (hη : (Fintype.card η : ℝ) ≤ p)
    (native : ∀ j, NativeSampleModel (fun _ : X => 1) t p
      (fun u : integerBox N => u.val) (g j))
    (hcorr : ∀ j, Real.exp (-p) ≤
      ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hN).correlation
        (fun u => majorPhaseSample J d poly Ψ c (F j) β (fun _ => 1) u.val)
        (fun u => star ((W j).eval N poly u.val) * g j u)‖) :
    ∃ common : NativeSampleModelFamily (fun _ : X => 1) t (productNiltestBudget p)
      (fun u : integerBox N => u.val) g,
      ∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u *
          majorPhaseSample J d poly Ψ c (F j) β (common.test j).conjugate.eval u‖ := by
  let common := NativeSampleModelFamily.ofModels native hp hη
  refine ⟨common, ?_⟩
  intro j
  rw [← uniform_majorPhase_correlation_eq J (W j) common.model (common.test j)
    N hN poly Ψ c (F j) β (g j) (common.eval j)]
  exact hcorr j

theorem exists_native_major_correlation_family_of_detections
    {m d t : ℕ} {X η : Type} [Fintype X] [DecidableEq X] [Fintype η]
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {Lip : ℝ≥0}
    (N : X → ℕ) (hN : (integerBox N).Nonempty)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (F : η → MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
    (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
    (p : ℝ) (hp : 2 ≤ p) (hη : (Fintype.card η : ℝ) ≤ p)
    (hdetected : ∀ j,
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
        (g : integerBox N → ℂ),
        Nonempty (NativeSampleModel (fun _ : X => 1) t p
          (fun u : integerBox N => u.val) g) ∧
        Real.exp (-p) ≤
          ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hN).correlation
            (fun u => majorPhaseSample J d poly Ψ c (F j) β (fun _ => 1) u.val)
            (fun u => star (W.eval N poly u.val) * g u)‖) :
    ∃ (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (g : η → integerBox N → ℂ)
      (common : NativeSampleModelFamily (fun _ : X => 1) t (productNiltestBudget p)
        (fun u : integerBox N => u.val) g),
      ∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u *
          majorPhaseSample J d poly Ψ c (F j) β (common.test j).conjugate.eval u‖ := by
  classical
  choose W g hnative hcorr using hdetected
  let native := fun j => Classical.choice (hnative j)
  obtain ⟨common, hcommon⟩ := exists_native_major_correlation_family J W N hN
    poly Ψ c F β g p hp hη native hcorr
  exact ⟨W, g, common, hcommon⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedFiniteForwardLaterWorkBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem preparedFiniteForward_local_shiftedPower_le_later_work
    (A C Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
    {x gainLog stageLog : ℝ} (hx : 0 ≤ x)
    (hg : gainLog ∈ Set.Icc 0 x) (hs : stageLog ∈ Set.Icc 0 x)
    (hA : 2 ≤ A) (hC : C ≤ A) (hn : 1 ≤ n) :
    let t := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant
      0 false x gainLog stageLog + preparedFiniteForwardWork A stageCountConstant 0 x
    (t + C) ^ C ≤ preparedFiniteForwardWork A stageCountConstant n x := by
  intro t
  have hcap : (t + C) ^ C ≤ preparedFiniteForwardCap A stageCountConstant 0 x := by
    simpa only [t, preparedFiniteForwardPairedSourcePrecision_model] using
      preparedFiniteForward_phase_cap A stageCountConstant 0 C hx hg hs hC
  have hnext : preparedFiniteForwardCap A stageCountConstant 0 x ≤
      preparedFiniteForwardParameter A stageCountConstant 1 x := by
    rw [preparedFiniteForwardParameter_succ]
    have hparameter := preparedFiniteForwardParameter_nonneg A stageCountConstant 0 hx
    have hbranch := preparedFiniteForwardBranch_nonneg A stageCountConstant 0 hx
    linarith only [hparameter, hbranch]
  have hlater := preparedFiniteForwardParameter_monotone A stageCountConstant hx hn
  have hwork := (preparedFiniteForward_model_scalar_bounds A stageCountConstant n 0 hA hx
    (by simpa only [Nat.cast_zero] using hx)).2.1
  exact hcap.trans (hnext.trans (hlater.trans hwork))

theorem exists_preparedFiniteForward_local_polynomial_le_later_work
    (Cbase : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (A Cdirect : ℕ) (stageCountConstant : ℕ → ℕ) (n : ℕ)
      {x gainLog stageLog f : ℝ},
      0 ≤ x → gainLog ∈ Set.Icc 0 x → stageLog ∈ Set.Icc 0 x → C ≤ A → 1 ≤ n →
      let t := preparedFiniteForwardPairedSourcePrecision A Cdirect stageCountConstant
        0 false x gainLog stageLog + preparedFiniteForwardWork A stageCountConstant 0 x
      f ∈ Set.Icc 0 ((t + Cbase) ^ Cbase) →
      P.eval₂ (Nat.castRingHom ℝ) f ≤ preparedFiniteForwardWork A stageCountConstant n x := by
  let Q := P.comp ((Polynomial.X + Polynomial.C Cbase) ^ Cbase)
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro A Cdirect stageCountConstant n x gainLog stageLog f hx hg hs hCA hn t hf
  have ht : 0 ≤ t := add_nonneg
    (preparedFiniteForwardPairedSourcePrecision_nonneg A Cdirect stageCountConstant 0 false hx hg hs)
    (preparedFiniteForwardWork_nonneg A stageCountConstant 0 hx)
  have heval : P.eval₂ (Nat.castRingHom ℝ) f ≤
      P.eval₂ (Nat.castRingHom ℝ) ((t + Cbase) ^ Cbase) := by
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.1 hf.2 k) (Nat.cast_nonneg _)
  have hbound : P.eval₂ (Nat.castRingHom ℝ) ((t + Cbase) ^ Cbase) ≤ (t + C) ^ C := by
    simpa [Q, Polynomial.eval₂_comp, Polynomial.eval₂_pow] using hpoly t ht
  exact heval.trans (hbound.trans
    (preparedFiniteForward_local_shiftedPower_le_later_work A C Cdirect stageCountConstant n
      hx hg hs (hC.trans hCA) hCA hn))

end Erdos3.VectorPolynomial

end

end OAI
end

