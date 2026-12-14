import Conjectures.Erdos.ProgressionsPort.G0135

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedFixedProduct
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "conditioned" => FiniteProbabilityWeights.condition
  (principalTupleWeights B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S))
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell

variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (rows : A → Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)

noncomputable def allocatedSupportedPhysicalJointPMF : PMF (∀ a, rows a → ℤ) :=
  (conditioned).toPMF.bind (fun y => dependentProductPMF (fun a =>
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
      (fun t : rows a => (t : Finset α)))
      (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2)))

variable (hselected : Function.Injective selected)
variable (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
  ⟨(selected a).1, Sum.inr (selected a).2⟩)

include hselected hgrid in
theorem allocatedSupportedPhysicalGrid_joint_law :
    allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected rows x =
      dependentProductPMF (fun a => allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell
        (selected a).1 (selected a).2 (rows a) x) := by
  let e (a : A) : LayerSamplerAxis I n := ⟨(selected a).1, Sum.inr (selected a).2⟩
  have he : Function.Injective e := by
    have hi : Function.Injective (fun z : (Σ j : Fin m, Fin (n j)) =>
        (⟨z.1, Sum.inr z.2⟩ : LayerSamplerAxis I n)) := by
      rintro ⟨j, i⟩ ⟨k, l⟩ h
      have hj : j = k := congrArg Sigma.fst h
      subst k
      have hsum : (Sum.inr i : I j ⊕ Fin (n j)) = Sum.inr l :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hl : i = l := Sum.inr.inj hsum
      subst l
      rfl
    exact hi.comp hselected
  let k (a : A) (y : ∀ b : B (e a), ∀ v : Fin (layerSamplerDegree I n (e a)),
      IntegerScalarCubeBox α (allocatedPrincipalSides B U basis S ⟨e a, b, v⟩)) : PMF (rows a → ℤ) :=
    (independentProductPMF (fun c : Option (B (e a)) =>
      allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2
        (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (e a) c))).map
      (fun c t => booleanCoefficient (fun _ : Finset α => c none) t +
        ∑ b, c (some b) * integerBooleanBlockJet (fun v i => (y b v i : ℤ)) t)
  have hpoint (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) :
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
        (fun t : rows a => (t : Finset α)))
        (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2) =
      k a (fun b v => y ⟨e a, b, v⟩) := by
    exact allocatedPhysicalGridJetPMF_principal B U basis hR hσ S (selected a).1 (selected a).2
      (hgrid a) x y (fun t : rows a => (t : Finset α))
  unfold allocatedSupportedPhysicalJointPMF allocatedSupportedPhysicalGridPMF
  simp_rw [hpoint]
  exact principalSupportedResidue_selected_kernels B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S) q r hcell e he k

include hselected hgrid in
theorem allocatedSupportedPhysicalGrid_joint_mass (z : ∀ a, rows a → ℤ) :
    (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected rows x z).toReal =
      ∏ a, (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell
        (selected a).1 (selected a).2 (rows a) x (z a)).toReal := by
  rw [allocatedSupportedPhysicalGrid_joint_law B U basis hR hσ S q r hcell selected rows x
    hselected hgrid, dependentProductPMF_apply, ENNReal.toReal_prod]

include hselected hgrid in
theorem allocatedSupportedPhysicalGrid_joint_scaled_mass (z : ∀ a, rows a → ℤ) :
    (∏ a, (basisAxisScale (basis (selected a).1) (selected a).2 : ℝ) ^ (rows a).card) *
      (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected rows x z).toReal =
      ∏ a, (basisAxisScale (basis (selected a).1) (selected a).2 : ℝ) ^ (rows a).card *
        (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell
          (selected a).1 (selected a).2 (rows a) x (z a)).toReal := by
  rw [allocatedSupportedPhysicalGrid_joint_mass B U basis hR hσ S q r hcell selected rows x
    hselected hgrid, Finset.prod_mul_distrib]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (rows : A → Finset (Finset α))

theorem allocatedJointGrid_site_approximation
    (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (scale : A → ℕ) (e : A → ScalarSiteExpansion.{uα,uα} (Finset α))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcap : ∀ a (x : G → IntegerScalarCubeBox α S.value) z,
      ‖((((scale a : ℝ) ^ (rows a).card) *
        (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell (selected a).1 (selected a).2
          (rows a) x z).toReal : ℝ) : ℂ)‖ ≤ C)
    (he : ∀ a (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
      (∀ t ∉ rows a, booleanCoefficient y t = 0) →
      ‖((((scale a : ℝ) ^ (rows a).card) *
        (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell (selected a).1 (selected a).2
          (rows a) x (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
        (e a).integerEval (scale a) y‖ ≤ uniformProductAccuracy (Fintype.card A) C δ) :
    ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → A → ℤ),
      (∀ a t, t ∉ rows a → booleanCoefficient (fun s => y s a) t = 0) →
      ‖((((∏ a, (scale a : ℝ) ^ (rows a).card)) *
        (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell selected rows x
          (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
        siteFamilyEval e y (fun s a => (y s a : ℝ) / scale a)‖ ≤ δ := by
  intro x y hy
  let g (a : A) : ℂ := ((scale a : ℝ) ^ (rows a).card *
    (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell (selected a).1 (selected a).2
      (rows a) x (fun t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ)
  have hprod := siteFamily_approximation e y (fun s a => (y s a : ℝ) / scale a) g
    (Fintype.card A) le_rfl hC hδ (fun a => hcap a x _) (fun a => he a x _ (hy a))
  have heq : ((((∏ a, (scale a : ℝ) ^ (rows a).card)) *
      (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell selected rows x
        (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) = ∏ a, g a := by
    rw [allocatedSupportedPhysicalGrid_joint_mass B U b hR hσ S q r hcell
      selected rows x hselected hgrid _, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [heq]
  exact hprod

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (Hchild : ℕ)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "radius" => blockJetScaleBound (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card Empty) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq in
theorem exists_forecastInactive_sliced_fixed_zero_axis_site_small_or_dense
    (c0 : ℤ) (hc0 : (constantLaw) c0 ≠ 0)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree)
    {δ : ℝ} (hδ : 0 < δ)
    (hreg : (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ ≤
        (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ}
    (hB : uniformSpectrumBlockCount j.val 1 degree ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let ζ := uniformBlockRetainedBias j.val 1 degree P V V ε
    let freq := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val 1 P V ζ)
    let cap := uniformSpectrumAbsoluteCap j.val 1 degree P V V
    let R0 := (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree) : ℝ) * R j
    let K := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R) j i (Nat.ceil ((q : ℝ) / δ)))
      (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
    ∀ {Q : ℝ}, 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (ε / (cap + 1))⁻¹ ≤ Real.exp Q →
      (CircleFourier.characterLipConstant * freq + 4 : ℝ≥0) ≤ Real.exp Q →
      (K : ℝ) ≤ Real.exp Q →
      (2 * (K : ℝ≥0) ^ 2 * (K : ℝ≥0) : ℝ≥0) ≤ Real.exp Q →
      ε⁻¹ ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{0,0} (Finset Empty),
      e.Bounds
        (max ((uniformSpectrumSizeConstant j.val 1 degree P V V /
          ε ^ max (majorArcSpectrumExponent j.val 1) (majorArcLengthExponent j.val * degree)) *
          Real.exp (4 * Q + 8)) (Real.exp (4 * Q + 8)))
        (max (uniformScaledRetainedDenominatorBound j.val 1 degree P V V ζ) 1)
        (max (cap * Real.exp (4 * Q + 8 + Q)) (Real.exp (4 * Q + 8 + Q)))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (z : ℤ),
        ‖(((height : ℝ) *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i Finset.univ
            (fun _ => c0) (fun _ => z)).toReal : ℝ) : ℂ) - e.integerEval height (fun _ => z)‖ ≤ 2 * ε := by
  intro V ζ freq cap R0 K Q hQ hRQ hεQ hLQ hKQ hKLQ hεinvQ
  have hrows (t : Finset Empty) (_ : t ∈ (Finset.univ : Finset (Finset Empty))) : t.card ≤ degree := by
    have ht : t = ∅ := Subsingleton.elim _ _
    simp only [ht, Finset.card_empty]
    omega
  have hB' : uniformSpectrumBlockCount j.val (Finset.univ : Finset (Finset Empty)).card
      (degree * (Finset.univ : Finset (Finset Empty)).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩) := by
    simpa using hB
  have hh := exists_forecastInactive_sliced_fixed_site_small_or_dense
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i δ P ε Finset.univ Hchild
    hδ hreg hsmall hgrid c0 hc0 hσ1 A hA hP hsP hstride hε hε1 hrows hB' (η := ε) (Q := Q)
  simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_empty, pow_zero,
    pow_one, Nat.cast_one, mul_one, one_mul, Nat.cast_zero, zero_add, one_pow] at hh
  obtain ⟨e, he, herr⟩ := hh hε hQ hRQ hεQ hLQ hKQ hKLQ hεinvQ
  refine ⟨e, he, ?_⟩
  intro z
  have hconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => z) t = z := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  have hcconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => c0) t = c0 := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  have hz := herr (fun _ => z) (by intro t ht; exact (ht (Finset.mem_univ t)).elim)
  simpa only [hconst, hcconst, two_mul] using hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable {A : Type*} [Fintype A]

include hq in
theorem exists_forecastInactive_sliced_fixed_product_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c0 : A → ℤ)
    (hc0 : ∀ a, allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n)
        ⟨(selected a).1, Sum.inr (selected a).2⟩ none) (c0 a) ≠ 0)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hδout : 0 < δout) (hQ : 0 ≤ Q) :
    let degree := fun a => (selected a).1.val + 1
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cap := fun a => uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((q : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    let R0 := fun a => (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (degree a)) : ℝ) *
      R (selected a).1
    let ε := uniformProductAccuracy (Fintype.card A) Cactual δout / 2
    let ζ := fun a => uniformBlockRetainedBias (selected a).1.val 1 (degree a) P (V a) (V a) ε
    let freq := fun a => Real.toNNReal (uniformScaledRetainedFrequencyBound (selected a).1.val 1 P (V a) (ζ a))
    (∀ a, max (cutoff a : ℝ) (cap a) ≤ Cactual) →
    (∀ a, R0 a + 1 / 4 ≤ Real.exp Q) →
    (∀ a, (ε / (cap a + 1))⁻¹ ≤ Real.exp Q) →
    (∀ a, (CircleFourier.characterLipConstant * freq a + 4 : ℝ≥0) ≤ Real.exp Q) →
    (∀ a, (cutoff a : ℝ) ≤ Real.exp Q) →
    (∀ a, (2 * (cutoff a : ℝ≥0) ^ 2 * (cutoff a : ℝ≥0) : ℝ≥0) ≤ Real.exp Q) →
    ε⁻¹ ≤ Real.exp Q →
    (∀ a, max ((uniformSpectrumSizeConstant (selected a).1.val 1 (degree a) P (V a) (V a) /
      ε ^ max (majorArcSpectrumExponent (selected a).1.val 1)
        (majorArcLengthExponent (selected a).1.val * degree a)) * Real.exp (4 * Q + 8))
      (Real.exp (4 * Q + 8)) ≤ Nt) →
    (∀ a, max (uniformScaledRetainedDenominatorBound (selected a).1.val 1 (degree a) P
      (V a) (V a) (ζ a)) 1 ≤ Vt) →
    (∀ a, max (cap a * Real.exp (4 * Q + 8 + Q)) (Real.exp (4 * Q + 8 + Q)) ≤ Ct) →
    (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4 : ℝ≥0) ≤ Lt →
    (∀ a, R0 a + 1 / 4 ≤ Ht) →
    ∃ e : A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ a, (e a).Bounds Nt Vt Ct Lt Ht) ∧
      ∀ z : A → ℤ,
        ‖(((∏ a, (height a : ℝ)) *
          (dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r
            H step c hH hsubset hcell (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty))
            (fun _ => c0 a)) (fun a _ => z a)).toReal : ℝ) : ℂ) -
          siteFamilyEval e (fun _ => z) (fun _ a => (z a : ℝ) / height a)‖ ≤ δout := by
  intro degree height denom torus V cap cutoff R0 ε ζ freq
    hactual hRQ hεQ hLQ hKQ hKLQ hεinvQ hNt hVt hCt hLt hHt
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec (Fintype.card A) hCactual hδout
  have hε : 0 < ε := half_pos hτ
  have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith
  have heach (a : A) := exists_forecastInactive_sliced_fixed_zero_axis_site_small_or_dense
    B U basis hR hσ S q hq r H step c hH hsubset hcell (selected a).1 (selected a).2 Hchild
    (c0 a) (hc0 a) (hgrid a) (hsmall a) hδ (hreg a) L hL P hP hsP (hstride a)
    (hB a) hε hε1 (hσ1 a) hQ (hRQ a) (hεQ a) (hLQ a) (hKQ a) (hKLQ a) hεinvQ
  choose e he herr using heach
  refine ⟨e, fun a => (he a).mono (hNt a) (hVt a) (hCt a) hLt (hHt a), ?_⟩
  intro z
  let g (a : A) : ℂ := (((height a : ℝ) *
    (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell
      (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty))
      (fun _ => c0 a) (fun _ => z a)).toReal : ℝ) : ℂ)
  have hg (a : A) : ‖g a‖ ≤ Cactual :=
    (forecastInactive_sliced_fixed_zero_axis_norm_le_small_or_dense B U basis hR hσ S q hq r
      H step c hH hsubset hcell (selected a).1 (selected a).2 δ P Hchild hδ (hreg a)
      (hsmall a) (hgrid a) L hL hP hsP (hstride a) (hB a) (c0 a) (z a)).trans (hactual a)
  have herr' (a : A) :
      ‖g a - (e a).eval (fun _ => z a) (fun _ => (z a : ℝ) / height a)‖ ≤
      uniformProductAccuracy (Fintype.card A) Cactual δout := by
    simpa only [ScalarSiteExpansion.integerEval, ε, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using herr a (z a)
  have hp' := siteFamily_approximation e (fun _ => z)
    (fun _ a => (z a : ℝ) / height a) g (Fintype.card A) le_rfl hCactual hδout hg herr'
  have hj : (((∏ a, (height a : ℝ)) *
      (dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r
        H step c hH hsubset hcell (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty))
        (fun _ => c0 a)) (fun a _ => z a)).toReal : ℝ) : ℂ) = ∏ a, g a := by
    rw [dependentProductPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
      Complex.ofReal_prod]
  rw [hj]
  exact hp'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedJointWindowIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (x : G → IntegerScalarCubeBox α S.value)
variable (P δ : ℝ)

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
local notation "accuracy" => allocatedGridFamilyAccuracy B rowFamily P δ

theorem allocatedJointPlateau_family_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (selected a) * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (z : ∀ a, (rows) a → ℤ) :
    ‖(((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
        (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal : ℝ) : ℂ) -
      ∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
        (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)‖ ≤ δ := by
  let f (a : A) : ℂ := (((axisN) a : ℝ) ^ ((rows) a).card *
    (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell
      (selected a).1 (selected a).2 ((rows) a) x (z a)).toReal : ℝ)
  let g (a : A) : ℂ := allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
    (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)
  obtain ⟨hε, hε1⟩ := allocatedGridFamilyAccuracy_spec B rowFamily hP hδ
  have hg (a : A) : ‖g a‖ ≤ allocatedGridFamilyCap B rowFamily P :=
    (allocatedBudgetedPlateauApproximation_norm_le B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize (hgrid a) (hgamma a)
      L hL P hcP hsP (hM a) ((rows) a) (hrows a) (hB a) accuracy (z a)).trans
      (allocatedGridPointCap_le_family B rowFamily hP (selected a))
  have herr (a : A) : ‖f a - g a‖ ≤ accuracy :=
    allocatedBudgetedPlateauApproximation_error B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize hcell (hgrid a) (hgamma a)
      L hL P hcP hsP (hM a) ((rows) a) (hrows a) (hB a) hε hε1 x (z a)
  have hp := norm_prod_sub_prod_le_uniform_accuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
    (Fintype.card_le_of_injective selected hselected)
    (allocatedGridFamilyCap_nonneg B rowFamily hP) hδ f g hg herr
  have hj : (((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
      (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal : ℝ) : ℂ) =
      ∏ a, f a := by
    rw [allocatedSupportedPhysicalGrid_joint_mass B U basis hR hσ S q r hcell
      selected (rows) x hselected hgrid z, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact (congrArg (fun v : ℂ => ‖v - ∏ a, g a‖) hj).trans_le hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (x : G → IntegerScalarCubeBox α S.value)
variable (P δ : ℝ)

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
local notation "accuracy" => allocatedGridFamilyAccuracy B rowFamily P δ

local notation "axisRadius" => fun a : A => allocatedNaturalSupportRadius (G := G) B α
  (Sigma.fst (selected a)) (Sigma.snd (selected a))

noncomputable def allocatedSelectedNaturalWindow : Finset (∀ a, (rows) a → ℤ) :=
  naturalScaleProductWindow (fun a => (rows) a) (axisRadius) (axisN)

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedSelectedNaturalWindow_outside (z : ∀ a, (rows) a → ℤ)
    (hz : z ∉ allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected) :
    ∃ a, ¬∀ t, |(z a t : ℝ)| ≤ (axisRadius) a * (axisN) a := by
  have hn : ¬∀ a, z a ∈ naturalScaleIntegerWindow ((rows) a) ((axisRadius) a) ((axisN) a) := by
    simpa only [allocatedSelectedNaturalWindow, mem_naturalScaleProductWindow_iff] using hz
  obtain ⟨a, ha⟩ := not_forall.mp hn
  exact ⟨a, fun h => ha (mem_naturalScaleIntegerWindow_of_bound _ _ _ h)⟩

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [DecidableEq α] in
include hR in
theorem allocatedSelectedNaturalWindow_card_le
    (hselected : Function.Injective selected)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a) :
    ((allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected).card : ℝ) ≤
      allocatedGridFamilyWindowVolume (G := G) B rowFamily *
        ∏ a, ((axisN) a : ℝ) ^ ((rows) a).card := by
  have hc := naturalScaleProductWindow_card_le (fun a => (rows) a) (axisRadius) (axisN)
    (fun a => allocatedNaturalSupportRadius_nonneg (G := G) B α (selected a).1 (selected a).2)
    (fun a => allocatedPrincipalGridScale_pos B U basis hR S (selected a).1 (selected a).2 (hactive a))
  simp only [Fintype.card_coe] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (allocatedSelectedWindowVolume_le (G := G) B rowFamily selected hselected) (by positivity))

theorem allocatedJointPhysical_zero_off_window
    (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (z : ∀ a, (rows) a → ℤ)
    (hz : z ∉ allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected) :
    allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z = 0 := by
  rw [allocatedSupportedPhysicalGrid_joint_law B U basis hR hσ S q r hcell
    selected (rows) x hselected hgrid, dependentProductPMF_apply]
  obtain ⟨a, ha⟩ := allocatedSelectedNaturalWindow_outside (G := G) B U basis rowFamily selected z hz
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (allocatedNaturalPhysicalPoint_zero_off_window B U basis hR hσ S
      (selected a).1 (selected a).2 (hactive a) q r hq hsize hcell (hgrid a)
      ((rows) a) (hrows a) x (z a) ha)

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedJointPlateau_zero_off_window
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (ε : ℝ) (M : A → ℕ) [∀ a, NeZero (M a)] (z : ∀ a, (rows) a → ℤ)
    (hz : z ∉ allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected) :
    (∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize P ε (M a) ((rows) a) (z a)) = 0 := by
  obtain ⟨a, ha⟩ := allocatedSelectedNaturalWindow_outside (G := G) B U basis rowFamily selected z hz
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (allocatedBudgetedPlateau_zero_off_window B U basis hR hσ S
      (selected a).1 (selected a).2 (hactive a) q r hq hsize P ε (M a) ((rows) a) (z a) ha)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (x : G → IntegerScalarCubeBox α S.value)
variable (P δ : ℝ)

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
noncomputable def allocatedGridL1PointTolerance : ℝ :=
  δ / (allocatedGridFamilyWindowVolume (G := G) B rowFamily + 1)

local notation "pointTolerance" => allocatedGridL1PointTolerance (G := G) B rowFamily δ
local notation "accuracy" => allocatedGridFamilyAccuracy B rowFamily P pointTolerance

omit [Fintype G] [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  [∀ a, DecidableEq (B a)] [DecidableEq α] in
theorem allocatedGridL1PointTolerance_spec (hδ : 0 < δ) :
    0 < pointTolerance ∧ pointTolerance * allocatedGridFamilyWindowVolume (G := G) B rowFamily ≤ δ := by
  have hV := allocatedGridFamilyWindowVolume_nonneg (G := G) B rowFamily
  have hp : 0 < pointTolerance := div_pos hδ (by linarith)
  refine ⟨hp, ?_⟩
  calc
    _ ≤ pointTolerance * (allocatedGridFamilyWindowVolume (G := G) B rowFamily + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = δ := by unfold allocatedGridL1PointTolerance; field_simp

theorem allocatedJointPlateau_family_l1_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (selected a) * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    : (∑' z : ∀ a, (rows) a → ℤ,
      ‖((allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal : ℂ) -
        (∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
          (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)) /
            ((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card : ℝ) : ℂ)‖) ≤ δ := by
  let N : ℝ := ∏ a, ((axisN) a : ℝ) ^ ((rows) a).card
  let f (z : ∀ a, (rows) a → ℤ) : ℂ :=
    (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal
  let g (z : ∀ a, (rows) a → ℤ) : ℂ :=
    ∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)
  let W := allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected
  have hN : 0 < N := Finset.prod_pos (fun a _ => pow_pos
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos B U basis hR S
      (selected a).1 (selected a).2 (hactive a))) _)
  have hτ := allocatedGridL1PointTolerance_spec (G := G) B rowFamily δ hδ
  have hpoint (z : ∀ a, (rows) a → ℤ) : ‖(N : ℂ) * f z - g z‖ ≤ pointTolerance := by
    have he := allocatedJointPlateau_family_error B U basis hR hσ S q r hcell rowFamily selected x P
      pointTolerance hP hτ.1 hselected hgrid hactive hgamma hq hsize L hL hcP hsP M hM hrows hB z
    simpa only [f, g, N, Complex.ofReal_mul] using he
  have hzero (z : ∀ a, (rows) a → ℤ) (hz : z ∉ W) : f z = 0 ∧ g z = 0 := by
    constructor
    · dsimp only [f]
      rw [allocatedJointPhysical_zero_off_window B U basis hR hσ S q r hcell
        rowFamily selected x hselected hgrid hactive hq hsize hrows z hz,
        ENNReal.toReal_zero, Complex.ofReal_zero]
    · exact allocatedJointPlateau_zero_off_window B U basis hR hσ S q r rowFamily selected P
        hactive hq hsize accuracy M z hz
  have hc : (W.card : ℝ) ≤ allocatedGridFamilyWindowVolume (G := G) B rowFamily * N :=
    allocatedSelectedNaturalWindow_card_le B U basis hR S rowFamily selected hselected hactive
  exact (finite_window_normalized_l1_error W f g hN hτ.1.le hc hzero hpoint).trans hτ.2

theorem allocatedJointPlateau_family_test_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (selected a) * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (test : (∀ a, (rows) a → ℤ) → ℂ) (htest : ∀ z, ‖test z‖ ≤ 1) :
    ‖∑' z : ∀ a, (rows) a → ℤ,
      (((allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal : ℂ) -
        (∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
          (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)) /
            ((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card : ℝ) : ℂ)) * test z‖ ≤ δ := by
  let N : ℝ := ∏ a, ((axisN) a : ℝ) ^ ((rows) a).card
  let f (z : ∀ a, (rows) a → ℤ) : ℂ :=
    (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x z).toReal
  let g (z : ∀ a, (rows) a → ℤ) : ℂ :=
    ∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)
  let W := allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected
  have hN : 0 < N := Finset.prod_pos (fun a _ => pow_pos
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos B U basis hR S
      (selected a).1 (selected a).2 (hactive a))) _)
  have hτ := allocatedGridL1PointTolerance_spec (G := G) B rowFamily δ hδ
  have hpoint (z : ∀ a, (rows) a → ℤ) : ‖(N : ℂ) * f z - g z‖ ≤ pointTolerance := by
    have he := allocatedJointPlateau_family_error B U basis hR hσ S q r hcell rowFamily selected x P
      pointTolerance hP hτ.1 hselected hgrid hactive hgamma hq hsize L hL hcP hsP M hM hrows hB z
    simpa only [f, g, N, Complex.ofReal_mul] using he
  have hzero (z : ∀ a, (rows) a → ℤ) (hz : z ∉ W) : f z = 0 ∧ g z = 0 := by
    constructor
    · dsimp only [f]
      rw [allocatedJointPhysical_zero_off_window B U basis hR hσ S q r hcell
        rowFamily selected x hselected hgrid hactive hq hsize hrows z hz,
        ENNReal.toReal_zero, Complex.ofReal_zero]
    · exact allocatedJointPlateau_zero_off_window B U basis hR hσ S q r rowFamily selected P
        hactive hq hsize accuracy M z hz
  have hc : (W.card : ℝ) ≤ allocatedGridFamilyWindowVolume (G := G) B rowFamily * N :=
    allocatedSelectedNaturalWindow_card_le B U basis hR S rowFamily selected hselected hactive
  exact (finite_window_normalized_test_error W f g test hN hτ.1.le hc hzero hpoint htest).trans hτ.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell

variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P ε : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

noncomputable def allocatedActivePlateauProduct (z : ((a : activeAxes) → CoefficientJetAxisRow (rowTypes) (Subtype.val (Subtype.val a)))) : ℂ :=
  ∏ a, allocatedActivePlateauAxis B U b hR hσ S rowSets q r hq hsize P ε M a (z a)

theorem allocatedActivePlateauProduct_zero
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (z : ((a : activeAxes) → CoefficientJetAxisRow (rowTypes) (Subtype.val (Subtype.val a)))) (hz : ∃ a, z a ∉ allocatedGridNaturalWindow B U b S rowSets a.val) :
    (∏ a, (laws a.val (z a)).toReal) = 0 ∧
      allocatedActivePlateauProduct B U b hR hσ S rowSets q r hq hsize P ε M z = 0 := by
  obtain ⟨a, ha⟩ := hz
  have h := allocatedActivePlateauAxis_zero B U b hR hσ S rowSets x q r hcell hq hsize P ε M hrows a (z a) ha
  exact ⟨Finset.prod_eq_zero (Finset.mem_univ a) h.1, Finset.prod_eq_zero (Finset.mem_univ a) h.2⟩

variable (δ : ℝ)
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))
local notation "accuracy" => allocatedGridFamilyAccuracy B (rowFamily) P δ

theorem allocatedActivePlateauProduct_error
    (hP : 1 ≤ P) (hδ : 0 < δ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (ig a.val) * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (z : ((a : activeAxes) → CoefficientJetAxisRow (rowTypes) (Subtype.val (Subtype.val a)))) :
    ‖(allocatedActiveNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a, (laws a.val (z a)).toReal : ℝ) : ℂ) -
      allocatedActivePlateauProduct B U b hR hσ S rowSets q r hq hsize P accuracy M z‖ ≤ δ := by
  obtain ⟨hε, hε1⟩ := allocatedGridFamilyAccuracy_spec B (rowFamily) hP hδ
  have ha (a : activeAxes) := allocatedActivePlateauAxis_estimates B U b hR hσ S rowSets x q r hcell
    hq hsize P accuracy M hgamma L hL hcP hsP hM hrows hB hε hε1 a (z a)
  let F (a : activeAxes) : ℂ := (((axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card *
    (laws a.val (z a)).toReal : ℝ) : ℂ)
  let H (a : activeAxes) : ℂ := allocatedActivePlateauAxis B U b hR hσ S rowSets q r hq hsize P accuracy M a (z a)
  have hH (a : activeAxes) : ‖H a‖ ≤ allocatedGridFamilyCap B (rowFamily) P :=
    (ha a).1.trans (allocatedGridPointCap_le_family B (rowFamily) hP (ig a.val))
  have herr := norm_prod_sub_prod_le_uniform_accuracy (Fintype.card (Σ j : Fin m, Fin (n j)))
    (Fintype.card_le_of_injective (fun a : activeAxes => ig a.val)
      ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective))
    (allocatedGridFamilyCap_nonneg B (rowFamily) hP) hδ F H hH (fun a => (ha a).2)
  have heq : (allocatedActiveNaturalVolume B U b S rowSets : ℂ) *
      ((∏ a, (laws a.val (z a)).toReal : ℝ) : ℂ) = ∏ a, F a := by
    unfold allocatedActiveNaturalVolume
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  exact (congrArg (fun v : ℂ => ‖v - ∏ a, H a‖) heq).trans_le herr

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ)

local notation "tuples" => principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)

variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (x : G → IntegerScalarCubeBox α S.value)
variable (P δ : ℝ)

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
local notation "pointTolerance" => allocatedGridL1PointTolerance (G := G) B rowFamily δ
local notation "accuracy" => allocatedGridFamilyAccuracy B rowFamily P pointTolerance

local notation "jointLaw" => fun y => dependentProductPMF (fun a : A =>
  integerMatrixImagePMF (boundedCoefficientJetMatrix
    (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
    (allocatedPhysicalCubeDirections B U basis S x y) ((Fin.val (Sigma.fst (selected a))) + 1)
    (fun t : (rows) a => (t : Finset α)))
    (allocatedLayerIntegerPMFs B U basis hR hσ S (Sigma.fst (selected a)) (Sigma.snd (selected a))))

noncomputable def allocatedJointNaturalVolume : ℝ :=
  ∏ a, ((axisN) a : ℝ) ^ ((rows) a).card

noncomputable def allocatedJointPhysicalKernel :
    PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S) →
      PMF (∀ a, (rows) a → ℤ) := jointLaw

noncomputable def allocatedJointPlateauProduct
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (z : ∀ a, (rows) a → ℤ) : ℂ :=
  ∏ a, allocatedBudgetedPlateauApproximation B U basis hR hσ S q r
    (selected a).1 (selected a).2 (hactive a) hq hsize P accuracy (M a) ((rows) a) (z a)

local notation "volumeN" => allocatedJointNaturalVolume (G := G) B U basis (R := R) rowFamily selected
local notation "kernel" => allocatedJointPhysicalKernel B U basis hR hσ S rowFamily selected x

theorem allocatedJointWindow_data_support
    (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hr : 0 < (tuples).mass (Finset.univ.filter (fun v => principalResidueLabel q v = r)))
    (v : ∀ a, (rows) a → ℤ)
    (hv : v ∉ allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected) :
    (((tuples).condition _ hr).toPMF.bind kernel) v = 0 ∧
      allocatedJointPlateauProduct B U basis hR hσ S q rowFamily selected P δ hactive hq hsize M r v = 0 := by
  constructor
  · exact allocatedJointPhysical_zero_off_window B U basis hR hσ S q r hr
      rowFamily selected x hselected hgrid hactive hq hsize hrows v hv
  · exact allocatedJointPlateau_zero_off_window B U basis hR hσ S q r rowFamily selected P
      hactive hq hsize accuracy M v hv

theorem allocatedJointWindow_data_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (selected a) * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hr : 0 < (tuples).mass (Finset.univ.filter (fun v => principalResidueLabel q v = r)))
    (v : ∀ a, (rows) a → ℤ) :
    ‖(volumeN : ℂ) * (((((tuples).condition _ hr).toPMF.bind kernel) v).toReal : ℂ) -
      allocatedJointPlateauProduct B U basis hR hσ S q rowFamily selected P δ hactive hq hsize M r v‖ ≤
      pointTolerance := by
  have hτ := (allocatedGridL1PointTolerance_spec (G := G) B rowFamily δ hδ).1
  have he := allocatedJointPlateau_family_error B U basis hR hσ S q r hr rowFamily selected x P
    pointTolerance hP hτ hselected hgrid hactive hgamma hq hsize L hL hcP hsP M hM hrows hB v
  unfold allocatedJointPhysicalKernel
  simpa only [allocatedSupportedPhysicalJointPMF, allocatedJointPlateauProduct,
    allocatedJointNaturalVolume, Complex.ofReal_mul] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) [NeZero q]

local notation "tuples" => principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)

variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (x : G → IntegerScalarCubeBox α S.value)
variable (P δ : ℝ)

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
local notation "pointTolerance" => allocatedGridL1PointTolerance (G := G) B rowFamily δ
local notation "accuracy" => allocatedGridFamilyAccuracy B rowFamily P pointTolerance

local notation "volumeN" => allocatedJointNaturalVolume (G := G) B U basis (R := R) rowFamily selected
local notation "kernel" => allocatedJointPhysicalKernel B U basis hR hσ S rowFamily selected x

theorem allocatedJointPlateau_residue_integral_error
    (hP : 1 ≤ P) (hδ : 0 < δ) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (M : A → ℕ) [∀ a, NeZero (M a)]
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (selected a) * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (z : Y → ∀ a, (rows) a → ℤ)
    (w : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q) → Y → ℂ)
    (hz : Measurable z) (hw : ∀ r, Measurable (w r))
    (hweight : ∀ r, 0 < (tuples).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)) →
      Integrable (fun y => if z y ∈ allocatedSelectedNaturalWindow (G := G) B U basis
        (R := R) rowFamily selected then ‖w r y‖ else 0) μ) :
    ‖(tuples).complexMean (fun v => ∫ y, w (principalResidueLabel q v) y *
        (((kernel v) (z y)).toReal : ℂ) ∂μ) -
      ((tuples).fiberLaw (principalResidueLabel q)).complexMean (fun r => ∫ y, w r y *
        allocatedJointPlateauProduct B U basis hR hσ S q rowFamily selected P δ
          hactive hq hsize M r (z y) ∂μ) / (volumeN : ℂ)‖ ≤
      (pointTolerance / volumeN) *
        ((tuples).fiberLaw (principalResidueLabel q)).mean (fun r => ∫ y,
          if z y ∈ allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected
          then ‖w r y‖ else 0 ∂μ) := by
  have hN : 0 < volumeN := by
    apply Finset.prod_pos
    intro a _
    exact pow_pos (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos B U basis hR S
      (selected a).1 (selected a).2 (hactive a))) _
  refine (tuples).conditional_window_weighted_integral_error
    (N := volumeN) (ε := pointTolerance) (principalResidueLabel q)
    kernel (allocatedSelectedNaturalWindow (G := G) B U basis (R := R) rowFamily selected)
    (allocatedJointPlateauProduct B U basis hR hσ S q rowFamily selected P δ hactive hq hsize M)
    μ z w hz hN hw ?_ ?_ hweight
  · intro r hr v hv
    exact allocatedJointWindow_data_support B U basis hR hσ S q rowFamily selected x P δ
      hselected hgrid hactive hq hsize M hrows r hr v hv
  · intro r hr v
    exact allocatedJointWindow_data_error B U basis hR hσ S q rowFamily selected x P δ
      hP hδ hselected hgrid hactive hgamma hq hsize L hL hcP hsP M hM hrows hB r hr v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPeriodicAmbientSiteExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable {M : ℕ} [NeZero M] (rows : Finset (Finset α)) (P : ℝ)

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "cap" => allocatedGridPointCap B P (Sigma.mk j i) rows
local notation "supportRadius" => allocatedNaturalSiteRadius (G := G) B j i rows

include hactive hq hsize in
theorem allocatedPhysicalGrid_normalized_norm_le
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : M = torus * scale) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
      (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ)‖ ≤
      cap + 1 := by
  have he := allocatedBudgetedPlateauApproximation_error B U basis hR hσ S q r j i
    hactive hq hsize hcell hgrid hgamma L hL P hcP hsP hM rows hrows hB
    (ε := 1) zero_lt_one le_rfl x z
  have hb := allocatedBudgetedPlateauApproximation_norm_le B U basis hR hσ S q r j i
    hactive hq hsize hgrid hgamma L hL P hcP hsP hM rows hrows hB 1 z
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (((scale : ℝ) ^ rows.card *
      (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x z).toReal : ℝ) : ℂ)
    (allocatedBudgetedPlateauApproximation B U basis hR hσ S q r j i hactive hq hsize P 1 M rows z) 0
  simp only [sub_zero] at ht
  exact (ht.trans (add_le_add he hb)).trans_eq (add_comm _ _)

variable (ε : ℝ)
local notation "bias" => positiveModerateRetainedBias j.val rows.card ((layerTailDegree m + 2) * rows.card)
  P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) ε
local notation "spectrum" => positiveModerateSpectrumCover rows M j.val P (torus : ℝ) S.value bias
local notation "freq" => Real.toNNReal (positiveRetainedFrequencyBound j.val rows.card P (torus : ℝ) bias)

include hactive hq hsize in
theorem exists_allocated_scalar_site_expansion
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value) (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : M = torus * scale) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card ((layerTailDegree m + 2) * rows.card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : supportRadius + 1 / 4 ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        ((Finset.card spectrum) * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (positiveRetainedDenominatorBound j.val rows.card ((layerTailDegree m + 2) * rows.card)
          P (torus : ℝ) ((2 * (torus : ℝ)) ^ rows.card) bias)
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (supportRadius + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε + δ := by
  obtain ⟨D, hD, hDb, N, _, hcard, β, f, hβ, hf, hLf, hsupp, he⟩ :=
    exists_allocated_supported_site_approximation B U basis hR hσ S q r j i hactive hq hsize rows P ε
      hcell hgrid hgamma L hL hcP hsP hM hrows hB hε hε1 hδ hQ hHQ hδQ hLQ
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α spectrum N
      period := fun k => D k.1
      coefficient := β
      factor := f }
  refine ⟨e, ⟨hcard, ?_, ?_, hβ, hf, hLf, hsupp⟩, ?_⟩
  · exact fun k => hD k.1
  · exact fun k => hDb k.1 k.1.property
  · exact fun x y hy => (he x y hy).1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (rowFamily : (Σ j : Fin m, Fin (n j)) → Finset (Finset α))
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (P δ Q : ℝ)
variable (M : A → ℕ) [∀ a, NeZero (M a)]

local notation "rows" => fun a : A => rowFamily (selected a)
local notation "axisK" => fun a : A => basisAxisScale (basis (Sigma.fst (selected a))) (Sigma.snd (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U basis (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "axisGamma" => fun a : A => principalProfileSize (R (Sigma.fst (selected a)))
  (Finset.card (layerIntegerPrincipalSlots (G := G) B (Sigma.fst (selected a)) (Sigma.snd (selected a))))
local notation "torus" => fun a : A => allocatedGridTorusFactor B α (selected a)
local notation "cap" => fun a : A => allocatedGridPointCap B P (selected a) ((rows) a)
local notation "trueCap" => allocatedGridFamilyCap B rowFamily P + 1
local notation "accuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap δ
local notation "halfAccuracy" => accuracy / 2
local notation "bias" => fun a : A => positiveModerateRetainedBias (Fin.val (Sigma.fst (selected a)))
  (Finset.card ((rows) a)) ((layerTailDegree m + 2) * (Finset.card ((rows) a))) P ((torus) a : ℝ)
  ((2 * ((torus) a : ℝ)) ^ (Finset.card ((rows) a))) halfAccuracy
local notation "spectrum" => fun a : A => positiveModerateSpectrumCover ((rows) a) (M a)
  (Fin.val (Sigma.fst (selected a))) P ((torus) a : ℝ) S.value ((bias) a)
local notation "freq" => fun a : A => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (selected a))) (Finset.card ((rows) a)) P ((torus) a : ℝ) ((bias) a))
local notation "radius" => fun a : A => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (selected a)) (Sigma.snd (selected a)) ((rows) a)

theorem exists_allocated_joint_site_expansion
    (hP : 1 ≤ P) (hδ : 0 < δ) (hQ : 0 ≤ Q) (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hactive : ∀ a, S.value ^ ((selected a).1.val + 1) < (axisK) a)
    (hgamma : ∀ a, (axisGamma) a ≤ S.value)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * (axisN) a)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hHQ : ∀ a, (radius) a + 1 / 4 ≤ Real.exp Q)
    (hδQ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ∀ a, ((CircleFourier.characterLipConstant * (((rows) a).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ e : A → ScalarSiteExpansion.{uα,uα} (Finset α),
      (∀ a, (e a).Bounds
        ((Finset.card ((spectrum) a)) * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (positiveRetainedDenominatorBound (selected a).1.val ((rows) a).card
          ((layerTailDegree m + 2) * ((rows) a).card) P ((torus) a : ℝ)
          ((2 * ((torus) a : ℝ)) ^ ((rows) a).card) ((bias) a))
        ((cap) a * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) ((radius) a + 1 / 4)) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → A → ℤ),
        (∀ a t, t ∉ (rows) a → booleanCoefficient (fun s => y s a) t = 0) →
        ‖(((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
            (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x
              (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
          siteFamilyEval e y (fun s a => (y s a : ℝ) / (axisN) a)‖ ≤ δ := by
  have hcap : 0 ≤ trueCap := by
    have hc := allocatedGridFamilyCap_nonneg B rowFamily hP
    linarith
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec
    (Fintype.card (Σ j : Fin m, Fin (n j))) hcap hδ
  have hhalf : 0 < halfAccuracy := half_pos hτ
  have hhalf1 : halfAccuracy ≤ 1 := by linarith
  have heach (a : A) := exists_allocated_scalar_site_expansion B U basis hR hσ S q r
    (selected a).1 (selected a).2 (hactive a) hq hsize ((rows) a) P halfAccuracy hcell (hgrid a)
    (hgamma a) L hL hcP hsP (hM a) (hrows a) (hB a) hhalf hhalf1
    hhalf hQ (hHQ a) (hδQ a) (hLQ a)
  choose e hb he using heach
  refine ⟨e, hb, ?_⟩
  intro x y hy
  let g (a : A) : ℂ := (((axisN) a : ℝ) ^ ((rows) a).card *
    (allocatedSupportedPhysicalGridPMF B U basis hR hσ S q r hcell (selected a).1 (selected a).2
      ((rows) a) x (fun t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ)
  have hg (a : A) : ‖g a‖ ≤ trueCap := by
    apply (allocatedPhysicalGrid_normalized_norm_le B U basis hR hσ S q r
      (selected a).1 (selected a).2 (hactive a) hq hsize ((rows) a) P hcell (hgrid a)
      (hgamma a) L hL hcP hsP (hM a) (hrows a) (hB a) x _).trans
    exact add_le_add (allocatedGridPointCap_le_family B rowFamily hP (selected a)) (le_rfl : (1 : ℝ) ≤ 1)
  have herr (a : A) : ‖g a - (e a).eval (fun s => y s a) (fun s => (y s a : ℝ) / (axisN) a)‖ ≤
      accuracy := by
    have h := he a x (fun s => y s a) (hy a)
    simpa only [ScalarSiteExpansion.integerEval, g, add_halves] using h
  have hp := siteFamily_approximation e y (fun s a => (y s a : ℝ) / (axisN) a) g
    (Fintype.card (Σ j : Fin m, Fin (n j))) (Fintype.card_le_of_injective selected hselected)
    hcap hδ hg herr
  have hj : (((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
      (allocatedSupportedPhysicalJointPMF B U basis hR hσ S q r hcell selected (rows) x
        (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) = ∏ a, g a := by
    rw [allocatedSupportedPhysicalGrid_joint_mass B U basis hR hσ S q r hcell
      selected (rows) x hselected hgrid _, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [hj]
  exact hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))

theorem allocatedActiveSiteApproximation_error
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) {ε : ℝ}
    (he : ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → activeAxes → ℤ),
      (∀ a t, t ∉ rowSets (ig a.val).1 → booleanCoefficient (fun s => y s a) t = 0) →
      ‖(((∏ a : activeAxes, (axisN a.val : ℝ) ^ (rowSets (ig a.val).1).card) *
          (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell
            (fun a : activeAxes => ig a.val) (fun a => rowSets (ig a.val).1) x
            (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
        siteFamilyEval e y (fun s a => (y s a : ℝ) / axisN a.val)‖ ≤ ε)
    (x : G → IntegerScalarCubeBox α S.value)
    (z : (a : activeAxes) → CoefficientJetAxisRow (rowTypes) a.val.val) :
    ‖(allocatedActiveNaturalVolume B U b S rowSets : ℂ) *
        ((∏ a : activeAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell
          a.val (z a)).toReal : ℝ) : ℂ) -
      allocatedActiveSiteApproximation B U b S rowSets e z‖ ≤ ε := by
  let y := allocatedActiveSiteValues B U b S rowSets z
  have hc (a : activeAxes) (t : rowSets (ig a.val).1) :
      booleanCoefficient (fun s => y s a) t.val =
        allocatedGridIntegerValues B U b S rowSets a.val (z a) t :=
    integerBooleanSitesFromRows_coefficient_mem _ _ t
  have hy (a : activeAxes) (t : Finset α) (ht : t ∉ rowSets (ig a.val).1) :
      booleanCoefficient (fun s => y s a) t = 0 :=
    integerBooleanSitesFromRows_coefficient_outside _ _ t ht
  have hmass : (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell
      (fun a : activeAxes => ig a.val) (fun a => rowSets (ig a.val).1) x
      (fun a t => booleanCoefficient (fun s => y s a) t)).toReal =
      ∏ a : activeAxes, (allocatedSupportedGridJetPMF B U b hR hσ S x (rows) q r hcell a.val (z a)).toReal := by
    rw [allocatedSupportedPhysicalGrid_joint_mass B U b hR hσ S q r hcell
      (fun a : activeAxes => ig a.val) (fun a => rowSets (ig a.val).1) x
      ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective)
      (fun a => allocatedGridIntegerAxis_grid B U b S a.val)]
    apply Finset.prod_congr rfl
    intro a _
    rw [allocatedSupportedGridJetPMF_integer B U b hR hσ S rowSets x q r hcell]
    apply congrArg (fun v : rowSets (ig a.val).1 → ℤ =>
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell
        (ig a.val).1 (ig a.val).2 (rowSets (ig a.val).1) x v).toReal)
    funext t
    exact hc a t
  have h := he x y hy
  rw [hmass, Complex.ofReal_mul] at h
  exact h

variable (P ε Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap ε / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B α (ig (Subtype.val a)))
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "spectrum" => (fun a : activeAxes => positiveModerateSpectrumCover (rowSets (Sigma.fst (ig (Subtype.val a)))) (M a)
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) P ((torus) a : ℝ) S.value ((bias) a))

noncomputable def allocatedActiveSiteBounds
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α)) : Prop :=
  ∀ a, (e a).Bounds
    (Finset.card ((spectrum) a) * Real.exp (Fintype.card (Finset α) * (4 * Λ + 8)))
    (positiveRetainedDenominatorBound (ig a.val).1.val (rowSets (ig a.val).1).card
      ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) P ((torus) a : ℝ)
      ((2 * ((torus) a : ℝ)) ^ (rowSets (ig a.val).1).card) ((bias) a))
    (allocatedGridPointCap B P (ig a.val) (rowSets (ig a.val).1) *
      Real.exp (Fintype.card (Finset α) * (4 * Λ + 8) + Λ))
    (⟨Real.exp (1 + 6 * Λ + 12), Real.exp_nonneg _⟩ + 4)
    (allocatedNaturalSiteRadius (G := G) B (ig a.val).1 (ig a.val).2 (rowSets (ig a.val).1) + 1 / 4)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "gridAxes" => {a // allocatedGridAxis (I := I) U b S.value a}
local notation "activeAxes" => {a : gridAxes // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

def allocatedGridRowFromIntegerValues (a : gridAxes) (z : rowSets (ig a).1 → ℤ) :
    CoefficientJetAxisRow (rowTypes) a.val := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · exact z

omit [Fintype α] [DecidableEq α] in
theorem allocatedGridIntegerValues_fromValues (a : gridAxes) (z : rowSets (ig a).1 → ℤ) :
    allocatedGridIntegerValues B U b S rowSets a (allocatedGridRowFromIntegerValues B U b S rowSets a z) = z := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

omit [Fintype α] [DecidableEq α] in
theorem allocatedGridRowFromIntegerValues_inverse (a : gridAxes)
    (z : CoefficientJetAxisRow (rowTypes) a.val) :
    allocatedGridRowFromIntegerValues B U b S rowSets a (allocatedGridIntegerValues B U b S rowSets a z) = z := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · rfl

noncomputable def allocatedActiveRowsFromSites (y : Finset α → activeAxes → ℤ)
    (a : activeAxes) : CoefficientJetAxisRow (rowTypes) a.val.val :=
  allocatedGridRowFromIntegerValues B U b S rowSets a.val
    (fun t => booleanCoefficient (fun s => y s a) t.val)

theorem allocatedActiveSiteValues_rowsFromSites (y : Finset α → activeAxes → ℤ)
    (hy : ∀ a t, t ∉ rowSets (ig a.val).1 → booleanCoefficient (fun s => y s a) t = 0) :
    allocatedActiveSiteValues B U b S rowSets (allocatedActiveRowsFromSites B U b S rowSets y) = y := by
  funext s a
  unfold allocatedActiveSiteValues allocatedActiveRowsFromSites
  rw [allocatedGridIntegerValues_fromValues]
  exact congrFun (integerBooleanSitesFromRows_eq (rowSets (ig a.val).1) (fun s => y s a) (hy a)) s

theorem allocatedActiveSiteApproximation_rowsFromSites
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (y : Finset α → activeAxes → ℤ)
    (hy : ∀ a t, t ∉ rowSets (ig a.val).1 → booleanCoefficient (fun s => y s a) t = 0) :
    allocatedActiveSiteApproximation B U b S rowSets e (allocatedActiveRowsFromSites B U b S rowSets y) =
      siteFamilyEval e y (fun s a => (y s a : ℝ) / axisN a.val) := by
  unfold allocatedActiveSiteApproximation
  rw [allocatedActiveSiteValues_rowsFromSites B U b S rowSets y hy]

theorem allocatedActiveSiteApproximation_affine
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    {K : Type*} [Fintype K]
    (root : activeAxes → K → ℤ) (dirs : activeAxes → Matrix α K ℤ)
    (c : ∀ a : activeAxes, BoundedCoefficientExponent K ((ig a.val).1.val + 1) → ℤ)
    (hrows : ∀ (j : Fin m) (t : Finset α), t.card ≤ j.val + 1 → t ∈ rowSets j) :
    let y := fun s a => (boundedSiteMatrix ((ig a.val).1.val + 1)
      (integerAffineCube (root a) (dirs a)) *ᵥ c a) s
    allocatedActiveSiteApproximation B U b S rowSets e (allocatedActiveRowsFromSites B U b S rowSets y) =
      siteFamilyEval e y (fun s a => (y s a : ℝ) / axisN a.val) := by
  dsimp only
  apply allocatedActiveSiteApproximation_rowsFromSites B U b S rowSets e
  intro a
  exact bounded_affine_site_coefficients_outside_rows (root a) (dirs a) ((ig a.val).1.val + 1)
    (rowSets (ig a.val).1) (hrows (ig a.val).1) (c a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} {A S : Type*} [Fintype A]
variable (e : A → ScalarSiteExpansion S) (selected : A → Σ j : Fin m, Fin (n j))

local notation "ambient" => JetAmbientIndex (fun _ : Fin m => Unit) J
local notation "scale" => (fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a)))

theorem exists_allocated_periodic_ambient_site_factor (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (D : ℝ≥0) (hD : ∀ a, V a ≤ D)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (k : ∀ a, (e a).Term) (s : S) :
    ∃ g : (A → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
      LipschitzWith (4 * max ((((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)))) (2 * D)) g ∧
      (∀ z, ‖g z‖ ≤ 4) ∧
      ∀ (y : A → ℤ) (v : ambient → ℝ), (∀ i, |v i| ≤ 1 / 4) →
        g ((fun a => (((y a : ℝ) / (e a).period (k a) : ℝ) : UnitAddCircle)),
          (fun i => (v i : UnitAddCircle))) =
        allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
          (fun a => (y a : ZMod ((e a).period (k a))))
          (allocatedFullAmbientSiteCoordinates (R := R) U b o v) := by
  let : ∀ a, NeZero ((e a).period (k a)) := fun a => ⟨((h a).period_pos (k a)).ne'⟩
  let F := fun (r : ∀ a, ZMod ((e a).period (k a))) (v : ambient → ℝ) =>
    allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r
      (allocatedFullAmbientSiteCoordinates (R := R) U b o v)
  have hF (r : ∀ a, ZMod ((e a).period (k a))) :=
    ((allocatedFullGridSiteFactor_bounds B U b e selected hR h Q hQ k s r).2).comp
      (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK)
  have hb (r : ∀ a, ZMod ((e a).period (k a))) (v : ambient → ℝ) : ‖F r v‖ ≤ 1 :=
    (allocatedFullGridSiteFactor_bounds B U b e selected hR h Q hQ k s r).1 _
  obtain ⟨g, hg, hgb, hgv⟩ := exists_residue_quarter_extension (fun a => (e a).period (k a))
    D ((((Fintype.card A * L) * Q) * (K * ∑ j, Cforward j * Fintype.card (J j))))
    (fun a => ((h a).period_le (k a)).trans (hD a)) F hF hb
  refine ⟨g, hg, hgb, ?_⟩
  intro y v hv
  have hvalue := hgv (fun a => (y a : ZMod ((e a).period (k a)))) v hv
  change g ((fun a => ZMod.toAddCircle (y a : ZMod ((e a).period (k a)))),
    fun i => (v i : UnitAddCircle)) = F (fun a => (y a : ZMod ((e a).period (k a)))) v at hvalue
  simpa only [ZMod.toAddCircle_intCast] using hvalue

theorem allocatedPeriodicAmbientSiteFactor_chart (hR : ∀ j, 0 < R j)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (k : ∀ a, (e a).Term) (s : S)
    (g : (A → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ)
    (hg : ∀ (y : A → ℤ) (v : ambient → ℝ), (∀ i, |v i| ≤ 1 / 4) →
      g ((fun a => (((y a : ℝ) / (e a).period (k a) : ℝ) : UnitAddCircle)),
        (fun i => (v i : UnitAddCircle))) =
      allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
        (fun a => (y a : ZMod ((e a).period (k a))))
        (allocatedFullAmbientSiteCoordinates (R := R) U b o v))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (z : MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) :
    g ((fun a => (((((z.1 (selected a).1).2 (selected a).2 () : ℤ) : ℝ) /
          (e a).period (k a) : ℝ) : UnitAddCircle)),
        coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z)) =
      siteFamilyFactor e k s
        (fun a => ((z.1 (selected a).1).2 (selected a).2 () : ZMod ((e a).period (k a))))
        (fun a => (((z.1 (selected a).1).2 (selected a).2 () : ℤ) : ℝ) / (scale) a) := by
  rw [coveredJetAmbientTorus_chart U b hb o bW d z]
  have hsmall : ∀ i, |mixedJetAmbientPoint U b o z.1 i| ≤ 1 / 4 := by
    rintro ⟨j, t, i⟩
    exact (hz j (Set.mem_univ j) t (Set.mem_univ t)).1 i
  rw [hg _ _ hsmall, allocatedFullAmbientSiteCoordinates_point,
    allocatedFullGridSiteFactor_point B U b e selected hR k s]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem lipschitz_complex_div_four {X : Type*} [PseudoMetricSpace X]
    (f : X → ℂ) (K : ℝ≥0) (hf : LipschitzWith (4 * K) f) :
    LipschitzWith K (fun x => f x / 4) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_div, norm_div]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  have h := hf.dist_le_mul x y
  simp only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] at h
  nlinarith only [h]

theorem complex_div_four_norm_le {z : ℂ} (hz : ‖z‖ ≤ 4) : ‖z / 4‖ ≤ 1 := by
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [norm_div, h4]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa using hz)

theorem four_scaled_product_identity {S : Type*} [Fintype S] (c : ℂ) (f : S → ℂ) :
    ((4 : ℂ) ^ Fintype.card S * c) * (∏ s, f s / 4) = c * ∏ s, f s := by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  have h4 : (4 : ℂ) ^ Fintype.card S ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4]

attribute [local instance] ScalarSiteExpansion.termFinite

noncomputable def periodicAmbientSiteCoefficient {A S : Type*} [Fintype A] [Fintype S]
    (e : A → ScalarSiteExpansion S) (k : ∀ a, (e a).Term) : ℂ :=
  (4 : ℂ) ^ Fintype.card S * siteFamilyCoefficient e k

theorem periodicAmbientSiteCoefficient_bound {A S : Type*} [Fintype A] [Fintype S]
    (e : A → ScalarSiteExpansion S) {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a)) :
    (∑ k, ‖periodicAmbientSiteCoefficient e k‖) ≤ (4 : ℝ) ^ Fintype.card S * ∏ a, C a := by
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  simp only [periodicAmbientSiteCoefficient, norm_mul, norm_pow, h4, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (siteFamily_coefficient_le e h) (by positivity)

namespace VectorPolynomial

open Module

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} {A S : Type*} [Fintype A] [Fintype S]
variable (e : A → ScalarSiteExpansion S) (selected : A → Σ j : Fin m, Fin (n j))

local notation "ambient" => JetAmbientIndex (fun _ : Fin m => Unit) J
local notation "scale" => (fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a)))

theorem exists_allocated_periodic_ambient_site_expansion (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (D : ℝ≥0) (hD : ∀ a, V a ≤ D)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] :
    ∃ g : (∀ a, (e a).Term) → S → (A → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
      (∀ k s, LipschitzWith (max ((((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)))) (2 * D)) (g k s) ∧
        ∀ p, ‖g k s p‖ ≤ 1) ∧
      ∀ z : S → MixedCoveredJetSource I (fun _ : Fin m => Unit) E n d,
        (∀ s, z s ∈ mixedCoveredJetRegion U o b d
          (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) →
        (∑ k, periodicAmbientSiteCoefficient e k * ∏ s,
          g k s ((fun a => (↑((((z s).1 (selected a).1).2 (selected a).2 () : ℝ) /
              (e a).period (k a)) : UnitAddCircle)),
            coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d (z s)))) =
        siteFamilyEval e (fun s a => ((z s).1 (selected a).1).2 (selected a).2 ())
          (fun s a => ((((z s).1 (selected a).1).2 (selected a).2 () : ℤ) : ℝ) / (scale) a) := by
  have heach (k : ∀ a, (e a).Term) (s : S) :=
    exists_allocated_periodic_ambient_site_factor B U b e selected hR h Q hQ D hD o Cforward hforward K hK k s
  choose raw hLip hNorm hValue using heach
  let g := fun k s p => raw k s p / 4
  refine ⟨g, ?_, ?_⟩
  · intro k s
    exact ⟨lipschitz_complex_div_four (raw k s) _ (hLip k s),
      fun p => complex_div_four_norm_le (hNorm k s p)⟩
  · intro z hz
    have hv (k : ∀ a, (e a).Term) (s : S) :=
      allocatedPeriodicAmbientSiteFactor_chart B U b e selected hR o k s (raw k s) (hValue k s)
        hb bW d (z s) (hz s)
    dsimp only [g]
    simp_rw [hv]
    unfold siteFamilyEval periodicAmbientSiteCoefficient
    apply Finset.sum_congr rfl
    intro k _
    exact four_scaled_product_identity (siteFamilyCoefficient e k) _

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActivePlateauAverage
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
variable (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "density" => allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "weight" => allocatedGridWindowWeight B U b S O selected W laws
local notation "χ" => allocatedChartGridMultiplier B U b S O hb o bW d weight
local notation "profile" => allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "massBound" => (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
  ite (selected a) (Nat.cast (Finset.card (W a)) : ℝ) 1) *
  ((C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
    (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a)))
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
    (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
    (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)

local notation "longBound" => (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
  (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))

noncomputable def allocatedSelectedConditionalError (g : ((a : {a : {a // grid a} // selected a}) →
  CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ) (N : ℝ)
    (z : EuclideanJetLayers U O) : ℂ :=
  ((FiniteProbabilityWeights.condition
    (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
      (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
    allocatedComplexGridMultiplier B U b S O hb o bW d
      (allocatedSelectedGridExtension B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell selected g N) z *
        (profile z : ℂ)

include hf hT hs hC hCf hfb hm in
theorem allocatedSelectedConditionalError_bound
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : ((a : {a : {a // grid a} // selected a}) →
  CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ) {N ε V : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hzero : ∀ z : ((a : {a : {a // grid a} // selected a}) →
  CoefficientJetAxisRow O (Subtype.val (Subtype.val a))), (∃ a, z a ∉ W a.val) →
      (∏ a, (laws a.val (z a)).toReal) = 0 ∧ g z = 0)
    (he : ∀ z : ((a : {a : {a // grid a} // selected a}) →
  CoefficientJetAxisRow O (Subtype.val (Subtype.val a))), ‖(N : ℂ) * ((∏ a, (laws a.val (z a)).toReal : ℝ) : ℂ) - g z‖ ≤ ε)
    (hcard : (∏ a : {a // grid a}, if selected a then ((W a).card : ℝ) else 1) ≤ V * N) :
    Integrable (allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell selected f g N) haar ∧
      (∫ z, ‖allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell selected f g N z‖ ∂haar) ≤
        (ε * V) * longBound := by
  have herror := allocatedSelectedGridExtension_error B U b hR hσ S x rows q
    (principalResidueLabel q y₀) hcell selected W g hN hzero he
  have hmeas := allocatedSelectedGridExtension_measurable B U b hR hσ S x rows q
    (principalResidueLabel q y₀) hcell selected g N
  have h := allocatedConditionalProfile_haar_error B U b hR hσ S x rows hb o bW d ν q y₀ hcell
    selected W f hf hT hs hC hCf hfb hm hperiod _ hmeas (div_nonneg hε hN.le) herror
  refine ⟨h.1, h.2.trans ?_⟩
  apply selectedWindow_volume_cancel hN hε _ hcard
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P δ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedGridL1PointTolerance (G := G) B (rowFamily) δ
local notation "accuracy" => allocatedGridFamilyAccuracy B (rowFamily) P pointTolerance
local notation "approximation" => allocatedActivePlateauProduct B U b hR hσ S rowSets q
  (principalResidueLabel q y₀) hq hsize P accuracy M
local notation "difference" => allocatedSelectedConditionalError B U b hR hσ S x (rows) hb o bW d q y₀ hcell
  active f approximation volumeN
local notation "longBound" => (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
  (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))

include hf hT hs hC hCf hfb hm in
theorem allocatedActivePlateau_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hP : 1 ≤ P) (hδ : 0 < δ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (ig a.val) * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    Integrable difference haar ∧ (∫ z, ‖difference z‖ ∂haar) ≤ δ * longBound := by
  have ht := allocatedGridL1PointTolerance_spec (G := G) B (rowFamily) δ hδ
  have he := allocatedActivePlateauProduct_error B U b hR hσ S rowSets x q
    (principalResidueLabel q y₀) hcell hq hsize P M pointTolerance hP ht.1
    hgamma L hL hcP hsP hM hrows hB
  have hz := allocatedActivePlateauProduct_zero B U b hR hσ S rowSets x q
    (principalResidueLabel q y₀) hcell hq hsize P accuracy M hrows
  have h := allocatedSelectedConditionalError_bound B U b hR hσ S x (rows) hb o bW d ν q y₀ hcell
    active (allocatedGridNaturalWindow B U b S rowSets) f hf hT hs hC hCf hfb hm hperiod
    approximation (allocatedActiveNaturalVolume_pos B U b hR S rowSets) ht.1.le hz he
    (allocatedActiveWindow_volume B U b hR S rowSets)
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ht.2 ?_)⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P δ Λ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedSitePointTolerance (G := G) B rowSets δ
local notation "trueCap" => allocatedGridFamilyCap B (rowFamily) P + 1
local notation "halfAccuracy" => uniformProductAccuracy (Fintype.card (Σ j : Fin m, Fin (n j))) trueCap pointTolerance / 2
local notation "torus" => (fun a : activeAxes => allocatedGridTorusFactor B α (ig (Subtype.val a)))
local notation "cap" => (fun a : activeAxes => allocatedGridPointCap B P (ig (Subtype.val a)) (rowSets (Sigma.fst (ig (Subtype.val a)))))
local notation "siteH" => (fun a : activeAxes =>
  allocatedNaturalSiteRadius (G := G) B (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a))) (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "bias" => (fun a : activeAxes => positiveModerateRetainedBias (Fin.val (Sigma.fst (ig (Subtype.val a))))
  (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) ((layerTailDegree m + 2) * Finset.card (rowSets (Sigma.fst (ig (Subtype.val a)))))
  P ((torus) a : ℝ) ((2 * ((torus) a : ℝ)) ^ Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) halfAccuracy)
local notation "freq" => (fun a : activeAxes => Real.toNNReal (positiveRetainedFrequencyBound
  (Fin.val (Sigma.fst (ig (Subtype.val a)))) (Finset.card (rowSets (Sigma.fst (ig (Subtype.val a))))) P ((torus) a : ℝ) ((bias) a)))
local notation "approximation" => allocatedActiveSiteApproximation B U b S rowSets
local notation "difference" => (fun e => allocatedSelectedConditionalError B U b hR hσ S x (rows) hb o bW d q y₀ hcell
  active f (approximation e) volumeN)
local notation "longBound" => (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
  (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))

include hf hT hs hC hCf hfb hm hq hsize in
theorem exists_allocated_active_site_haar_error
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hP : 1 ≤ P) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = (torus) a * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩))
    (hHΛ : ∀ a, (siteH) a ≤ Real.exp Λ)
    (hδΛ : ∀ a, (halfAccuracy / ((cap) a + 1))⁻¹ ≤ Real.exp Λ)
    (hLΛ : ∀ a, ((CircleFourier.characterLipConstant * ((rowSets (ig a.val).1).card * (freq) a) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Λ) :
    ∃ e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α),
      allocatedActiveSiteBounds B U b S rowSets P pointTolerance Λ M e ∧
      Integrable (difference e) haar ∧ (∫ z, ‖difference e z‖ ∂haar) ≤ δ * longBound := by
  have ht := allocatedSitePointTolerance_spec (G := G) B rowSets hδ
  obtain ⟨e, hbE, he⟩ := exists_allocated_joint_site_expansion B U b hR hσ S q
    (principalResidueLabel q y₀) hcell (rowFamily) (fun a : activeAxes => ig a.val) P pointTolerance Λ M
    hP ht.1 hΛ ((allocatedGridIntegerAxis_injective B U b S).comp Subtype.val_injective)
    (fun a => allocatedGridIntegerAxis_grid B U b S a.val) (fun a => a.property)
    hgamma hq hsize L hL hcP hsP hM (fun a => hrows (ig a.val).1) hB hHΛ hδΛ hLΛ
  have hpoint := allocatedActiveSiteApproximation_error B U b hR hσ S rowSets q
    (principalResidueLabel q y₀) hcell e he x
  have hzero (z : (a : activeAxes) → CoefficientJetAxisRow (O) a.val.val)
      (hz : ∃ a, z a ∉ allocatedGridSiteWindow B rowSets U b S a.val) :=
    And.intro
      (allocatedActiveGridMass_zero_off_site_window B U b hR hσ S rowSets x q
        (principalResidueLabel q y₀) hcell hq hsize hrows z hz)
      (allocatedActiveSiteApproximation_zero B U b hR S rowSets e hrows
        (fun a => (hbE a).support) z hz)
  have h := allocatedSelectedConditionalError_bound B U b hR hσ S x (rows) hb o bW d ν q y₀ hcell
    active (allocatedGridSiteWindow B rowSets U b S) f hf hT hs hC hCf hfb hm hperiod
    (approximation e) (allocatedActiveNaturalVolume_pos B U b hR S rowSets) ht.1.le hzero hpoint
    (allocatedActiveSiteWindow_volume B rowSets U b S hR)
  refine ⟨e, hbE, h.1, h.2.trans (mul_le_mul_of_nonneg_right ht.2 ?_)⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (q : ℕ)

local notation "active" => allocatedActiveGrid B U b S
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

noncomputable def allocatedActivePlateauProfile
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value) (P δ : ℝ)
    (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
    [∀ a, NeZero (M a)] (z : EuclideanJetLayers U O) : ℂ :=
  allocatedComplexGridMultiplier B U b S O hb o bW d
    (allocatedSelectedGridExtension B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell active
      (allocatedActivePlateauProduct B U b hR hσ S rowSets q (principalResidueLabel q y₀) hq hsize P
        (allocatedGridFamilyAccuracy B rowFamily P (allocatedGridL1PointTolerance (G := G) B rowFamily δ)) M)
      (allocatedActiveNaturalVolume B U b S rowSets)) z *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f z : ℂ)

variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value) (P δ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

theorem allocatedActivePlateauProfile_measurable (hf : Measurable f) :
    Measurable (allocatedActivePlateauProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f hq hsize P δ M) := by
  unfold allocatedActivePlateauProfile
  apply Measurable.mul
  · apply allocatedComplexGridMultiplier_measurable
    exact allocatedSelectedGridExtension_measurable B U b hR hσ S x rows q
      (principalResidueLabel q y₀) hcell active _ _
  · exact (allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf).complex_ofReal

theorem allocatedActivePlateauProfile_error :
    (fun z => ((FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
        (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedActivePlateauProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f hq hsize P δ M z) =
    allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell active f
      (allocatedActivePlateauProduct B U b hR hσ S rowSets q (principalResidueLabel q y₀) hq hsize P
        (allocatedGridFamilyAccuracy B rowFamily P (allocatedGridL1PointTolerance (G := G) B rowFamily δ)) M)
      (allocatedActiveNaturalVolume B U b S rowSets) := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (q : ℕ)

local notation "active" => allocatedActiveGrid B U b S
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))

noncomputable def allocatedActiveSiteProfile
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
      {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
    (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
      ScalarSiteExpansion.{uα,uα} (Finset α)) (z : EuclideanJetLayers U O) : ℂ :=
  allocatedComplexGridMultiplier B U b S O hb o bW d
    (allocatedSelectedGridExtension B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell active
      (allocatedActiveSiteApproximation B U b S rowSets e)
      (allocatedActiveNaturalVolume B U b S rowSets)) z *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f z : ℂ)

variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{uα,uα} (Finset α))

theorem allocatedActiveSiteProfile_measurable (hf : Measurable f) :
    Measurable (allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e) := by
  unfold allocatedActiveSiteProfile
  apply Measurable.mul
  · apply allocatedComplexGridMultiplier_measurable
    exact allocatedSelectedGridExtension_measurable B U b hR hσ S x rows q
      (principalResidueLabel q y₀) hcell active _ _
  · exact (allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf).complex_ofReal

theorem allocatedActiveSiteProfile_error :
    (fun z => ((FiniteProbabilityWeights.condition
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S))
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)) hcell).mean
        (fun y => allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
      allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e z) =
    allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell active f
      (allocatedActiveSiteApproximation B U b S rowSets e)
      (allocatedActiveNaturalVolume B U b S rowSets) := rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))

variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (q : ℕ) [NeZero q]
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "axisN" => allocatedGridNaturalScale B U b S
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets
local notation "rowFamily" => (fun a : (Σ j : Fin m, Fin (n j)) => rowSets (Sigma.fst a))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (hf : Measurable f) {T C Cf : ℝ}
variable (hT : 0 ≤ T) (hs : ∀ v, T < ‖v‖ → f v = 0)
variable (hC : 1 ≤ C) (hCf : 0 ≤ Cf) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α
  (allocatedPrincipalSides B U b S), ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x
    (fun j => (Subtype.val : rowSets j → Finset α)) j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀)
      (fun j => (Subtype.val : rowSets j → Finset α)) j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ C)
variable (hq : 0 < q) (hsize : (Fintype.card α + 1) * q ≤ S.value)
variable (P δ : ℝ)
variable (M : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} → ℕ)
variable [∀ a, NeZero (M a)]

local notation "pointTolerance" => allocatedGridL1PointTolerance (G := G) B (rowFamily) δ
local notation "accuracy" => allocatedGridFamilyAccuracy B (rowFamily) P pointTolerance
local notation "longBound" => (C ^ Fintype.card (LayerSamplerAxis I n) * Cf) *
  (2 * T + 1) ^ Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))

local notation "tuples" => principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
local notation "labelType" => (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

include hf hT hs hC hCf hfb hm in
theorem exists_allocatedActivePlateau_residue_approximation
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (hP : 1 ≤ P) (hδ : 0 < δ)
    (hgamma : ∀ a : activeAxes, principalProfileSize (R (ig a.val).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (ig a.val).1 (ig a.val).2)) ≤ S.value)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hM : ∀ a, M a = allocatedGridTorusFactor B α (ig a.val) * axisN a.val)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (hB : ∀ a : activeAxes, positiveModerateSpectrumBlockCount (ig a.val).1.val
      (rowSets (ig a.val).1).card ((layerTailDegree m + 2) * (rowSets (ig a.val).1).card) ≤
        Fintype.card (B ⟨(ig a.val).1, Sum.inr (ig a.val).2⟩)) :
    ∃ A : labelType → EuclideanJetLayers U O → ℂ,
      (∀ r, Measurable (A r)) ∧
      (∀ r, 0 < (tuples).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)) →
        ∃ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S),
        ∃ hy₀ : 0 < (tuples).mass
          (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)),
          principalResidueLabel q y₀ = r ∧ A r =
            allocatedActivePlateauProfile B U b hR hσ S rowSets x hb o bW d q y₀ hy₀ f hq hsize P δ M) ∧
      Integrable (fun z => ((tuples).mean (fun y =>
        allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
        ((tuples).fiberLaw (principalResidueLabel q)).complexMean (fun r => A r z)) haar ∧
      (∫ z, ‖((tuples).mean (fun y =>
        allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z) : ℂ) -
        ((tuples).fiberLaw (principalResidueLabel q)).complexMean (fun r => A r z)‖ ∂haar) ≤ δ * longBound := by
  let p := principalTupleWeights (α := α) B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
  let Spec (r : labelType) (A : EuclideanJetLayers U O → ℂ) : Prop :=
    ∃ y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S),
    ∃ hy₀ : 0 < p.mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)),
      principalResidueLabel q y₀ = r ∧ A =
        allocatedActivePlateauProfile B U b hR hσ S rowSets x hb o bW d q y₀ hy₀ f hq hsize P δ M
  have hlocal (r : labelType) (hr : 0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
      ∃ A : EuclideanJetLayers U O → ℂ, Spec r A ∧ Measurable A ∧
        Integrable (fun z => (p.condition _ hr).complexMean (fun y =>
          (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z : ℂ)) - A z) haar ∧
        (∫ z, ‖(p.condition _ hr).complexMean (fun y =>
          (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z : ℂ)) - A z‖ ∂haar) ≤
          δ * longBound := by
    obtain ⟨y₀, hy₀⟩ := p.exists_mem_positive_fiber (principalResidueLabel q) r hr
    subst r
    refine ⟨allocatedActivePlateauProfile B U b hR hσ S rowSets x hb o bW d q y₀ hr f hq hsize P δ M,
      ⟨y₀, hr, rfl, rfl⟩,
      allocatedActivePlateauProfile_measurable B U b hR hσ S rowSets x hb o bW d q y₀ hr f hq hsize P δ M hf, ?_⟩
    have h := allocatedActivePlateau_haar_error B U b hR hσ S rowSets x hb o bW d ν q y₀ hr
      f hf hT hs hC hCf hfb (hm y₀) hq hsize P δ M hperiod hP hδ hgamma L hL hcP hsP hM hrows hB
    simpa only [FiniteProbabilityWeights.complexMean_ofReal,
      ← allocatedActivePlateauProfile_error B U b hR hσ S rowSets x hb o bW d q y₀ hr f hq hsize P δ M] using h
  obtain ⟨A, hAm, hAs, hAi, hAe⟩ := p.exists_supported_fiber_l1_approximation
    (principalResidueLabel q) haar
    (fun y z => (allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y q f z : ℂ))
    (fun _ => δ * longBound) Spec hlocal
  refine ⟨A, hAm, hAs, ?_, ?_⟩
  · simpa only [FiniteProbabilityWeights.complexMean_ofReal] using hAi
  · simpa only [FiniteProbabilityWeights.complexMean_ofReal, (p.fiberLaw (principalResidueLabel q)).mean_const] using hAe

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedActiveBudgetedSite
noncomputable section
namespace OAI

section

namespace Erdos3

def siteExponentialOutputLog {A : Type*} [Semiring A] (s : ℕ) (Q : A) : A :=
  s * (4 * Q + 8) + 8 * Q + 18

theorem siteExponentialOutputLog_nonneg (s : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    0 ≤ siteExponentialOutputLog s Q := by unfold siteExponentialOutputLog; positivity

theorem siteExponentialOutput_bounds (s k : ℕ) (hk : k ≤ s) {Q size period cap : ℝ}
    (hQ : 0 ≤ Q) (hsize : size ≤ Real.exp Q) (hperiod : period ≤ Real.exp Q)
    (hcap : cap ≤ Real.exp Q) :
    let O := siteExponentialOutputLog s Q
    size * Real.exp ((k : ℝ) * (4 * Q + 8)) ≤ Real.exp O ∧
      period ≤ Real.exp O ∧ cap * Real.exp ((k : ℝ) * (4 * Q + 8) + Q) ≤ Real.exp O ∧
      Real.exp (1 + 6 * Q + 12) + 4 ≤ Real.exp O ∧ Real.exp Q ≤ Real.exp O := by
  let N := (s : ℝ) * (4 * Q + 8)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hQO : Q ≤ siteExponentialOutputLog s Q := by
    change Q ≤ N + 8 * Q + 18
    linarith
  have hNO : N + 2 * Q ≤ siteExponentialOutputLog s Q := by
    change N + 2 * Q ≤ N + 8 * Q + 18
    linarith
  have hLO : 6 * Q + 18 ≤ siteExponentialOutputLog s Q := by
    change 6 * Q + 18 ≤ N + 8 * Q + 18
    linarith
  have hA : (k : ℝ) * (4 * Q + 8) ≤ N :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
  have hbase := Real.exp_le_exp.mpr hA
  have hbaseQ := Real.exp_le_exp.mpr (add_le_add hA (le_refl Q))
  have hT := (mul_le_mul hsize hbase (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hC := (mul_le_mul hcap hbaseQ (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hT' := hT.trans (Real.exp_le_exp.mpr
    (by linarith only [hNO, hQ] : Q + N ≤ siteExponentialOutputLog s Q))
  have hC' := hC.trans (Real.exp_le_exp.mpr
    (by linarith only [hNO] : Q + (N + Q) ≤ siteExponentialOutputLog s Q))
  have hL := add_le_exp_add_one (by positivity : 0 ≤ 1 + 6 * Q + 12)
    (by norm_num : (0 : ℝ) ≤ 4) (le_refl (Real.exp (1 + 6 * Q + 12)))
    (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)])
  have hL' := hL.trans (Real.exp_le_exp.mpr
    (by linarith only [hLO] : (1 + 6 * Q + 12) + 4 + 1 ≤ siteExponentialOutputLog s Q))
  exact ⟨hT', hperiod.trans (Real.exp_le_exp.mpr hQO), hC', hL', Real.exp_le_exp.mpr hQO⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

def allocatedInactiveSiteBudgetLog {A : Type*} [Semiring A]
    (m : ℕ) (D p v E : A) : A :=
  allocatedInactiveSpectrumLog m D p 0 + allocatedInactiveSpectrumLog m D p E + E +
    inactiveShortLipschitzLog D v + allocatedInactiveSupportLog D + 2 * D + 13

def allocatedInactiveSiteOutputLog {A : Type*} [Semiring A]
    (m : ℕ) (D p v E : A) : A :=
  let Q := allocatedInactiveSiteBudgetLog m D p v E
  (2 ^ (m + 1) : ℕ) * (4 * Q + 8) + 8 * Q + 18

noncomputable def allocatedInactiveSitePrimitiveLog {A : Type*} [Semiring A]
    (m : ℕ) (p v E : A) : A :=
  allocatedInactiveSiteOutputLog m (allocatedComparisonDimension m p) p v E

theorem allocatedInactiveSiteBudgetLog_bounds (m : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    let Q := allocatedInactiveSiteBudgetLog m D p v E
    0 ≤ Q ∧ allocatedInactiveSpectrumLog m D p 0 + E ≤ Q ∧
      allocatedInactiveSpectrumLog m D p E + 2 * D + 13 ≤ Q ∧
      inactiveShortLipschitzLog D v ≤ Q ∧ inactiveShortCapLog D v ≤ Q ∧
      allocatedInactiveSupportLog D ≤ Q ∧ E ≤ Q := by
  have hS := allocatedInactiveSpectrumLog_nonneg m hD hp hE
  have hC := allocatedInactiveSpectrumLog_nonneg m hD hp (le_refl (0 : ℝ))
  obtain ⟨hN, _, hL⟩ := inactiveShortLogs_nonneg hD hv
  have hH : 0 ≤ allocatedInactiveSupportLog D := by unfold allocatedInactiveSupportLog; positivity
  have hcap : inactiveShortCapLog D v ≤ inactiveShortLipschitzLog D v := by
    unfold inactiveShortCapLog inactiveShortLipschitzLog
    nlinarith only [hD, hN]
  dsimp only
  unfold allocatedInactiveSiteBudgetLog
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem allocatedInactiveSiteOutputLog_bounds (m : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    let Q := allocatedInactiveSiteBudgetLog m D p v E
    let O := allocatedInactiveSiteOutputLog m D p v E
    0 ≤ O ∧ Q ≤ O ∧ (2 ^ (m + 1) : ℕ) * (4 * Q + 8) + 2 * Q ≤ O ∧ 6 * Q + 18 ≤ O := by
  have hQ := (allocatedInactiveSiteBudgetLog_bounds m hD hp hv hE).1
  have hpart : 0 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) * (4 * allocatedInactiveSiteBudgetLog m D p v E + 8) :=
    by positivity
  dsimp only [allocatedInactiveSiteOutputLog]
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem exists_allocatedInactiveSitePrimitiveLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedInactiveSitePrimitiveLog m p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedInactiveSitePrimitiveLog m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedInactiveSitePrimitiveLog, allocatedInactiveSiteOutputLog,
    allocatedInactiveSiteBudgetLog, inactiveShortLipschitzLog, inactiveShortScaleLog,
    allocatedInactiveSupportLog, allocatedInactiveSpectrumLog, allocatedComparisonDimension,
    allocatedInactiveTorusLog, allocatedInactiveScaleLog, uniformRetainedComplexityLog,
    uniformSpectrumSizeLog, uniformSpectrumCardLog, uniformRetainedFrequencyLog,
    uniformRetainedDenominatorLog, uniformRetainedBiasLog, uniformBlockAccuracyLog,
    majorArcSpectrumLog, majorArcCoverLog, majorArcLengthLog, majorArcBiasLog,
    majorArcErrorLog, majorArcLocalizationLog, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_pow] using hbound p hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped NNReal

theorem siteCharacterLipschitz_exp_bound (c r : ℕ) {D F f : ℝ}
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hc : (c : ℝ) ≤ D) (hr : (r : ℝ) ≤ D)
    (hf : f ≤ Real.exp F) :
    (((CircleFourier.characterLipConstant * (r * Real.toNNReal f) + 4) *
      (2 : ℝ≥0) ^ c : ℝ≥0) : ℝ) ≤ Real.exp (F + 2 * D + 13) := by
  have hfrequency : (Real.toNNReal f : ℝ) ≤ Real.exp F := coe_toNNReal_le_exp hf
  have hrow : (r : ℝ) ≤ Real.exp D := hr.trans (by linarith [Real.add_one_le_exp D])
  have hchar : (CircleFourier.characterLipConstant : ℝ) ≤ Real.exp 8 := by
    rw [CircleFourier.coe_characterLipConstant]
    linarith [Real.pi_lt_four, Real.add_one_le_exp (8 : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ c ≤ Real.exp D := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo (by norm_num) c hc
  have hrowFreq := (mul_le_mul hrow hfrequency (Real.toNNReal f).coe_nonneg (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hprod := (mul_le_mul hchar hrowFreq (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hplus := add_le_exp_add_one (by positivity : 0 ≤ 8 + (D + F))
    (by norm_num : (0 : ℝ) ≤ 4) hprod
    (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)])
  have htotal := (mul_le_mul hplus hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have htotal' : ((CircleFourier.characterLipConstant : ℝ) *
      ((r : ℝ) * (Real.toNNReal f : ℝ)) + 4) * (2 : ℝ) ^ c ≤ Real.exp (F + 2 * D + 13) :=
    htotal.trans_eq (by congr 1; ring)
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_pow] using htotal'

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))

noncomputable def allocatedInactiveSiteFactor (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  (blockTorusFactor (Fintype.card α) (a.1.val + 1) (Fintype.card (B ⟨a.1, Sum.inr a.2⟩)) 2 : ℝ) *
    2 ^ (a.1.val + 2)

noncomputable def allocatedInactiveSiteCap (P : ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  uniformSpectrumAbsoluteCap a.1.val (rowSets a.1).card ((a.1.val + 1) * (rowSets a.1).card) P
    (allocatedInactiveSiteFactor (α := α) B a) ((allocatedInactiveSiteFactor (α := α) B a) ^ (rowSets a.1).card)

noncomputable def allocatedInactiveSiteBias (P ε : ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  uniformBlockRetainedBias a.1.val (rowSets a.1).card ((a.1.val + 1) * (rowSets a.1).card) P
    (allocatedInactiveSiteFactor (α := α) B a) ((allocatedInactiveSiteFactor (α := α) B a) ^ (rowSets a.1).card) ε

noncomputable def allocatedInactiveSiteSize (P ε : ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  uniformSpectrumSizeConstant a.1.val (rowSets a.1).card ((a.1.val + 1) * (rowSets a.1).card) P
    (allocatedInactiveSiteFactor (α := α) B a) ((allocatedInactiveSiteFactor (α := α) B a) ^ (rowSets a.1).card) /
      ε ^ max (majorArcSpectrumExponent a.1.val (rowSets a.1).card)
        (majorArcLengthExponent a.1.val * ((a.1.val + 1) * (rowSets a.1).card))

noncomputable def allocatedInactiveSiteFrequency (P ε : ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  2 * majorArcCoverConstant a.1.val (rowSets a.1).card P (allocatedInactiveSiteFactor (α := α) B a) /
    (allocatedInactiveSiteBias B rowSets P ε a) ^ majorArcCoverExponent a.1.val (rowSets a.1).card

noncomputable def allocatedInactiveSitePeriod (P ε : ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  uniformCharacterDenominatorBound a.1.val (rowSets a.1).card ((a.1.val + 1) * (rowSets a.1).card) P
    (allocatedInactiveSiteFactor (α := α) B a) ((allocatedInactiveSiteFactor (α := α) B a) ^ (rowSets a.1).card)
    (allocatedInactiveSiteBias B rowSets P ε a)

variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedInactiveSite_construction_bounds
    (hα : Fintype.card α ≤ m + 1) {P p v ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (q : ℕ) (hq : (q : ℝ) ≤ Real.exp v) (a : Σ j : Fin m, Fin (n j)) :
    let Q := allocatedInactiveSiteBudgetLog m D p v E
    let N := inactiveNaturalShortScale (Fintype.card α) (a.1.val + 1) q
    allocatedInactiveSiteRadius (G := G) B rowSets a ≤ Real.exp Q ∧
      (ε / (allocatedInactiveSiteCap B rowSets P a + 1))⁻¹ ≤ Real.exp Q ∧
      (((CircleFourier.characterLipConstant *
        ((rowSets a.1).card * Real.toNNReal (allocatedInactiveSiteFrequency B rowSets P ε a)) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) : ℝ) ≤ Real.exp Q ∧
      (N : ℝ) ^ (rowSets a.1).card ≤ Real.exp Q ∧
      ((((rowSets a.1).card * (2 * (N : ℝ≥0) ^ 2) * (N : ℝ≥0) ^ (rowSets a.1).card) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) : ℝ) ≤ Real.exp Q ∧ ε⁻¹ ≤ Real.exp Q := by
  obtain ⟨_, hcapQ, hfreqQ, hshortLQ, hshortCQ, hsupportQ, hEQ⟩ :=
    allocatedInactiveSiteBudgetLog_bounds m h.nonneg hp hv hE
  have hs := allocatedInactiveSpectrum_exp_bounds B rowSets h hα hP hp hPp hε hε1 hE hεE a
  have hs0 := allocatedInactiveSpectrum_exp_bounds B rowSets h hα hP hp hPp
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) (le_refl (0 : ℝ))
    (by norm_num : (1 : ℝ)⁻¹ ≤ Real.exp 0) a
  have hcap : allocatedInactiveSiteCap B rowSets P a + 1 ≤
      Real.exp (allocatedInactiveSpectrumLog m D p 0) := hs0.1
  have hinv : (ε / (allocatedInactiveSiteCap B rowSets P a + 1))⁻¹ ≤
      Real.exp (allocatedInactiveSpectrumLog m D p 0 + E) := by
    rw [inv_div, div_eq_mul_inv]
    exact (mul_le_mul hcap hεE (inv_nonneg.mpr hε.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  have hrow : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  have hf : allocatedInactiveSiteFrequency B rowSets P ε a ≤
      Real.exp (allocatedInactiveSpectrumLog m D p E) := hs.2.2.1
  have hLip := siteCharacterLipschitz_exp_bound (Fintype.card α) (rowSets a.1).card h.nonneg
    (allocatedInactiveSpectrumLog_nonneg m h.nonneg hp hE) h.cube hrow hf
  obtain ⟨hshortCap, hshortLip⟩ := inactiveNaturalShortResources_exp_bounds
    (Fintype.card α) (a.1.val + 1) q (rowSets a.1).card h.nonneg hv h.cube (h.layer_degree B a.1) hrow hq
  exact ⟨(allocatedInactiveSiteRadius_exp_bound B rowSets h a).trans (Real.exp_le_exp.mpr hsupportQ),
    hinv.trans (Real.exp_le_exp.mpr hcapQ), hLip.trans (Real.exp_le_exp.mpr hfreqQ),
    hshortCap.trans (Real.exp_le_exp.mpr hshortCQ), hshortLip.trans (Real.exp_le_exp.mpr hshortLQ),
    hεE.trans (Real.exp_le_exp.mpr hEQ)⟩

theorem allocatedInactiveSite_output_bounds
    (hα : Fintype.card α ≤ m + 1) {P p v ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (a : Σ j : Fin m, Fin (n j)) :
    let Q := allocatedInactiveSiteBudgetLog m D p v E
    let O := allocatedInactiveSiteOutputLog m D p v E
    let A := (Fintype.card (Finset α) : ℝ) * (4 * Q + 8)
    max (allocatedInactiveSiteSize B rowSets P ε a * Real.exp A) (Real.exp A) ≤ Real.exp O ∧
      max (allocatedInactiveSitePeriod B rowSets P ε a) 1 ≤ Real.exp O ∧
      max (allocatedInactiveSiteCap B rowSets P a * Real.exp (A + Q)) (Real.exp (A + Q)) ≤ Real.exp O ∧
      Real.exp (1 + 6 * Q + 12) + 4 ≤ Real.exp O := by
  let Q := allocatedInactiveSiteBudgetLog m D p v E
  let O := allocatedInactiveSiteOutputLog m D p v E
  let N := ((2 ^ (m + 1) : ℕ) : ℝ) * (4 * Q + 8)
  obtain ⟨hQ, _, hSQ, _, _, _, _⟩ := allocatedInactiveSiteBudgetLog_bounds m h.nonneg hp hv hE
  obtain ⟨hO, hQO, hNO, hLO⟩ := allocatedInactiveSiteOutputLog_bounds m h.nonneg hp hv hE
  have hD := h.nonneg
  have hSQ' : allocatedInactiveSpectrumLog m D p E ≤ Q := by linarith only [hSQ, hD]
  have hs := allocatedInactiveSpectrum_exp_bounds B rowSets h hα hP hp hPp hε hε1 hE hεE a
  have hcap : allocatedInactiveSiteCap B rowSets P a ≤ Real.exp Q :=
    (le_trans (by linarith : allocatedInactiveSiteCap B rowSets P a ≤
      allocatedInactiveSiteCap B rowSets P a + 1) hs.1).trans (Real.exp_le_exp.mpr hSQ')
  have hsize : allocatedInactiveSiteSize B rowSets P ε a ≤ Real.exp Q :=
    hs.2.1.trans (Real.exp_le_exp.mpr hSQ')
  have hperiod : allocatedInactiveSitePeriod B rowSets P ε a ≤ Real.exp Q :=
    hs.2.2.2.trans (Real.exp_le_exp.mpr hSQ')
  have hsites : (Fintype.card (Finset α) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
    exact_mod_cast (show Fintype.card (Finset α) ≤ 2 ^ (m + 1) by
      rw [Fintype.card_finset]
      exact Nat.pow_le_pow_right (by norm_num) hα)
  have hA : (Fintype.card (Finset α) : ℝ) * (4 * Q + 8) ≤ N :=
    mul_le_mul_of_nonneg_right hsites (by positivity)
  have hbase := Real.exp_le_exp.mpr hA
  have hbaseQ := Real.exp_le_exp.mpr (add_le_add hA (le_refl Q))
  have hT := (mul_le_mul hsize hbase (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hC := (mul_le_mul hcap hbaseQ (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hNO' : N + 2 * Q ≤ O := hNO
  have hT' := hT.trans (Real.exp_le_exp.mpr (by linarith only [hNO', hQ] : Q + N ≤ O))
  have hC' := hC.trans (Real.exp_le_exp.mpr (by linarith only [hNO'] : Q + (N + Q) ≤ O))
  have hbase' := hbase.trans (Real.exp_le_exp.mpr (by linarith only [hNO', hQ] : N ≤ O))
  have hbaseQ' := hbaseQ.trans (Real.exp_le_exp.mpr (by linarith only [hNO', hQ] : N + Q ≤ O))
  have hL := add_le_exp_add_one (by positivity : 0 ≤ 1 + 6 * Q + 12)
    (by norm_num : (0 : ℝ) ≤ 4) (le_refl (Real.exp (1 + 6 * Q + 12)))
    (show (4 : ℝ) ≤ Real.exp 4 by linarith [Real.add_one_le_exp (4 : ℝ)])
  have hL' := hL.trans (Real.exp_le_exp.mpr
    (by linarith only [hLO] : (1 + 6 * Q + 12) + 4 + 1 ≤ O))
  exact ⟨max_le hT' hbase', max_le (hperiod.trans (Real.exp_le_exp.mpr hQO))
    (Real.one_le_exp_iff.mpr hO), max_le hC' hbaseQ', hL'⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

def allocatedActiveSpectrumLog {A : Type*} [Semiring A] (m : ℕ) (D p E : A) : A :=
  ∑ j : Fin m, ∑ k : Fin (2 ^ (m + 1) + 1),
    positiveRetainedComplexityLog j.val k.val ((layerTailDegree m + 2) * k.val)
      p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E

def allocatedActivePointCapLog {A : Type*} [Semiring A] (m : ℕ) (D p : A) : A :=
  allocatedSpectrumCardEnvelope m D p + 2

def allocatedActiveSiteBudgetLog {A : Type*} [Semiring A] (m : ℕ) (D p E : A) : A :=
  allocatedActiveSpectrumLog m D p E + allocatedActivePointCapLog m D p + E +
    allocatedNaturalSiteLog D + 2 * D + 13

def allocatedActiveSiteOutputLog {A : Type*} [Semiring A] (m : ℕ) (D p E : A) : A :=
  siteExponentialOutputLog (2 ^ (m + 1)) (allocatedActiveSiteBudgetLog m D p E)

theorem allocatedActiveSpectrumLog_nonneg (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 ≤ allocatedActiveSpectrumLog m D p E := by
  obtain ⟨hV, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
    (positiveRetainedComplexityLog_bounds j.val k.val ((layerTailDegree m + 2) * k.val) hp hV hW hE).1))

theorem allocatedActiveSpectrumLog_member (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (j : Fin m) (k : ℕ) (hk : k ≤ 2 ^ (m + 1)) :
    positiveRetainedComplexityLog j.val k ((layerTailDegree m + 2) * k)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E ≤
      allocatedActiveSpectrumLog m D p E := by
  obtain ⟨hV, hW⟩ := allocatedSpectrumScaleLogs_nonneg hD
  have hn (a : Fin m) (b : Fin (2 ^ (m + 1) + 1)) :
      0 ≤ positiveRetainedComplexityLog a.val b.val ((layerTailDegree m + 2) * b.val)
        p (allocatedGridTorusLog D) (allocatedSpectrumScaleLog D) E :=
    (positiveRetainedComplexityLog_bounds _ _ _ hp hV hW hE).1
  have hi := Finset.single_le_sum (fun b _ => hn j b)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 ^ (m + 1) + 1)))
  exact hi.trans (Finset.single_le_sum
    (fun a _ => Finset.sum_nonneg (fun b _ => hn a b)) (Finset.mem_univ j))

theorem allocatedActivePointCapLog_nonneg (m : ℕ) {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ allocatedActivePointCapLog m D p := by
  have hC := allocatedSpectrumCardEnvelope_nonneg m hD hp
  unfold allocatedActivePointCapLog
  positivity

theorem allocatedActiveSiteBudgetLog_bounds (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    let Q := allocatedActiveSiteBudgetLog m D p E
    0 ≤ Q ∧ allocatedActivePointCapLog m D p + E ≤ Q ∧
      allocatedActiveSpectrumLog m D p E + 2 * D + 13 ≤ Q ∧ allocatedNaturalSiteLog D ≤ Q := by
  have hS := allocatedActiveSpectrumLog_nonneg m hD hp hE
  have hC := allocatedActivePointCapLog_nonneg m hD hp
  have hH := allocatedNaturalSiteLog_nonneg hD
  dsimp only
  unfold allocatedActiveSiteBudgetLog
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem allocatedActiveSiteOutputLog_nonneg (m : ℕ) {D p E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    0 ≤ allocatedActiveSiteOutputLog m D p E :=
  siteExponentialOutputLog_nonneg _ (allocatedActiveSiteBudgetLog_bounds m hD hp hE).1

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] (rowSets : Fin m → Finset (Finset α))
variable {D : ℝ} (h : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)

include h

theorem allocatedActivePointCap_exp_bound (hα : Fintype.card α ≤ m + 1) {P p : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p) (a : Σ j : Fin m, Fin (n j)) :
    allocatedGridPointCap B P a (rowSets a.1) + 1 ≤ Real.exp (allocatedActivePointCapLog m D p) := by
  have hcap := allocatedGridPointCap_exp_bound B rowSets h hα hP hp hPp a
  have hC := allocatedSpectrumCardEnvelope_nonneg m h.nonneg hp
  have hplus := one_add_le_exp_succ (by positivity : 0 ≤ allocatedSpectrumCardEnvelope m D p + 1) hcap
  calc
    _ = 1 + allocatedGridPointCap B P a (rowSets a.1) := add_comm _ _
    _ ≤ _ := hplus
    _ = _ := by unfold allocatedActivePointCapLog; congr 1; ring

theorem allocatedActiveSpectrum_exp_bounds (hα : Fintype.card α ≤ m + 1) {P p ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (a : Σ j : Fin m, Fin (n j)) :
    let k := (rowSets a.1).card
    let t := (layerTailDegree m + 2) * k
    let V := (allocatedGridTorusFactor B α a : ℝ)
    let ζ := positiveModerateRetainedBias a.1.val k t P V ((2 * V) ^ k) ε
    let Q := allocatedActiveSpectrumLog m D p E
    positiveModerateSpectrumCardBudget a.1.val k t P V ((2 * V) ^ k) ε ≤ Real.exp Q ∧
      positiveRetainedFrequencyBound a.1.val k P V ζ ≤ Real.exp Q ∧
      positiveRetainedDenominatorBound a.1.val k t P V ((2 * V) ^ k) ζ ≤ Real.exp Q := by
  obtain ⟨hV, hW⟩ := allocatedSpectrum_scales B rowSets h a
  obtain ⟨hv, hw⟩ := allocatedSpectrumScaleLogs_nonneg h.nonneg
  obtain ⟨hC, hF, hQ⟩ := positiveRetainedComplexity_exp_bounds a.1.val (rowSets a.1).card
    ((layerTailDegree m + 2) * (rowSets a.1).card) hP (Nat.cast_nonneg _) (by positivity)
    hε hp hv hw hE hPp hV hW hεE
  have henv := Real.exp_le_exp.mpr (allocatedActiveSpectrumLog_member m h.nonneg hp hE
    a.1 (rowSets a.1).card (finiteBooleanRows_card_le (rowSets a.1) hα))
  exact ⟨hC.trans henv, hF.trans henv, hQ.trans henv⟩

theorem allocatedActiveSite_construction_bounds (hα : Fintype.card α ≤ m + 1) {P p ε E : ℝ}
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (a : Σ j : Fin m, Fin (n j)) :
    let k := (rowSets a.1).card
    let V := (allocatedGridTorusFactor B α a : ℝ)
    let ζ := positiveModerateRetainedBias a.1.val k ((layerTailDegree m + 2) * k) P V ((2 * V) ^ k) ε
    let Q := allocatedActiveSiteBudgetLog m D p E
    allocatedNaturalSiteRadius (G := G) B a.1 a.2 (rowSets a.1) + 1 / 4 ≤ Real.exp Q ∧
      (ε / (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ ≤ Real.exp Q ∧
      (((CircleFourier.characterLipConstant *
        (k * Real.toNNReal (positiveRetainedFrequencyBound a.1.val k P V ζ)) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) : ℝ) ≤ Real.exp Q := by
  obtain ⟨_, hcapQ, hfreqQ, hsupportQ⟩ := allocatedActiveSiteBudgetLog_bounds m h.nonneg hp hE
  have hcap := allocatedActivePointCap_exp_bound B rowSets h hα hP hp hPp a
  have hinv : (ε / (allocatedGridPointCap B P a (rowSets a.1) + 1))⁻¹ ≤
      Real.exp (allocatedActivePointCapLog m D p + E) := by
    rw [inv_div, div_eq_mul_inv]
    exact (mul_le_mul hcap hεE (inv_nonneg.mpr hε.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  have hs := allocatedActiveSpectrum_exp_bounds B rowSets h hα hP hp hPp hε hE hεE a
  have hrow : ((rowSets a.1).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using h.rows a.1
  have hLip := siteCharacterLipschitz_exp_bound (Fintype.card α) (rowSets a.1).card h.nonneg
    (allocatedActiveSpectrumLog_nonneg m h.nonneg hp hE) h.cube hrow hs.2.1
  exact ⟨(allocatedNaturalSiteRadius_exp_bound B rowSets h a.1 a.2).trans (Real.exp_le_exp.mpr hsupportQ),
    hinv.trans (Real.exp_le_exp.mpr hcapQ), hLip.trans (Real.exp_le_exp.mpr hfreqQ)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

def allocatedInactivePointCapLog {A : Type*} [Semiring A]
    (m : ℕ) (D p v : A) : A :=
  allocatedInactiveSpectrumLog m D p 0 + inactiveShortCapLog D v

theorem allocatedInactivePointCapLog_nonneg (m : ℕ) {D p v : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    0 ≤ allocatedInactivePointCapLog m D p v :=
  add_nonneg (allocatedInactiveSpectrumLog_nonneg m hD hp (le_refl (0 : ℝ)))
    (inactiveShortLogs_nonneg hD hv).2.1

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

local notation "degree" => Fin.val j + 1
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hq in
theorem allocatedInactiveGrid_norm_exp_bound
    [Nonempty (B ⟨j, Sum.inr i⟩)] {D P p v : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val (rowSets j).card (degree * (rowSets j).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rowSets j → ℤ) :
    ‖(((scale : ℝ) ^ (rowSets j).card *
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x z).toReal : ℝ) : ℂ)‖ ≤
      Real.exp (allocatedInactivePointCapLog m D p v) := by
  have hb := allocatedInactiveNaturalGrid_normalized_norm_le B U b S j i q hq r hR hσ
    (rowSets j) P hsize hgamma hsmall hcell hgrid A hA hprimitive hrows hB x z
  have hs := allocatedInactiveSpectrum_exp_bounds B rowSets hD hα hP hp hPp
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) (le_refl (0 : ℝ))
    (by norm_num : (1 : ℝ)⁻¹ ≤ Real.exp 0) ⟨j, i⟩
  have hrow : ((rowSets j).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using hD.rows j
  have hshort := inactiveNaturalShortResources_exp_bounds (Fintype.card α) (j.val + 1) q
    (rowSets j).card hD.nonneg hv hD.cube (hD.layer_degree B j) hrow hqv
  have hC := allocatedInactiveSpectrumLog_nonneg m hD.nonneg hp (le_refl (0 : ℝ))
  have hN := (inactiveShortLogs_nonneg hD.nonneg hv).2.1
  apply hb.trans
  apply max_le
  · exact hs.1.trans (Real.exp_le_exp.mpr (by unfold allocatedInactivePointCapLog; linarith only [hN]))
  · exact hshort.1.trans (Real.exp_le_exp.mpr (by unfold allocatedInactivePointCapLog; linarith only [hC]))

include hq in
theorem exists_allocated_inactive_budgeted_site_expansion
    [Nonempty (B ⟨j, Sum.inr i⟩)] {D P p v ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val (rowSets j).card (degree * (rowSets j).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let O := allocatedInactiveSiteOutputLog m D p v E
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp O) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rowSets j, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ (rowSets j).card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ 2 * ε := by
  let Q := allocatedInactiveSiteBudgetLog m D p v E
  have hQ := (allocatedInactiveSiteBudgetLog_bounds m hD.nonneg hp hv hE).1
  obtain ⟨hHQ, hεQ, hLQ, hshortCap, hshortLip, herror⟩ :=
    allocatedInactiveSite_construction_bounds B rowSets hD hα hP hp hv hPp hε hε1 hE hεE q hqv ⟨j, i⟩
  obtain ⟨e, he, herr⟩ := exists_allocated_inactive_natural_site_expansion_all_cases
    B U b S j i q hq r hR hσ (rowSets j) P ε hsize hgamma hsmall hcell hgrid hσ1 A hA
    hprimitive hε hε1 hrows hB hε hQ hHQ hεQ hLQ hshortCap hshortLip herror
  obtain ⟨hT, hperiod, hC, hL⟩ := allocatedInactiveSite_output_bounds B rowSets hD hα hP hp hv hPp
    hε hε1 hE hεE ⟨j, i⟩
  have hQO := (allocatedInactiveSiteOutputLog_bounds m hD.nonneg hp hv hE).2.1
  refine ⟨e, he.mono hT hperiod hC ?_ (hHQ.trans (Real.exp_le_exp.mpr hQO)), ?_⟩
  · exact_mod_cast hL
  · intro x y hy
    simpa only [two_mul] using herr x y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

local notation "degree" => Fin.val j + 1
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hq in
theorem allocatedActiveGrid_norm_exp_bound
    {D P p : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hactive : S.value ^ degree < basisAxisScale (b j) i)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ S.value)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 2) * (rowSets j).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (x : G → IntegerScalarCubeBox α S.value) (z : rowSets j → ℤ) :
    ‖(((scale : ℝ) ^ (rowSets j).card *
      (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x z).toReal : ℝ) : ℂ)‖ ≤
      Real.exp (allocatedActivePointCapLog m D p) := by
  let M : ℕ := torus * scale
  have htorus : 0 < torus := blockTorusFactor_pos _ _ _ _
  let : NeZero M := ⟨(Nat.mul_pos htorus (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)).ne'⟩
  exact (allocatedPhysicalGrid_normalized_norm_le (M := M) B U b hR hσ S q r j i
    hactive hq hsize (rowSets j) P hcell hgrid hgamma L hL hcP hsP rfl hrows hB x z).trans
      (allocatedActivePointCap_exp_bound B rowSets hD hα hP hp hPp ⟨j, i⟩)

include hq in
theorem exists_allocated_active_budgeted_site_expansion
    {D P p ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hactive : S.value ^ degree < basisAxisScale (b j) i)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ S.value)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 2) * (rowSets j).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let O := allocatedActiveSiteOutputLog m D p E
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp O) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rowSets j, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ (rowSets j).card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ 2 * ε := by
  let M : ℕ := torus * scale
  have htorus : 0 < torus := blockTorusFactor_pos _ _ _ _
  let : NeZero M := ⟨(Nat.mul_pos htorus (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)).ne'⟩
  let Q := allocatedActiveSiteBudgetLog m D p E
  obtain ⟨hQ, hcapQ, hspecQ, _⟩ := allocatedActiveSiteBudgetLog_bounds m hD.nonneg hp hE
  obtain ⟨hHQ, hεQ, hLQ⟩ := allocatedActiveSite_construction_bounds B rowSets hD hα hP hp hPp hε hE hεE ⟨j, i⟩
  obtain ⟨e, he, herr⟩ := exists_allocated_scalar_site_expansion (M := M) B U b hR hσ S q r j i
    hactive hq hsize (rowSets j) P ε hcell hgrid hgamma L hL hcP hsP rfl hrows hB hε hε1 hε hQ hHQ hεQ hLQ
  have hcard := allocatedNaturalGridSpectrum_cover_card (M := M) B U b hR S j i hactive hgrid hgamma hP
    (Nat.cast_nonneg torus) (by simp only [M, Nat.cast_mul]; exact le_rfl) (rowSets j) hε hε1
  have hs := allocatedActiveSpectrum_exp_bounds B rowSets hD hα hP hp hPp hε hE hεE ⟨j, i⟩
  have hspecQ' : allocatedActiveSpectrumLog m D p E ≤ Q := by
    have hnonneg := hD.nonneg
    linarith only [hspecQ, hnonneg]
  have hcardQ := hcard.trans (hs.1.trans (Real.exp_le_exp.mpr hspecQ'))
  have hperiodQ := hs.2.2.trans (Real.exp_le_exp.mpr hspecQ')
  have hcap := allocatedActivePointCap_exp_bound B rowSets hD hα hP hp hPp ⟨j, i⟩
  have hcapQ' : allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) ≤ Real.exp Q :=
    (le_trans (by linarith : allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) ≤
      allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) + 1) hcap).trans
      (Real.exp_le_exp.mpr (by linarith only [hcapQ, hE]))
  have hsites : Fintype.card (Finset α) ≤ 2 ^ (m + 1) := by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by norm_num) hα
  obtain ⟨hT, hperiod, hC, hLip, hsupport⟩ := siteExponentialOutput_bounds
    (2 ^ (m + 1)) (Fintype.card (Finset α)) hsites hQ hcardQ hperiodQ hcapQ'
  refine ⟨e, he.mono hT hperiod hC ?_ (hHQ.trans hsupport), ?_⟩
  · exact_mod_cast hLip
  · intro x y hy
    simpa only [two_mul] using herr x y hy

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedActiveSiteChartValues
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "volumeN" => allocatedActiveNaturalVolume B U b S rowSets

noncomputable def allocatedActiveRowsOfMixed
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (a : activeAxes) : CoefficientJetAxisRow O a.val.val := (split z).1 a.val

omit [Fintype α] [DecidableEq α] in
theorem allocatedActiveRowsOfMixed_integer
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) (a : activeAxes) :
    allocatedGridIntegerValues B U b S rowSets a.val
        (allocatedActiveRowsOfMixed B U b S rowSets z a) = (z (ig a.val).1).2 (ig a.val).2 := by
  rcases a with ⟨⟨⟨j, i | i⟩, ha⟩, hactive⟩
  · exact False.elim ha
  · rfl

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (d : ℕ)

omit [∀ j, Fintype (E j)] in
theorem allocatedActiveSiteValues_mixed (z : MixedCoveredJetSource I O E n d)
    (s : Finset α) (a : activeAxes) :
    allocatedActiveSiteValues B U b S rowSets
        (allocatedActiveRowsOfMixed B U b S rowSets z.1) s a =
      ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () := by
  rw [mixedCoveredRowsSiteValue_integer]
  unfold allocatedActiveSiteValues
  rw [allocatedActiveRowsOfMixed_integer]

omit [∀ j, Fintype (E j)] in
theorem allocatedActiveSiteApproximation_mixed
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I O E n d) :
    allocatedActiveSiteApproximation B U b S rowSets e
        (allocatedActiveRowsOfMixed B U b S rowSets z.1) =
      siteFamilyEval e
        (fun s a => ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 ())
        (fun s a => (((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () : ℝ) /
          allocatedGridNaturalScale B U b S a.val) := by
  have hy : allocatedActiveSiteValues B U b S rowSets
      (allocatedActiveRowsOfMixed B U b S rowSets z.1) =
      fun s a => ((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () := by
    funext s a
    exact allocatedActiveSiteValues_mixed B U b S rowSets d z s a
  unfold allocatedActiveSiteApproximation
  rw [hy]

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell

noncomputable def allocatedActiveSiteChartPrefactor (z : MixedCoveredJetSource I O E n d) : ℂ :=
  ((∏ a : {a : {a // grid a} // ¬active a}, (laws a.val ((split z.1).1 a.val)).toReal : ℝ) : ℂ) /
    (volumeN : ℂ) * (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) : ℂ)

theorem allocatedActiveSiteProfile_mixed
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))) :
    allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e (chart z) =
      allocatedActiveSiteChartPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z *
        allocatedActiveSiteApproximation B U b S rowSets e
          (allocatedActiveRowsOfMixed B U b S rowSets z.1) := by
  rw [allocatedActiveSiteProfile, allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz]
  unfold allocatedSelectedGridExtension selectedProductExtension allocatedActiveSiteChartPrefactor
    allocatedActiveRowsOfMixed
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedInactiveJointSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

def allocatedInactiveJointAccuracyLog {A : Type*} [Semiring A]
    (m : ℕ) (D p v E : A) : A :=
  uniformProductAccuracyLog D (allocatedInactivePointCapLog m D p v) E + 1

def allocatedInactiveJointSiteLog {A : Type*} [Semiring A]
    (m : ℕ) (D p v E : A) : A :=
  allocatedInactiveSiteOutputLog m D p v (allocatedInactiveJointAccuracyLog m D p v E)

noncomputable def allocatedInactiveJointPrimitiveLog {A : Type*} [Semiring A]
    (m : ℕ) (p v E : A) : A :=
  allocatedInactiveJointSiteLog m (allocatedComparisonDimension m p) p v E

theorem allocatedInactiveJointLogs_nonneg (m : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedInactiveJointAccuracyLog m D p v E ∧ 0 ≤ allocatedInactiveJointSiteLog m D p v E := by
  have hT := allocatedInactivePointCapLog_nonneg m hD hp hv
  have hU := uniformProductAccuracyLog_nonneg hD hT hE
  have hA : 0 ≤ allocatedInactiveJointAccuracyLog m D p v E := by
    unfold allocatedInactiveJointAccuracyLog
    positivity
  exact ⟨hA, (allocatedInactiveSiteOutputLog_bounds m hD hp hv hA).1⟩

theorem exists_allocatedInactiveJointPrimitiveLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedInactiveJointPrimitiveLog m p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedInactiveJointPrimitiveLog m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedInactiveJointPrimitiveLog, allocatedInactiveJointSiteLog,
    allocatedInactiveJointAccuracyLog, uniformProductAccuracyLog, allocatedInactivePointCapLog,
    inactiveShortCapLog, allocatedInactiveSiteOutputLog, allocatedInactiveSiteBudgetLog,
    inactiveShortLipschitzLog, inactiveShortScaleLog, allocatedInactiveSupportLog,
    allocatedInactiveSpectrumLog, allocatedComparisonDimension, allocatedInactiveTorusLog,
    allocatedInactiveScaleLog, uniformRetainedComplexityLog, uniformSpectrumSizeLog,
    uniformSpectrumCardLog, uniformRetainedFrequencyLog, uniformRetainedDenominatorLog,
    uniformRetainedBiasLog, uniformBlockAccuracyLog, majorArcSpectrumLog, majorArcCoverLog,
    majorArcLengthLog, majorArcBiasLog, majorArcErrorLog, majorArcLocalizationLog,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow] using hbound p hp

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))

local notation "rows" => fun a : A => rowSets (Sigma.fst (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))

include hq in
theorem exists_allocated_inactive_joint_site_expansion
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E) (hδE : δ⁻¹ ≤ Real.exp E)
    (hselected : Function.Injective selected)
    (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (hgamma : ∀ a, principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)) ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤ S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val ((rows) a).card
      (((selected a).1.val + 1) * ((rows) a).card) ≤
        Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) :
    let O := allocatedInactiveJointSiteLog m D p v E
    ∃ e : A → ScalarSiteExpansion.{uα,uα} (Finset α),
      (∀ a, (e a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp O)) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → A → ℤ),
        (∀ a t, t ∉ (rows) a → booleanCoefficient (fun s => y s a) t = 0) →
        ‖(((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
          (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell selected (rows) x
            (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
          siteFamilyEval e y (fun s a => (y s a : ℝ) / (axisN) a)‖ ≤ δ := by
  let C := Real.exp (allocatedInactivePointCapLog m D p v)
  let τ := uniformProductAccuracy (Fintype.card A) C δ
  have hC : 0 ≤ C := (Real.exp_pos _).le
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec (Fintype.card A) hC hδ
  have hε : 0 < τ / 2 := half_pos hτ
  have hε1 : τ / 2 ≤ 1 := by linarith only [hτ1]
  have hcount : (Fintype.card A : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected hselected)).trans
      (allocatedIntegerAxes_card_le B rowSets hD)
  have hcapLog := allocatedInactivePointCapLog_nonneg m hD.nonneg hp hv
  have hτinv := uniformProductAccuracy_inverse_exp_bound (Fintype.card A) hC hδ hD.nonneg hcapLog hE
    hcount (le_refl C) hδE
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hεinv : (τ / 2)⁻¹ ≤ Real.exp (allocatedInactiveJointAccuracyLog m D p v E) := by
    rw [inv_div, div_eq_mul_inv]
    have hb := (mul_le_mul htwo hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
    exact hb.trans_eq (by unfold allocatedInactiveJointAccuracyLog; congr 1; ring)
  have haccuracy := (allocatedInactiveJointLogs_nonneg m hD.nonneg hp hv hE).1
  have heach (a : A) := exists_allocated_inactive_budgeted_site_expansion
    B U b S hR hσ rowSets (selected a).1 (selected a).2 q hq r hD hα hP hp hv hPp hqv
    hε hε1 haccuracy hεinv hsize (hgamma a) (hsmall a) hcell (hgrid a) (hσ1 a) L hL
    hprimitive (hrows a) (hB a)
  choose e hb he using heach
  refine ⟨e, hb, ?_⟩
  apply allocatedJointGrid_site_approximation B U b hR hσ S q r hcell selected (rows)
    hselected hgrid (axisN) e hC hδ
  · intro a x z
    exact allocatedInactiveGrid_norm_exp_bound B U b S hR hσ rowSets
      (selected a).1 (selected a).2 q hq r hD hα hP hp hv hPp hqv hsize
      (hgamma a) (hsmall a) hcell (hgrid a) L hL hprimitive (hrows a) (hB a) x z
  · intro a x y hy
    have herr := he a x y hy
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedWindowPrefactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d]

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "activeAxes" => {a : {a // grid a} // active a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "split" => coefficientJetAxisSplit O I n grid

noncomputable def allocatedActiveWindowCondition (z : MixedCoveredJetSource I O E n d) : Prop :=
  ∀ a : activeAxes, allocatedActiveRowsOfMixed B U b S rowSets z.1 a ∈
    allocatedGridSiteWindow B rowSets U b S a.val

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "prefactor" => allocatedActiveSiteChartPrefactor (G := G) (I := I) (n := n)
  (J := J) (R := R) (σ := σ) (α := α) (E := E) B U b S rowSets d hR hσ x hb o bW q y₀ hcell f
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell

include B U b S hR hσ x hb o bW q y₀ hcell f in
noncomputable def allocatedActiveWindowPrefactor (z : MixedCoveredJetSource I O E n d) : ℂ :=
  @ite ℂ (allocatedActiveWindowCondition B U b S rowSets d z) (Classical.propDecidable _)
    (allocatedActiveSiteChartPrefactor (G := G) (I := I) (n := n) (J := J)
      (R := R) (σ := σ) (α := α) (E := E) B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z) 0

theorem allocatedActiveSiteProfile_window
    (e : activeAxes → ScalarSiteExpansion.{uα,uα} (Finset α))
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (he : ∀ a i s r v, allocatedNaturalSiteRadius (G := G) B (ig a.val).1 (ig a.val).2
      (rowSets (ig a.val).1) + 1 / 4 ≤ |v| → (e a).factor i s r v = 0)
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))) :
    allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e (chart z) =
      allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z *
        allocatedActiveSiteApproximation B U b S rowSets e
          (allocatedActiveRowsOfMixed B U b S rowSets z.1) := by
  rw [allocatedActiveSiteProfile_mixed B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e z hz]
  unfold allocatedActiveWindowPrefactor
  split_ifs with hw
  · rfl
  · have hout : ∃ a : activeAxes, allocatedActiveRowsOfMixed B U b S rowSets z.1 a ∉
        allocatedGridSiteWindow B rowSets U b S a.val := by
      simpa only [allocatedActiveWindowCondition, not_forall] using hw
    rw [allocatedActiveSiteApproximation_zero B U b hR S rowSets e hrows he _ hout]
    simp only [mul_zero]

theorem allocatedActiveWindowPrefactor_support
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)))
    (hne : allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z ≠ 0) :
    allocatedActiveWindowCondition B U b S rowSets d z ∧
      (∏ a : {a : {a // grid a} // ¬active a}, (laws a.val ((split z.1).1 a.val)).toReal) ≠ 0 ∧
      f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) ≠ 0 := by
  have hw : allocatedActiveWindowCondition B U b S rowSets d z := by
    by_contra hw
    exact hne (by simp only [allocatedActiveWindowPrefactor, ite_eq_right hw])
  have hbase : prefactor z ≠ 0 := by
    simpa only [allocatedActiveWindowPrefactor, ite_eq_left hw] using hne
  refine ⟨hw, ?_, ?_⟩
  · intro hp
    apply hbase
    simp only [allocatedActiveSiteChartPrefactor, hp, Complex.ofReal_zero, zero_div, zero_mul]
  · intro hf
    have hprofile : allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f (chart z) = 0 := by
      have hinj := mixedCoveredJetChart_injOn U o b hb bW d
        (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
      unfold allocatedWholeMaskedGridlessProfile allocatedGridlessCoveredProfile
      rw [restrictedChartDensity_apply _ _ _ _ hinj hz]
      simp only [allocatedLongProfileDensity, hf, mul_zero, zero_div]
    apply hbase
    simp only [allocatedActiveSiteChartPrefactor, hprofile, Complex.ofReal_zero, mul_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedMixedSiteBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

def allocatedMixedPointCapLog {A : Type*} [Semiring A] (m : ℕ) (D p v : A) : A :=
  allocatedActivePointCapLog m D p + allocatedInactivePointCapLog m D p v

def allocatedMixedSiteOutputLog {A : Type*} [Semiring A] (m : ℕ) (D p v E : A) : A :=
  allocatedActiveSiteOutputLog m D p E + allocatedInactiveSiteOutputLog m D p v E

def allocatedMixedAccuracyLog {A : Type*} [Semiring A] (m : ℕ) (D p v E : A) : A :=
  uniformProductAccuracyLog D (allocatedMixedPointCapLog m D p v) E + 1

def allocatedMixedJointSiteLog {A : Type*} [Semiring A] (m : ℕ) (D p v E : A) : A :=
  allocatedMixedSiteOutputLog m D p v (allocatedMixedAccuracyLog m D p v E)

noncomputable def allocatedMixedJointPrimitiveLog {A : Type*} [Semiring A] (m : ℕ) (p v E : A) : A :=
  allocatedMixedJointSiteLog m (allocatedComparisonDimension m p) p v E

theorem allocatedMixedPointCapLog_bounds (m : ℕ) {D p v : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) :
    0 ≤ allocatedMixedPointCapLog m D p v ∧
      allocatedActivePointCapLog m D p ≤ allocatedMixedPointCapLog m D p v ∧
      allocatedInactivePointCapLog m D p v ≤ allocatedMixedPointCapLog m D p v := by
  have hA := allocatedActivePointCapLog_nonneg m hD hp
  have hI := allocatedInactivePointCapLog_nonneg m hD hp hv
  unfold allocatedMixedPointCapLog
  exact ⟨by positivity, by linarith, by linarith⟩

theorem allocatedMixedSiteOutputLog_bounds (m : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedMixedSiteOutputLog m D p v E ∧
      allocatedActiveSiteOutputLog m D p E ≤ allocatedMixedSiteOutputLog m D p v E ∧
      allocatedInactiveSiteOutputLog m D p v E ≤ allocatedMixedSiteOutputLog m D p v E := by
  have hA := allocatedActiveSiteOutputLog_nonneg m hD hp hE
  have hI := (allocatedInactiveSiteOutputLog_bounds m hD hp hv hE).1
  unfold allocatedMixedSiteOutputLog
  exact ⟨by positivity, by linarith, by linarith⟩

theorem allocatedMixedJointLogs_nonneg (m : ℕ) {D p v E : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hv : 0 ≤ v) (hE : 0 ≤ E) :
    0 ≤ allocatedMixedAccuracyLog m D p v E ∧ 0 ≤ allocatedMixedJointSiteLog m D p v E := by
  have hT := (allocatedMixedPointCapLog_bounds m hD hp hv).1
  have hU := uniformProductAccuracyLog_nonneg hD hT hE
  have hA : 0 ≤ allocatedMixedAccuracyLog m D p v E := by
    unfold allocatedMixedAccuracyLog
    positivity
  exact ⟨hA, (allocatedMixedSiteOutputLog_bounds m hD hp hv hA).1⟩

theorem allocatedActiveSiteOutputLog_eval (m : ℕ) (D p E : Polynomial ℕ) (x : ℝ) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (allocatedActiveSiteOutputLog m D p E) =
      allocatedActiveSiteOutputLog m (Polynomial.eval₂ (Nat.castRingHom ℝ) x D)
        (Polynomial.eval₂ (Nat.castRingHom ℝ) x p) (Polynomial.eval₂ (Nat.castRingHom ℝ) x E) := by
  simp [allocatedActiveSiteOutputLog, siteExponentialOutputLog, allocatedActiveSiteBudgetLog,
    allocatedActiveSpectrumLog, allocatedActivePointCapLog, allocatedSpectrumCardEnvelope,
    allocatedGridTorusLog, allocatedSpectrumScaleLog, positiveRetainedComplexityLog,
    positiveRetainedDenominatorLog, positiveSpectrumCardLog, positiveRetainedFrequencyLog,
    positiveRetainedBiasLog, positiveModerateAccuracyLog, positiveModerateSpectrumLog,
    positiveModerateCoverLog, positiveModerateLengthLog, allocatedNaturalSiteLog,
    majorArcCoverLog, majorArcLengthLog, majorArcBiasLog, majorArcErrorLog,
    majorArcLocalizationLog, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow]

theorem allocatedInactiveSiteOutputLog_eval (m : ℕ) (D p v E : Polynomial ℕ) (x : ℝ) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (allocatedInactiveSiteOutputLog m D p v E) =
      allocatedInactiveSiteOutputLog m (Polynomial.eval₂ (Nat.castRingHom ℝ) x D)
        (Polynomial.eval₂ (Nat.castRingHom ℝ) x p) (Polynomial.eval₂ (Nat.castRingHom ℝ) x v)
        (Polynomial.eval₂ (Nat.castRingHom ℝ) x E) := by
  simp [allocatedInactiveSiteOutputLog, allocatedInactiveSiteBudgetLog,
    inactiveShortLipschitzLog, inactiveShortScaleLog, allocatedInactiveSupportLog,
    allocatedInactiveSpectrumLog, allocatedInactiveTorusLog, allocatedInactiveScaleLog,
    uniformRetainedComplexityLog, uniformSpectrumSizeLog, uniformSpectrumCardLog,
    uniformRetainedFrequencyLog, uniformRetainedDenominatorLog, uniformRetainedBiasLog,
    uniformBlockAccuracyLog, majorArcSpectrumLog, majorArcCoverLog, majorArcLengthLog,
    majorArcBiasLog, majorArcErrorLog, majorArcLocalizationLog,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow]

theorem allocatedMixedPointCapLog_eval (m : ℕ) (D p v : Polynomial ℕ) (x : ℝ) :
    Polynomial.eval₂ (Nat.castRingHom ℝ) x (allocatedMixedPointCapLog m D p v) =
      allocatedMixedPointCapLog m (Polynomial.eval₂ (Nat.castRingHom ℝ) x D)
        (Polynomial.eval₂ (Nat.castRingHom ℝ) x p) (Polynomial.eval₂ (Nat.castRingHom ℝ) x v) := by
  simp [allocatedMixedPointCapLog, allocatedActivePointCapLog, allocatedInactivePointCapLog,
    allocatedSpectrumCardEnvelope, allocatedGridTorusLog, allocatedSpectrumScaleLog,
    positiveSpectrumCardLog, positiveRetainedBiasLog, positiveModerateAccuracyLog,
    positiveModerateSpectrumLog, positiveModerateCoverLog, positiveModerateLengthLog,
    inactiveShortCapLog, inactiveShortScaleLog, allocatedInactiveSpectrumLog,
    allocatedInactiveTorusLog, allocatedInactiveScaleLog, uniformRetainedComplexityLog,
    uniformSpectrumSizeLog, uniformSpectrumCardLog, uniformRetainedFrequencyLog,
    uniformRetainedDenominatorLog, uniformRetainedBiasLog, uniformBlockAccuracyLog,
    majorArcSpectrumLog, majorArcCoverLog, majorArcLengthLog, majorArcBiasLog,
    majorArcErrorLog, majorArcLocalizationLog, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow]

theorem exists_allocatedMixedJointPrimitiveLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      allocatedMixedJointPrimitiveLog m p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := allocatedMixedJointPrimitiveLog m Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, allocatedMixedJointPrimitiveLog, allocatedMixedJointSiteLog,
    allocatedMixedSiteOutputLog, allocatedMixedAccuracyLog, uniformProductAccuracyLog,
    allocatedActiveSiteOutputLog_eval, allocatedInactiveSiteOutputLog_eval,
    allocatedMixedPointCapLog_eval, allocatedComparisonDimension, Polynomial.eval₂_pow] using hbound p hp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedConditionalSampledError
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem allocatedProbabilityMajorant_sample {m q : ℕ} {G X : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (laws : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      PMF (CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) a.val))
    (η A : ℝ≥0) (d : ℕ) [NeZero d]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : X → (Unit ⊕ Fin q) → ℤ) :
    allocatedProbabilityMajorant B U b S o laws η A d
        (physicalCubeEuclideanSample U d p hm z) =
      allocatedProbabilityMajorant B U b S o laws η A 1
        (physicalCubeEuclideanSample U 1 p hm z) := by
  unfold allocatedProbabilityMajorant
  rw [coveredJetAmbientTorus_sample]

theorem exists_allocated_probability_sampled_mass (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin q) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin q) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin q) U)] [BorelSpace (CoefficientTorus (K := Fin q) U)]
    (μ : Measure (CoefficientTorus (K := Fin q) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin q)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin q) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (laws : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      PMF (CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) a.val))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (_hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (_bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (η A : ℝ≥0) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P →
    let g := allocatedProbabilityMajorant B U b S o laws η A d
    let M := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => g (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
  obtain ⟨K, hK, htest⟩ := exists_physical_jet_integral_comparison m q
  refine ⟨K, hK, ?_⟩
  intro X _ _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth
    G _ I _ n B _ b R₀ σ S o laws _ hb Q _ bW
    η A C V hC hV δ L hδ hL hamb hδL O hLip hfreqP hcoeffP g M
  obtain ⟨F, inst, frequency, c, _hcard, hfreq, hsum, happrox⟩ :=
    exists_allocated_probability_standard_fourier B U b S o laws 1 η A C V
      hC hV hδ hL hamb hLip hδL
  let _ := inst
  simp only [Nat.cast_one, mul_one] at hfreq
  let g₁ := allocatedProbabilityMajorant B U b S o laws η A 1
  have hmass := allocatedProbabilityMajorant_integrable_mass B U b S o laws
    hb bW 1 ν η A C V hC hV
  obtain ⟨hZ, hclose⟩ := htest hP hn hdim U μ ν (by positivity) hfreqP frequency hfreq c
    (by positivity) hcoeffP hsum p hp hm 1 Nat.zero_lt_one (by simpa only [Nat.cast_one] using Real.one_le_exp hP) stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth g₁ hmass.1 hδ.le happrox
  have hbound : selectedResidueDensityMass stride cells W
      (fun z => g (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))) ≤ M + 2 * δ + ε := by
    have he := (abs_le.mp hclose).2
    have hm' : (∫ y, g₁ y ∂(Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))) ≤ M := hmass.2
    dsimp only [g]
    simp_rw [allocatedProbabilityMajorant_sample B U b S o laws η A d p hm]
    change selectedResidueDensityMass stride cells W
      (fun z => g₁ (physicalCubeEuclideanSample U 1 p hm (standardPhysicalCubeOutput z))) ≤ _
    linarith
  exact ⟨hZ, hbound⟩

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
variable (W : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow O a.val))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable [NeZero q]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "density" => allocatedSupportedGridJetDensity B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
local notation "weight" => allocatedGridWindowWeight B U b S O selected W laws
local notation "χ" => allocatedChartGridMultiplier B U b S O hb o bW d weight
local notation "profile" => allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (CM Cf : ℝ≥0) (hCM : 1 ≤ (CM : ℝ)) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)

local notation "amplitude" => Real.toNNReal (coefficientDeckPeriodCap O Q q) *
  CM ^ Fintype.card (LayerSamplerAxis I n) * Cf

include hCM hfb hm in
theorem allocatedSelectedConditionalError_le_probability_majorant
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (g : ((a : {a : {a // grid a} // selected a}) →
      CoefficientJetAxisRow O (Subtype.val (Subtype.val a))) → ℂ)
    {N ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hzero : ∀ z : ((a : {a : {a // grid a} // selected a}) →
      CoefficientJetAxisRow O (Subtype.val (Subtype.val a))), (∃ a, z a ∉ W a.val) →
        (∏ a, (laws a.val (z a)).toReal) = 0 ∧ g z = 0)
    (he : ∀ z : ((a : {a : {a // grid a} // selected a}) →
      CoefficientJetAxisRow O (Subtype.val (Subtype.val a))),
        ‖(N : ℂ) * ((∏ a, (laws a.val (z a)).toReal : ℝ) : ℂ) - g z‖ ≤ ε)
    (hW : ∀ a, selected a → (W a).Nonempty) (δ : ℝ≥0)
    (hbudget : (ε / N) * (∏ a : {a // grid a}, if selected a then ((W a).card : ℝ) else 1) ≤ δ)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    ‖allocatedSelectedConditionalError B U b hR hσ S x rows hb o bW d q y₀ hcell
      selected f g N y‖ ≤ allocatedProbabilityMajorant B U b S o
        (allocatedGridWindowPMF B U b S O selected W laws hW) δ amplitude d y := by
  let E := ε / N
  let gfull := allocatedSelectedGridExtension B U b hR hσ S x rows q
    (principalResidueLabel q y₀) hcell selected g N
  let a := allocatedChartGridMultiplier B U b S O hb o bW d density
  let c := allocatedComplexGridMultiplier B U b S O hb o bW d gfull
  let D : EuclideanJetLayers U O → ℂ := fun z =>
    ((a z * profile z : ℝ) : ℂ) - c z * (profile z : ℂ)
  have herror := allocatedSelectedGridExtension_error B U b hR hσ S x rows q
    (principalResidueLabel q y₀) hcell selected W g hN hzero he
  have hF := allocatedLongProfileDensity_period_bound (Q := Q) B U b S x rows q (residue)
    (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
    d q hperiod CM Cf hCM hm f hfb
  have hmajor : E * |χ y * profile y| ≤ allocatedProbabilityMajorant B U b S o
      (allocatedGridWindowPMF B U b S O selected W laws hW) δ amplitude d y := by
    simpa only [allocatedWholeMaskedGridlessProfile] using
      (allocatedGridlessWindow_le_probability_majorant B U b S x
        (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
        rows hb o bW d selected W laws hW
        (allocatedLongProfileDensity B U b S x rows q (residue) f)
        E (div_nonneg hε hN.le) δ amplitude hbudget hF C V hC hV y)
  simp only [allocatedSelectedConditionalError,
    allocatedWholeMaskedCoveredProfile_conditional_mean B U b hR hσ S x rows hb o bW d
      q y₀ hcell hperiod f]
  change ‖D y‖ ≤ _
  have hχ : 0 ≤ χ y := allocatedChartGridMultiplier_nonneg B U b S O hb o bW d weight
    (allocatedGridWindowWeight_nonneg B U b S O selected W laws) y
  have heq : D y = ((a y : ℂ) - c y) * (profile y : ℂ) := by
    dsimp only [D]
    push_cast
    ring
  calc
    ‖D y‖ = ‖(a y : ℂ) - c y‖ * |profile y| := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (E * χ y) * |profile y| := mul_le_mul_of_nonneg_right
      (allocatedGridMultiplier_error B U b S O hb o bW d density gfull weight E herror y)
      (abs_nonneg _)
    _ = E * |χ y * profile y| := by rw [abs_mul, abs_of_nonneg hχ]; ring
    _ ≤ _ := hmajor

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_conditional_sampled_error (m dim : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := Fin dim) U)]
    [MeasurableSpace (CoefficientTorus (K := Fin dim) U)] [BorelSpace (CoefficientTorus (K := Fin dim) U)]
    (μ : Measure (CoefficientTorus (K := Fin dim) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (d : ℕ) [NeZero d]
    (stride : X → ℕ) (_hs : ∀ x, 0 < stride x)
    {R S₀ ρ ε : ℝ} (_hS : 0 ≤ S₀) (_hSP : S₀ ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ x, (stride x : ℝ) ≤ S₀)
    (H : X → ℝ) (_hsize : ∀ x, Real.exp ((P + K) ^ K) ≤ H x)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H R (U j) (p j))
    (_hR : Real.exp ((P + K) ^ K) ≤ R)
    (cells : Finset (ColumnResiduePattern (Option (Fin dim)) X stride)) (_hcells : cells.Nonempty)
    (W : Option (Fin dim) × X → ℝ) (_hW : ∀ z, 0 < W z) (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R₀ σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R₀ σ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR₀ : ∀ j, 0 < R₀ j) (hσ : ∀ j, 0 < σ j)
    [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
    (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    (modulus : ℕ) [NeZero modulus]
    (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
    (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel modulus y = principalResidueLabel modulus y₀)))
    (selected : {a // allocatedGridAxis (I := I) U b S.value a} → Prop) [DecidablePred selected]
    (windows : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a}, Finset (CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) a.val))
    (_hwindows : ∀ a, selected a → (windows a).Nonempty)
    (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, BoundedBooleanJet (Fin dim) (a.val.1.val + 1)) → ℝ) → ℝ)
    (CM Cf : ℝ≥0) (_hCM : 1 ≤ (CM : ℝ)) (_hfb : ∀ v, |f v| ≤ Cf)
    (_hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) j modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
        (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) j
        (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) modulus) z ∧
      allocatedIntegerKernelMask B U b S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) j modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
        (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) j
        (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) modulus) z ≤ CM)
    (approx : ((a : {a : {a // allocatedGridAxis (I := I) U b S.value a} // selected a}) →
      CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) a.val.val) → ℂ)
    {N εgrid : ℝ} (_hN : 0 < N) (_hεgrid : 0 ≤ εgrid)
    (_hzero : ∀ z : ((a : {a : {a // allocatedGridAxis (I := I) U b S.value a} // selected a}) →
      CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) a.val.val), (∃ a, z a ∉ windows a.val) →
        (∏ a, (allocatedSupportedGridJetPMF B U b hR₀ hσ S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) modulus (principalResidueLabel modulus y₀) hcell a.val (z a)).toReal) = 0 ∧ approx z = 0)
    (_hpoint : ∀ z : ((a : {a : {a // allocatedGridAxis (I := I) U b S.value a} // selected a}) →
      CoefficientJetAxisRow (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) a.val.val),
        ‖(N : ℂ) * ((∏ a, (allocatedSupportedGridJetPMF B U b hR₀ hσ S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) modulus (principalResidueLabel modulus y₀) hcell a.val (z a)).toReal : ℝ) : ℂ) - approx z‖ ≤ εgrid)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (_hperiod : ∀ j, integerScalarLattice ((fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) ((fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) j)).mulVecLin.range)
    (η : ℝ≥0)
    (_hbudget : (εgrid / N) * (∏ a : {a // allocatedGridAxis (I := I) U b S.value a},
      if selected a then ((windows a).card : ℝ) else 1) ≤ η)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    {δ L : ℝ} (_hδ : 0 < δ) (_hL : 0 ≤ L)
    (_hamb : (Fintype.card (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)) J) : ℝ) ≤ L)
    (_hδL : δ⁻¹ ≤ Real.exp L),
    let O := fun j : Fin m => BoundedBooleanJet (Fin dim) (j.val + 1)
    let A := Real.toNNReal (coefficientDeckPeriodCap O Q modulus) * CM ^ Fintype.card (LayerSamplerAxis I n) * Cf
    (allocatedErrorKernelLip B U b S (O := O) η A C V : ℝ) ≤ Real.exp L →
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedErrorKernelCap B U b S (O := O) η A V ≤ Real.exp P →
    let error := allocatedSelectedConditionalError B U b hR₀ hσ S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
      hb o bW d modulus y₀ hcell selected f approx N
    let M := (η : ℝ) * A *
      (2 * (∑ j, (C j : ℝ) * ((Fintype.card (J j) : ℝ) + 1)) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O a.1)
    ∃ _hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells W z,
      selectedResidueDensityMass stride cells W
        (fun z => ‖error (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z))‖) ≤ M + 2 * δ + ε := by
  obtain ⟨K, hK, htest⟩ := exists_allocated_probability_sampled_mass m dim
  refine ⟨K, hK, ?_⟩
  intro X _ _ J _ P hP hn hdim U _ _ _ μ _ _ ν _ _ p hp hm d _ stride hs R S₀ ρ ε
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth
    G _ I _ n B _ b R₀ σ S o hR₀ hσ _ _ x modulus _ y₀ hcell selected _ windows hwindows
    f CM Cf hCM hfb hmask approx N εgrid hN hεgrid hzero hpoint _ hb Q _ bW
    hperiod η hbudget C V hC hV δ L hδ hL hamb hδL O A hLip hfreqP hcoeffP error M
  let laws := allocatedSupportedGridJetPMF B U b hR₀ hσ S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim))) modulus (principalResidueLabel modulus y₀) hcell
  let aux := allocatedGridWindowPMF B U b S O selected windows laws hwindows
  have herror := allocatedSelectedConditionalError_le_probability_majorant B U b hR₀ hσ S x (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) (j.val + 1) → Finset (Fin dim)))
    hb o bW d modulus y₀ hcell selected windows f CM Cf hCM hfb hmask hperiod
    approx hN hεgrid hzero hpoint hwindows η hbudget C V hC hV
  obtain ⟨hZ, hbound⟩ := htest hP hn hdim U μ ν p hp hm d stride hs
    hS hSP hρ hε hρP hεP hstride H hsize hrank hR cells hcells W hW hwidth
    B b S o aux hb bW η A C V hC hV hδ hL hamb hδL hLip hfreqP hcoeffP
  refine ⟨hZ, ?_⟩
  exact (selectedResidueDensityMass_mono stride cells W hW hZ
    (fun z => herror (physicalCubeEuclideanSample U d p hm (standardPhysicalCubeOutput z)))).trans hbound

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedWindowMixedSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} (d : ℕ)
variable (x : G → IntegerScalarCubeBox α S.value) (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "active" => allocatedActiveGrid B U b S
local notation "split" => coefficientJetAxisSplit O I n grid
local notation "laws" => allocatedSupportedGridJetPMF B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell

variable (T : Fin m → ℝ)
variable (hTi : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
variable (hTw : ∀ j i, allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤ T j)

include hTi hTw in
set_option maxHeartbeats 700000 in
theorem allocatedWindowMixed_coordinate_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (z : MixedCoveredJetSource I O E n d)
    (hw : allocatedActiveWindowCondition B U b S rowSets d z)
    (hi : (∏ a : {a : {a // grid a} // ¬active a}, (laws a.val ((split z.1).1 a.val)).toReal) ≠ 0)
    (hl : ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |allocatedLongJetRealCoordinates B U b S ((split z.1).2) ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (j : Fin m) (t : O j) :
    (∀ i, |(z.1 j).1 i t| ≤ T j * R j) ∧
      (∀ i, |((z.1 j).2 i t : ℝ) / basisAxisScale (b j) i| ≤ T j * R j) := by
  constructor
  · intro i
    exact hl ⟨⟨j, Sum.inl i⟩, by change ¬False; exact not_false⟩ t
  · intro i
    by_cases hg : grid ⟨j, Sum.inr i⟩
    · let a : {a // grid a} := ⟨⟨j, Sum.inr i⟩, hg⟩
      by_cases ha : active a
      · have hwn := hw ⟨a, ha⟩
        change (z.1 j).2 i ∈ naturalScaleIntegerWindow (rowSets j)
          (allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩)
          (allocatedPrincipalGridScale (G := G) B U b (R := R) j i) at hwn
        exact (allocatedActiveWindow_scaled_bound B U b hR S rowSets j i ha _ hwn t).trans
          (mul_le_mul_of_nonneg_right (hTw j i) (hR j).le)
      · have hp : (laws a ((split z.1).1 a)).toReal ≠ 0 := by
          intro hzero
          apply hi
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨a, ha⟩ : {a : {a // grid a} // ¬active a})) ?_
          exact hzero
        exact (allocatedSupportedGridJetPMF_scaled_support_bound B U b hR hσ S x rows q
          (principalResidueLabel q y₀) hcell j (hσ1 j) i hg ((z.1 j).2 i) hp t).trans
          (mul_le_mul_of_nonneg_right (hTi j) (hR j).le)
    · exact hl ⟨⟨j, Sum.inr i⟩, hg⟩ t

variable [∀ j, Fintype (E j)] [NeZero d]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

include hTi hTw in
theorem allocatedActiveWindowPrefactor_sites_quarter
    (hT : ∀ j, 0 ≤ T j) (hσ1 : ∀ j, σ j ≤ 1)
    (hf : ∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, (rowSets j).card * (C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j))) ≤ 1 / 4)
    (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)))
    (hne : allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z ≠ 0)
    (s : Finset α) :
    mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  obtain ⟨hw, hi, hl⟩ := allocatedActiveWindowPrefactor_support B U b S rowSets d hR hσ
    x hb o bW q y₀ hcell f z hz hne
  apply mixedCoveredRowsSiteValue_mem_quarter rowSets U o b d z
    (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (T j * R j)))
    (fun j => mul_nonneg (hC j) (mul_nonneg (by positivity) (mul_nonneg (hT j) (hR j).le)))
    _ hbudget s
  intro j t
  obtain ⟨hr, hz⟩ := allocatedWindowMixed_coordinate_bounds B U b hR hσ S rowSets d x q y₀ hcell
    T hTi hTw hσ1 z hw hi (hf _ hl) j t
  exact mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (mul_nonneg (hT j) (hR j).le) (hchart j) _ _ hr hz

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedMixedFixedSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

local notation "degree" => Fin.val j + 1
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hq in
theorem exists_allocated_inactive_fixed_support_site_expansion
    [Nonempty (B ⟨j, Sum.inr i⟩)] {D P p v ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val (rowSets j).card (degree * (rowSets j).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let O := allocatedInactiveSiteOutputLog m D p v E
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rowSets j, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ (rowSets j).card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ 2 * ε := by
  have hQ := (allocatedInactiveSiteBudgetLog_bounds m hD.nonneg hp hv hE).1
  obtain ⟨hHQ, hεQ, hLQ, hshortCap, hshortLip, herror⟩ :=
    allocatedInactiveSite_construction_bounds B rowSets hD hα hP hp hv hPp hε hε1 hE hεE q hqv ⟨j, i⟩
  obtain ⟨e, he, herr⟩ := exists_allocated_inactive_natural_site_expansion_all_cases
    B U b S j i q hq r hR hσ (rowSets j) P ε hsize hgamma hsmall hcell hgrid hσ1 A hA
    hprimitive hε hε1 hrows hB hε hQ hHQ hεQ hLQ hshortCap hshortLip herror
  obtain ⟨hT, hperiod, hC, hL⟩ := allocatedInactiveSite_output_bounds B rowSets hD hα hP hp hv hPp
    hε hε1 hE hεE ⟨j, i⟩
  refine ⟨e, he.mono hT hperiod hC ?_ (allocatedInactiveSiteRadius_exp_bound B rowSets hD ⟨j, i⟩), ?_⟩
  · exact_mod_cast hL
  · intro x y hy
    simpa only [two_mul] using herr x y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

local notation "degree" => Fin.val j + 1
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "torus" => allocatedGridTorusFactor B α (Sigma.mk j i)
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hq in
theorem exists_allocated_active_fixed_support_site_expansion
    {D P p ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hactive : S.value ^ degree < basisAxisScale (b j) i)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ S.value)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : positiveModerateSpectrumBlockCount j.val (rowSets j).card
      ((layerTailDegree m + 2) * (rowSets j).card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let O := allocatedActiveSiteOutputLog m D p E
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rowSets j, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ (rowSets j).card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i (rowSets j) x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ 2 * ε := by
  let M : ℕ := torus * scale
  have htorus : 0 < torus := blockTorusFactor_pos _ _ _ _
  let : NeZero M := ⟨(Nat.mul_pos htorus (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)).ne'⟩
  let Q := allocatedActiveSiteBudgetLog m D p E
  obtain ⟨hQ, hcapQ, hspecQ, _⟩ := allocatedActiveSiteBudgetLog_bounds m hD.nonneg hp hE
  obtain ⟨hHQ, hεQ, hLQ⟩ := allocatedActiveSite_construction_bounds B rowSets hD hα hP hp hPp hε hE hεE ⟨j, i⟩
  obtain ⟨e, he, herr⟩ := exists_allocated_scalar_site_expansion (M := M) B U b hR hσ S q r j i
    hactive hq hsize (rowSets j) P ε hcell hgrid hgamma L hL hcP hsP rfl hrows hB hε hε1 hε hQ hHQ hεQ hLQ
  have hcard := allocatedNaturalGridSpectrum_cover_card (M := M) B U b hR S j i hactive hgrid hgamma hP
    (Nat.cast_nonneg torus) (by simp only [M, Nat.cast_mul]; exact le_rfl) (rowSets j) hε hε1
  have hs := allocatedActiveSpectrum_exp_bounds B rowSets hD hα hP hp hPp hε hE hεE ⟨j, i⟩
  have hspecQ' : allocatedActiveSpectrumLog m D p E ≤ Q := by
    have hnonneg := hD.nonneg
    linarith only [hspecQ, hnonneg]
  have hcardQ := hcard.trans (hs.1.trans (Real.exp_le_exp.mpr hspecQ'))
  have hperiodQ := hs.2.2.trans (Real.exp_le_exp.mpr hspecQ')
  have hcap := allocatedActivePointCap_exp_bound B rowSets hD hα hP hp hPp ⟨j, i⟩
  have hcapQ' : allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) ≤ Real.exp Q :=
    (le_trans (by linarith : allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) ≤
      allocatedGridPointCap B P ⟨j, i⟩ (rowSets j) + 1) hcap).trans
      (Real.exp_le_exp.mpr (by linarith only [hcapQ, hE]))
  have hsites : Fintype.card (Finset α) ≤ 2 ^ (m + 1) := by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by norm_num) hα
  obtain ⟨hT, hperiod, hC, hLip, _⟩ := siteExponentialOutput_bounds
    (2 ^ (m + 1)) (Fintype.card (Finset α)) hsites hQ hcardQ hperiodQ hcapQ'
  have hfixed : allocatedNaturalSiteRadius (G := G) B j i (rowSets j) + 1 / 4 ≤
      Real.exp (allocatedInactiveSupportLog D) :=
    (allocatedNaturalSiteRadius_exp_bound B rowSets hD j i).trans (Real.exp_le_exp.mpr (by
      unfold allocatedNaturalSiteLog allocatedInactiveSupportLog
      linarith))
  refine ⟨e, he.mono hT hperiod hC ?_ hfixed, ?_⟩
  · exact_mod_cast hLip
  · intro x y hy
    simpa only [two_mul] using herr x y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))

local notation "rows" => fun a : A => rowSets (Sigma.fst (selected a))
local notation "axisN" => fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))

include hq in
theorem exists_allocated_mixed_fixed_support_joint_site_expansion
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun j => (rowSets j : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E) (hδE : δ⁻¹ ≤ Real.exp E)
    (hselected : Function.Injective selected)
    (hsize : (Fintype.card α + 1) * q ≤ S.value)
    (hgamma : ∀ a, principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)) ≤ 1)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hcP : scalarCubePrimitiveEnvelope Empty L 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α L 1 0 q ≤ P)
    (hrows : ∀ a t, t ∈ (rows) a → t.card ≤ (selected a).1.val + 1)
    (hB : ∀ a, max
      (positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
        ((layerTailDegree m + 2) * ((rows) a).card))
      (uniformSpectrumBlockCount (selected a).1.val ((rows) a).card
        (((selected a).1.val + 1) * ((rows) a).card)) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) :
    let O := allocatedMixedJointSiteLog m D p v E
    ∃ e : A → ScalarSiteExpansion.{uα,uα} (Finset α),
      (∀ a, (e a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → A → ℤ),
        (∀ a t, t ∉ (rows) a → booleanCoefficient (fun s => y s a) t = 0) →
        ‖(((∏ a, ((axisN) a : ℝ) ^ ((rows) a).card) *
          (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell selected (rows) x
            (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
          siteFamilyEval e y (fun s a => (y s a : ℝ) / (axisN) a)‖ ≤ δ := by
  let C := Real.exp (allocatedMixedPointCapLog m D p v)
  let τ := uniformProductAccuracy (Fintype.card A) C δ
  let O := allocatedMixedJointSiteLog m D p v E
  have hC : 0 ≤ C := (Real.exp_pos _).le
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec (Fintype.card A) hC hδ
  have hε : 0 < τ / 2 := half_pos hτ
  have hε1 : τ / 2 ≤ 1 := by linarith only [hτ1]
  have hcount : (Fintype.card A : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected hselected)).trans
      (allocatedIntegerAxes_card_le B rowSets hD)
  obtain ⟨hcapLog, hcapA, hcapI⟩ := allocatedMixedPointCapLog_bounds m hD.nonneg hp hv
  have hτinv := uniformProductAccuracy_inverse_exp_bound (Fintype.card A) hC hδ hD.nonneg hcapLog hE
    hcount (le_refl C) hδE
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hεinv : (τ / 2)⁻¹ ≤ Real.exp (allocatedMixedAccuracyLog m D p v E) := by
    rw [inv_div, div_eq_mul_inv]
    have hb := (mul_le_mul htwo hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
    exact hb.trans_eq (by unfold allocatedMixedAccuracyLog; congr 1; ring)
  have haccuracy := (allocatedMixedJointLogs_nonneg m hD.nonneg hp hv hE).1
  obtain ⟨_, houtA, houtI⟩ := allocatedMixedSiteOutputLog_bounds m hD.nonneg hp hv haccuracy
  have hAout : Real.exp (allocatedActiveSiteOutputLog m D p (allocatedMixedAccuracyLog m D p v E)) ≤
      Real.exp O := Real.exp_le_exp.mpr houtA
  have hIout : Real.exp (allocatedInactiveSiteOutputLog m D p v (allocatedMixedAccuracyLog m D p v E)) ≤
      Real.exp O := Real.exp_le_exp.mpr houtI
  have hS1 : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hBa (a : A) : positiveModerateSpectrumBlockCount (selected a).1.val ((rows) a).card
      ((layerTailDegree m + 2) * ((rows) a).card) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) :=
    (le_max_left _ _).trans (hB a)
  have hBi (a : A) : uniformSpectrumBlockCount (selected a).1.val ((rows) a).card
      (((selected a).1.val + 1) * ((rows) a).card) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) :=
    (le_max_right _ _).trans (hB a)
  have hnonempty (a : A) : Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩) := by
    have hi := hBi a
    unfold uniformSpectrumBlockCount at hi
    exact Fintype.card_pos_iff.mp (by omega)
  have heach (a : A) : ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ (rows) a, booleanCoefficient y t = 0) →
        ‖((((axisN) a : ℝ) ^ ((rows) a).card *
          (allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell (selected a).1 (selected a).2
            ((rows) a) x (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
          e.integerEval ((axisN) a) y‖ ≤ 2 * (τ / 2) := by
    by_cases ha : S.value ^ ((selected a).1.val + 1) < basisAxisScale (b (selected a).1) (selected a).2
    · obtain ⟨e, he, herr⟩ := exists_allocated_active_fixed_support_site_expansion
        B U b S hR hσ rowSets (selected a).1 (selected a).2 q hq r hD hα hP hp hPp
        hε hε1 haccuracy hεinv ha hsize ((hgamma a).trans hS1) hcell (hgrid a) L hL hcP hsP
        (hrows a) (hBa a)
      exact ⟨e, he.mono hAout hAout hAout (by exact_mod_cast hAout) le_rfl, herr⟩
    · let : Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩) := hnonempty a
      obtain ⟨e, he, herr⟩ := exists_allocated_inactive_fixed_support_site_expansion
        B U b S hR hσ rowSets (selected a).1 (selected a).2 q hq r hD hα hP hp hv hPp hqv
        hε hε1 haccuracy hεinv hsize (hgamma a) (le_of_not_gt ha) hcell (hgrid a) (hσ1 a) L hL hsP
        (hrows a) (hBi a)
      exact ⟨e, he.mono hIout hIout hIout (by exact_mod_cast hIout) le_rfl, herr⟩
  choose e hb he using heach
  refine ⟨e, hb, ?_⟩
  apply allocatedJointGrid_site_approximation B U b hR hσ S q r hcell selected (rows)
    hselected hgrid (axisN) e hC hδ
  · intro a x z
    by_cases ha : S.value ^ ((selected a).1.val + 1) < basisAxisScale (b (selected a).1) (selected a).2
    · exact (allocatedActiveGrid_norm_exp_bound B U b S hR hσ rowSets
        (selected a).1 (selected a).2 q hq r hD hα hP hp hPp ha hsize ((hgamma a).trans hS1)
        hcell (hgrid a) L hL hcP hsP (hrows a) (hBa a) x z).trans (Real.exp_le_exp.mpr hcapA)
    · let : Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩) := hnonempty a
      exact (allocatedInactiveGrid_norm_exp_bound B U b S hR hσ rowSets
        (selected a).1 (selected a).2 q hq r hD hα hP hp hv hPp hqv hsize (hgamma a) (le_of_not_gt ha)
        hcell (hgrid a) L hL hsP (hrows a) (hBi a) x z).trans (Real.exp_le_exp.mpr hcapI)
  · intro a x y hy
    have herr := he a x y hy
    have hcancel : (2 : ℝ) * (τ / 2) = τ := by ring
    simpa only [hcancel] using herr

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedIdealPhysicalCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} {A S : Type*} [Fintype A]
variable (e : A → ScalarSiteExpansion S) (selected : A → Σ j : Fin m, Fin (n j))
variable (k : ∀ a, (e a).Term) (s : S)

local notation "period" => commonSitePeriod e k
local notation "scale" => (fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a)))

theorem exists_allocated_cover_site_factor (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))) :
    ∃ g : ((Σ j, J j) → UnitAddCircle) → ℂ,
      LipschitzWith (2 * max (((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * period) (4 * period)) g ∧
      (∀ y, ‖g y‖ ≤ 2) ∧
      ∀ (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g (fun a => ((((u a.1).val a.2) / period : ℝ) : UnitAddCircle)) =
          siteFamilyFactor e k s (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
            (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) / (scale) a) := by
  classical
  let : NeZero period := ⟨(commonSitePeriod_pos e he k).ne'⟩
  let residue := fun (r : ∀ j, Fin (n j) → ZMod period) (a : A) =>
    ZMod.castHom (commonSitePeriod_dvd e k a) (ZMod ((e a).period (k a))) (r (selected a).1 (selected a).2)
  let F := fun (r : ∀ j, Fin (n j) → ZMod period) (v : (Σ j, J j) → ℝ) =>
    allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s (residue r)
      (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered v))
  have hF (r : ∀ j, Fin (n j) → ZMod period) :
      LipschitzWith (((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j))) (F r) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    have hc := (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR Cforward hforward K hK).dist_le_mul
      (singleSiteFromLayered v) (singleSiteFromLayered w)
    have hs := singleSiteFromLayered_lipschitz.dist_le_mul v w
    simp only [NNReal.coe_one, one_mul] at hs
    have hd := hc.trans (mul_le_mul_of_nonneg_left hs (NNReal.coe_nonneg _))
    have ht := (allocatedFullGridSiteFactor_bounds B U b e selected hR he Q hQ k s (residue r)).2.dist_le_mul
      (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered v))
      (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered w))
    simpa only [NNReal.coe_mul, mul_assoc] using
      ht.trans (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg _))
  have hB (r : ∀ j, Fin (n j) → ZMod period) (v : (Σ j, J j) → ℝ) : ‖F r v‖ ≤ 1 :=
    (allocatedFullGridSiteFactor_bounds B U b e selected hR he Q hQ k s (residue r)).1 _
  obtain ⟨g, hg, hgb, hvalue⟩ := exists_layered_cover_site_extension
    (fun j => euclideanSubspace (U j)) bW b hb period F
    (((Fintype.card A * L) * Q) * (K * ∑ j, Cforward j * Fintype.card (J j))) 1 hF hB
  refine ⟨g, ?_, ?_, ?_⟩
  · simpa only [mul_one] using hg
  · simpa using hgb
  · intro u w hu hw
    have hval := hvalue u (fun j => orthonormalMixedChart (o j) (w j)) hu hw
    change g _ = allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
      (fun a => ZMod.castHom (commonSitePeriod_dvd e k a) (ZMod ((e a).period (k a)))
        ((w (selected a).1).2 (selected a).2 : ZMod period))
      (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered
        (fun a : Σ j, J j => normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
          (orthonormalMixedChart (o a.1) (w a.1)) a.2))) at hval
    simp only [map_intCast] at hval
    rw [allocatedFullAmbientSiteCoordinates_layered_point,
      allocatedFullGridSiteFactor_point B U b e selected hR k s] at hval
    exact hval

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem lipschitz_complex_div_two {X : Type*} [PseudoMetricSpace X]
    (f : X → ℂ) (K : ℝ≥0) (hf : LipschitzWith (2 * K) f) :
    LipschitzWith K (fun x => f x / 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_div, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h := hf.dist_le_mul x y
  simp only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] at h
  nlinarith only [h]

theorem complex_div_two_norm_le {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖z / 2‖ ≤ 1 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, h2]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using hz)

theorem two_scaled_product_identity {S : Type*} [Fintype S] (c : ℂ) (f : S → ℂ) :
    ((2 : ℂ) ^ Fintype.card S * c) * (∏ s, f s / 2) = c * ∏ s, f s := by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  have h2 : (2 : ℂ) ^ Fintype.card S ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2]

attribute [local instance] ScalarSiteExpansion.termFinite

noncomputable def coverSiteCoefficient {A S : Type*} [Fintype A] [Fintype S]
    (e : A → ScalarSiteExpansion S) (k : ∀ a, (e a).Term) : ℂ :=
  (2 : ℂ) ^ Fintype.card S * siteFamilyCoefficient e k

theorem coverSiteCoefficient_bound {A S : Type*} [Fintype A] [Fintype S]
    (e : A → ScalarSiteExpansion S) {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a)) :
    (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card S * ∏ a, C a := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  simp only [coverSiteCoefficient, norm_mul, norm_pow, h2, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (siteFamily_coefficient_le e he) (by positivity)

namespace VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} {A S : Type*} [Fintype A] [Fintype S]
variable (e : A → ScalarSiteExpansion S) (selected : A → Σ j : Fin m, Fin (n j))

local notation "scale" => (fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a)))

theorem exists_allocated_cover_site_expansion (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))) :
    ∃ g : (∀ a, (e a).Term) → S → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card S * ∏ a, C a ∧
      ∀ (u : S → ∀ j, euclideanSubspace (U j)) (w : S → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ s j, (QuotientAddGroup.mk (u s j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w s j))) →
        (∀ s j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w s j)) i| ≤ 1 / 4) →
        (∑ k, coverSiteCoefficient e k * ∏ s,
          g k s (fun a => ((((u s a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle))) =
          siteFamilyEval e (fun s a => (w s (selected a).1).2 (selected a).2)
            (fun s a => ((w s (selected a).1).2 (selected a).2 : ℝ) / (scale) a) := by
  have hex (k : ∀ a, (e a).Term) (s : S) := exists_allocated_cover_site_factor (G := G)
    B U b e selected k s hR he Q hQ o Cforward hforward K hK hb bW
  choose raw hLip hNorm hValue using hex
  let g := fun k s v => raw k s v / 2
  refine ⟨g, ?_, coverSiteCoefficient_bound e he, ?_⟩
  · intro k s
    exact ⟨lipschitz_complex_div_two (raw k s) _ (hLip k s),
      fun v => complex_div_two_norm_le (hNorm k s v)⟩
  · intro u w hu hw
    have hv (k : ∀ a, (e a).Term) (s : S) := hValue k s (u s) (w s) (hu s) (hw s)
    dsimp only [g]
    simp_rw [hv]
    unfold siteFamilyEval coverSiteCoefficient
    apply Finset.sum_congr rfl
    intro k _
    exact two_scaled_product_identity (siteFamilyCoefficient e k) _

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal
attribute [local instance] ScalarSiteExpansion.termFinite

open Module Submodule

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} {A S : Type*} [Fintype A] [Fintype S]
variable (e : A → ScalarSiteExpansion S) (selected : A → Σ j : Fin m, Fin (n j))

local notation "scale" => (fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a)))

theorem exists_allocated_normalized_cover_site_expansion (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {E : Fin m → Type*} [∀ j, Fintype (E j)]
    (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))) :
    ∃ g : (∀ a, (e a).Term) → S → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card S * ∏ a, C a ∧
      (∀ k s (u : ∀ j, euclideanSubspace (U j)) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ j, (QuotientAddGroup.mk (u j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w j))) →
        (∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) →
        g k s (fun a => ((((u a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
            (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
            (allocatedFullMixedSiteValue (R := R) U b w) / 2) ∧
      ∀ (u : S → ∀ j, euclideanSubspace (U j)) (w : S → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)),
        (∀ s j, (QuotientAddGroup.mk (u s j) : euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
          normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j) (orthonormalMixedChart (o j) (w s j))) →
        (∀ s j i, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w s j)) i| ≤ 1 / 4) →
        (∑ k, coverSiteCoefficient e k * ∏ s,
          g k s (fun a => ((((u s a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle))) =
          siteFamilyEval e (fun s a => (w s (selected a).1).2 (selected a).2)
            (fun s a => ((w s (selected a).1).2 (selected a).2 : ℝ) / (scale) a) := by
  have hex (k : ∀ a, (e a).Term) (s : S) := exists_allocated_cover_site_factor (G := G)
    B U b e selected k s hR he Q hQ o Cforward hforward K hK hb bW
  choose raw hLip hNorm hValue using hex
  let g := fun k s v => raw k s v / 2
  refine ⟨g, ?_, coverSiteCoefficient_bound e he, ?_, ?_⟩
  · intro k s
    exact ⟨lipschitz_complex_div_two (raw k s) _ (hLip k s),
      fun v => complex_div_two_norm_le (hNorm k s v)⟩
  · intro k s u w hu hw
    rw [allocatedFullGridSiteFactor_point B U b e selected hR k s _ w]
    exact congrArg (fun z : ℂ => z / 2) (hValue k s u w hu hw)
  · intro u w hu hw
    have hv (k : ∀ a, (e a).Term) (s : S) := hValue k s (u s) (w s) (hu s) (hw s)
    dsimp only [g]
    simp_rw [hv]
    unfold siteFamilyEval coverSiteCoefficient
    apply Finset.sum_congr rfl
    intro k _
    exact two_scaled_product_identity (siteFamilyCoefficient e k) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

universe uα

attribute [local instance] ScalarSiteExpansion.termFinite

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "ambient" => JetAmbientIndex (fun _ : Fin m => Unit) J

@[instance_reducible]
noncomputable def activeAmbientAxisDecidableEq : DecidableEq activeAxes := Classical.decEq _

attribute [local instance 2000] activeAmbientAxisDecidableEq

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{uα,uα} (Finset α))

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "lipBound" => (fun (L Q D : ℝ≥0) (Cforward : Fin m → ℝ≥0) (K : ℝ≥0) =>
  max (((Fintype.card activeAxes * L) * Q) * (K * ∑ j, Cforward j * Fintype.card (J j))) (2 * D))

noncomputable def allocatedActiveAmbientPoint (k : ∀ a, (e a).Term)
    (z : MixedCoveredJetSource I O E n d) (s : Finset α) :
    (activeAxes → UnitAddCircle) × (ambient → UnitAddCircle) :=
  ((fun a => (↑((((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () : ℝ) /
    (e a).period (k a)) : UnitAddCircle)),
    coveredJetAmbientTorus U d (coveredRowsSiteValue rowSets U (chart z) s))

noncomputable def allocatedActiveAmbientSum
    (g : (∀ a, (e a).Term) → Finset α → (activeAxes → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ)
    (z : MixedCoveredJetSource I O E n d) : ℂ :=
  ∑ k, periodicAmbientSiteCoefficient e k * ∏ s,
    g k s (allocatedActiveAmbientPoint B U b S rowSets o hb bW d e k z s)

omit [Fintype α] in
theorem allocatedActiveAmbientPoint_chart (k : ∀ a, (e a).Term)
    (z : MixedCoveredJetSource I O E n d) (s : Finset α) :
    allocatedActiveAmbientPoint B U b S rowSets o hb bW d e k z s =
      ((fun a => (↑((((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () : ℝ) /
        (e a).period (k a)) : UnitAddCircle)),
      coveredJetAmbientTorus U d (chart (mixedCoveredRowsSiteValue rowSets d z s))) := by
  rw [mixedCoveredRowsSiteValue_chart]
  rfl

theorem allocatedActiveAmbientSum_chart
    (g : (∀ a, (e a).Term) → Finset α → (activeAxes → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ)
    (z : MixedCoveredJetSource I O E n d) :
    allocatedActiveAmbientSum B U b S rowSets o hb bW d e g z =
      ∑ k, periodicAmbientSiteCoefficient e k * ∏ s,
        g k s ((fun a => (↑((((mixedCoveredRowsSiteValue rowSets d z s).1 (ig a.val).1).2 (ig a.val).2 () : ℝ) /
          (e a).period (k a)) : UnitAddCircle)),
          coveredJetAmbientTorus U d (chart (mixedCoveredRowsSiteValue rowSets d z s))) := by
  unfold allocatedActiveAmbientSum
  simp_rw [allocatedActiveAmbientPoint_chart]

def ActiveAmbientRepresentation (L : ℝ≥0) : Prop :=
  ∃ g : (∀ a, (e a).Term) → Finset α → (activeAxes → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
    (∀ k s, LipschitzWith L (g k s) ∧ ∀ p, ‖g k s p‖ ≤ 1) ∧
    ∀ z : MixedCoveredJetSource I O E n d,
      (∀ s, mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion U o b d
        (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) →
      allocatedActiveAmbientSum B U b S rowSets o hb bW d e g z =
        allocatedActiveSiteApproximation B U b S rowSets e
          (allocatedActiveRowsOfMixed B U b S rowSets z.1)

theorem exists_allocated_active_ambient_representation (hR : ∀ j, 0 < R j)
    {T V C H : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (D : ℝ≥0) (hD : ∀ a, V a ≤ D)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    ActiveAmbientRepresentation B U b S rowSets o hb bW d e (lipBound L Q D Cforward K) := by
  obtain ⟨g, hg, hvalue⟩ := exists_allocated_periodic_ambient_site_expansion (G := G)
    (A := activeAxes) (S := Finset α)
    B U b e (fun a : activeAxes => ig a.val) hR he Q hQ D hD o Cforward hforward K hK hb bW d
  refine ⟨g, hg, ?_⟩
  intro z hs
  rw [allocatedActiveAmbientSum_chart, allocatedActiveSiteApproximation_mixed B U b S rowSets d e z]
  dsimp only [allocatedGridNaturalScale]
  exact hvalue (fun s => mixedCoveredRowsSiteValue rowSets d z s) hs

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (x : G → IntegerScalarCubeBox α S.value) (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)

def ActiveAmbientProfileRepresentation (L : ℝ≥0) (C : ℝ) : Prop :=
  ∃ g : (∀ a, (e a).Term) → Finset α → (activeAxes → UnitAddCircle) × (ambient → UnitAddCircle) → ℂ,
    (∀ k s, LipschitzWith L (g k s) ∧ ∀ p, ‖g k s p‖ ≤ 1) ∧
    (∑ k, ‖periodicAmbientSiteCoefficient e k‖) ≤ C ∧
    ∀ z : MixedCoveredJetSource I O E n d,
      z ∈ mixedCoveredJetRegion U o b d (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) →
      (∀ s, mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion U o b d
        (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) →
      allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e (chart z) =
        allocatedActiveSiteChartPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z *
          allocatedActiveAmbientSum B U b S rowSets o hb bW d e g z

theorem exists_allocated_active_ambient_profile
    {T V C H : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (D : ℝ≥0) (hD : ∀ a, V a ≤ D)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    ActiveAmbientProfileRepresentation B U b S rowSets o hb bW d e hR hσ x q y₀ hcell f
      (lipBound L Q D Cforward K) ((4 : ℝ) ^ Fintype.card (Finset α) * ∏ a, C a) := by
  obtain ⟨g, hg, hvalue⟩ := exists_allocated_active_ambient_representation
    B U b S rowSets o hb bW d e hR he Q hQ D hD Cforward hforward K hK
  have hc : (∑ k, ‖periodicAmbientSiteCoefficient e k‖) ≤
      (4 : ℝ) ^ Fintype.card (Finset α) * ∏ a, C a :=
    periodicAmbientSiteCoefficient_bound (A := activeAxes) (S := Finset α) e he
  refine ⟨g, hg, hc, ?_⟩
  intro z hz hs
  rw [hvalue z hs]
  exact allocatedActiveSiteProfile_mixed B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e z hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

universe uα

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d]
variable (x : G → IntegerScalarCubeBox α S.value) (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "chart" => mixedCoveredJetChart U o b hb bW d

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{uα,uα} (Finset α))

set_option maxHeartbeats 650000 in
theorem exists_allocated_window_cover_profile
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hrows : ∀ j t, t ∈ rowSets j → t.card ≤ j.val + 1)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
    (hTi : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (hTw : ∀ j i, allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤ T j)
    (hσ1 : ∀ j, σ j ≤ 1)
    (hf : ∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
      |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ finiteRowChartRadius (rowSets j).card (Fintype.card (I j)) (C j) (T j)) :
    ∃ g : (∀ a, (e a).Term) → Finset α → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset α) * ∏ a, Cc a ∧
      ∀ (z : MixedCoveredJetSource I O E n d),
        z ∈ mixedCoveredJetRegion U o b d
          (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j)) →
        ∀ (u : Finset α → ∀ j, euclideanSubspace (U j)),
          (∀ s j, (QuotientAddGroup.mk (u s j) : euclideanSubspace (U j) ⧸
            (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
            normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j)
              (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1) →
          allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e (chart z) =
            allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z *
              ∑ k, coverSiteCoefficient e k * ∏ s,
                g k s (fun a => ((((u s a.1).val a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_cover_site_expansion (G := G)
    (A := activeAxes) (S := Finset α) B U b e (fun a => ig a.val) hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, ?_⟩
  intro z hz u hu
  rw [allocatedActiveSiteProfile_window B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e
    hrows (fun a => (he a).support) z hz]
  by_cases hp : allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z = 0
  · rw [hp, zero_mul, zero_mul]
  · have hs := allocatedActiveWindowPrefactor_sites_quarter B U b hR hσ S rowSets d x q y₀ hcell
      T hTi hTw hb o bW f hT hσ1 hf C hC hchart
      (fun j => finiteRowChartRadius_budget _ _ (hC j) (hT j) (hR j).le (hsmall j)) z hz hp
    apply congrArg (fun w => allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z * w)
    rw [allocatedActiveSiteApproximation_mixed B U b S rowSets d e z]
    symm
    dsimp only [allocatedGridNaturalScale]
    exact hv u (fun s j => mixedArrayRegroup (I j) (Fin (n j)) Unit
      ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) hu
      (fun s j i => (hs s j (Set.mem_univ j) () (Set.mem_univ ())).1 i)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical NNReal

universe uα

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d]
variable (x : G → IntegerScalarCubeBox α S.value) (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "chart" => mixedCoveredJetChart U o b hb bW d

variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  {t : Finset α // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ)
variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{uα,uα} (Finset α))

local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset α))
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

noncomputable def allocatedGlobalWindowPrefactor (y : EuclideanJetLayers U O) : ℂ :=
  allocatedComplexGridMultiplier B U b S O hb o bW d
    (allocatedSelectedGridExtension B U b hR hσ S x rows q (principalResidueLabel q y₀) hcell
      (allocatedActiveGrid B U b S)
      (fun z => if ∀ a, z a ∈ allocatedGridSiteWindow B rowSets U b S a.val then 1 else 0)
      (allocatedActiveNaturalVolume B U b S rowSets)) y *
    (allocatedWholeMaskedGridlessProfile B U b S x y₀ rows hb o bW d q f y : ℂ)

theorem allocatedGlobalWindowPrefactor_apply (z : MixedCoveredJetSource I O E n d)
    (hz : z ∈ region) :
    allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q y₀ hcell hb o bW f (chart z) =
      allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z := by
  rw [allocatedGlobalWindowPrefactor, allocatedComplexGridMultiplier_apply B U b S O hb o bW d _ z hz]
  unfold allocatedSelectedGridExtension selectedProductExtension allocatedActiveWindowPrefactor
    allocatedActiveWindowCondition allocatedActiveRowsOfMixed allocatedActiveSiteChartPrefactor
  dsimp only
  split_ifs <;> ring

theorem allocatedGlobalWindowPrefactor_zero (y : EuclideanJetLayers U O)
    (hy : y ∉ chart '' region) :
    allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q y₀ hcell hb o bW f y = 0 := by
  rw [allocatedGlobalWindowPrefactor, allocatedComplexGridMultiplier_zero B U b S O hb o bW d _ y hy, zero_mul]

theorem allocatedGlobalWindowPrefactor_measurable (hf : Measurable f) :
    Measurable (allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q y₀ hcell hb o bW f) := by
  unfold allocatedGlobalWindowPrefactor
  apply Measurable.mul
  · apply allocatedComplexGridMultiplier_measurable
    exact allocatedSelectedGridExtension_measurable B U b hR hσ S x rows q
      (principalResidueLabel q y₀) hcell (allocatedActiveGrid B U b S) _ _
  · exact (allocatedWholeMaskedGridlessProfile_measurable B U b S x y₀ rows hb o bW d q f hf).complex_ofReal

theorem allocatedActiveSiteProfile_zero_outside (y : EuclideanJetLayers U O)
    (hy : y ∉ chart '' region) :
    allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e y = 0 := by
  rw [allocatedActiveSiteProfile, allocatedComplexGridMultiplier_zero B U b S O hb o bW d _ y hy, zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_physical_cover_profile
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (T : Fin m → ℝ) (hT : ∀ j, 0 ≤ T j)
    (hTi : ∀ j, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      ((2 : ℝ) ^ Fintype.card (Fin dim) * ((Fintype.card (Fin dim) : ℝ) + 1) ^ (j.val + 1)) ≤ T j)
    (hTw : ∀ j i, allocatedSiteCoefficientRadius (G := G) B rowSets ⟨j, i⟩ + 1 ≤ T j)
    (hσ1 : ∀ j, σ j ≤ 1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ finiteRowChartRadius (rowSets j).card (Fintype.card (I j)) (C j) (T j)) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
        (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
          {t : Finset (Fin dim) // t ∈ rowSets (Sigma.fst (Subtype.val a))}) → ℝ) → ℝ),
        (∀ v, f v ≠ 0 → ∀ a : {a // ¬grid a}, ∀ t : O a.val.1,
          |v ⟨a, t⟩| ≤ T a.val.1 * R a.val.1) →
        ∀ {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell f e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q y₀ hcell hb o bW f
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_cover_site_expansion (G := G)
    (A := activeAxes) (S := Finset (Fin dim)) B U b e (fun a => ig a.val) hR he Q hQ
    o Cforward hforward K hK hb bW
  refine ⟨g, hg, hc, ?_⟩
  intro x f hf X p hp hm v
  have hrows (j : Fin m) (t : Finset (Fin dim)) (ht : t ∈ rowSets j) : t.card ≤ j.val + 1 :=
    (mem_boundedBooleanJetRows _ _).mp ht
  by_cases hy : physicalCubeRowSample U d rows p hm v ∈ chart '' region
  · obtain ⟨z, hz, hzy⟩ := hy
    rw [← hzy, allocatedGlobalWindowPrefactor_apply B U b hR hσ S rowSets d x q y₀ hcell hb o bW f z hz,
      allocatedActiveSiteProfile_window B U b S rowSets d hR hσ x hb o bW q y₀ hcell f e
        hrows (fun a => (he a).support) z hz]
    by_cases hzero : allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z = 0
    · rw [hzero, zero_mul, zero_mul]
    · have hs := allocatedActiveWindowPrefactor_sites_quarter B U b hR hσ S rowSets d x q y₀ hcell
        T hTi hTw hb o bW f hT hσ1 hf C hC hchart
        (fun j => finiteRowChartRadius_budget _ _ (hC j) (hT j) (hR j).le (hsmall j)) z hz hzero
      have hmatch := physicalRowChart_base_matching U o b hb bW d p hp hm v z hzy
      have hval := hv
        (fun s => physicalEuclideanSitePoint U p hm (fun z => (physicalCubeVertexValue v s z : ℝ)))
        (fun s j => mixedArrayRegroup (I j) (Fin (n j)) Unit
          ((mixedCoveredRowsSiteValue rowSets d z s).1 j) ()) hmatch
        (fun s j i => (hs s j (Set.mem_univ j) () (Set.mem_univ ())).1 i)
      apply congrArg (fun a : ℂ =>
        allocatedActiveWindowPrefactor B U b S rowSets d hR hσ x hb o bW q y₀ hcell f z * a)
      rw [allocatedActiveSiteApproximation_mixed B U b S rowSets d e z]
      simpa only [allocatedGridNaturalScale, physicalEuclideanSitePoint_apply,
        mixedArrayRegroup_apply] using hval.symm
  · rw [allocatedActiveSiteProfile_zero_outside B U b hR hσ S rowSets d x q y₀ hcell hb o bW f e _ hy,
      allocatedGlobalWindowPrefactor_zero B U b hR hσ S rowSets d x q y₀ hcell hb o bW f _ hy,
      zero_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

attribute [local instance] ScalarSiteExpansion.termFinite
attribute [local instance 2000] activeAmbientAxisDecidableEq

variable {m dim : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)] (d : ℕ) [NeZero d] (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin dim) (allocatedPrincipalSides B U b S))
variable (hcell : 0 < (principalTupleWeights (α := Fin dim) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
    (Finset.univ.filter (fun y => principalResidueLabel q y = principalResidueLabel q y₀)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "activeAxes" => {a : {a // grid a} // allocatedActiveGrid B U b S a}
local notation "ig" => allocatedGridIntegerAxis B U b S
local notation "siteH" => (fun a : activeAxes => allocatedNaturalSiteRadius (G := G) B
  (Sigma.fst (ig (Subtype.val a))) (Sigma.snd (ig (Subtype.val a)))
  (rowSets (Sigma.fst (ig (Subtype.val a)))) + 1 / 4)
local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : O j) => standardLatticeClosedQuarterBox (J j))

variable (e : {a : {a // allocatedGridAxis (I := I) U b S.value a} // allocatedActiveGrid B U b S a} →
  ScalarSiteExpansion.{0,0} (Finset (Fin dim)))

theorem exists_allocated_ideal_physical_cover
    {Nt V Cc : activeAxes → ℝ} {L : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Nt a) (V a) (Cc a) L ((siteH) a))
    (Q : ℝ≥0) (hQ : ∀ a : activeAxes, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (ig a.val).1 (ig a.val).2) : ℝ) + 1) ≤ Q)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (hσ1 : ∀ j, σ j ≤ 1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, R j ≤ allocatedIdealCoverRadius (G := G) B rowSets C j) :
    ∃ g : (∀ a, (e a).Term) → Finset (Fin dim) → (((Σ j, J j) → UnitAddCircle) → ℂ),
      (∀ k s, LipschitzWith (max (((Fintype.card activeAxes * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)) * commonSitePeriod e k)
          (4 * commonSitePeriod e k)) (g k s) ∧ ∀ v, ‖g k s v‖ ≤ 1) ∧
      (∑ k, ‖coverSiteCoefficient e k‖) ≤ (2 : ℝ) ^ Fintype.card (Finset (Fin dim)) * ∏ a, Cc a ∧
      ∀ (δ : ℝ≥0), 0 < δ → δ ≤ 1 →
        ∀ (x : G → IntegerScalarCubeBox (Fin dim) S.value)
          {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j a, coefficients (p j) a ∈ U j) (v : X → (Unit ⊕ Fin dim) → ℤ),
            allocatedActiveSiteProfile B U b hR hσ S rowSets x hb o bW d q y₀ hcell
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ) e
                (physicalCubeRowSample U d rows p hm v) =
              allocatedGlobalWindowPrefactor B U b hR hσ S rowSets d x q y₀ hcell hb o bW
                (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
                (physicalCubeRowSample U d rows p hm v) *
                ∑ k, coverSiteCoefficient e k * ∏ s,
                  g k s (fun a => (((eval (fun z => (physicalCubeVertexValue v s z : ℝ))
                    (p a.1) a.2) / commonSitePeriod e k : ℝ) : UnitAddCircle)) := by
  obtain ⟨g, hg, hc, hv⟩ := exists_allocated_physical_cover_profile B U b hR hσ S
    d q y₀ hcell hb o bW e he Q hQ Cforward hforward K hK
    (allocatedIdealCoverSupport B rowSets) (allocatedIdealCoverSupport_nonneg B rowSets)
    (allocatedIdealCoverSupport_inactive B rowSets) (allocatedIdealCoverSupport_window B rowSets)
    hσ1 C hC hchart hsmall
  refine ⟨g, hg, hc, ?_⟩
  intro δ hδ hδ1 x X p hp hm v
  exact hv x (allocatedPhysicalLongIdeal B U b hR S rowSets δ)
    (allocatedPhysicalLongIdeal_cover_support B U b hR S rowSets δ hδ hδ1) p hp hm v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedWholeProfileUniformCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable [NeZero q]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedWholeGridJetPMF B U b hR hσ S x rows y₀
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (CM Cf : ℝ≥0) (hCM : 1 ≤ (CM : ℝ)) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)

local notation "amplitude" => Real.toNNReal (coefficientDeckPeriodCap O Q q) *
  CM ^ Fintype.card (LayerSamplerAxis I n) * Cf

include hCM hfb hm in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] in
theorem allocatedWholeMaskedProfile_le_probability_majorant
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    |allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y| ≤
      allocatedProbabilityMajorant B U b S o laws 1 amplitude d y := by
  let windows : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val) := fun _ => ∅
  have hW : ∀ a : {a // grid a}, False → (windows a).Nonempty := by
    intro a ha
    exact ha.elim
  have hweight : allocatedGridWindowWeight B U b S O (fun _ => False) windows laws =
      allocatedGridJetDensity B U b hR hσ S x (principalAxisRestrict grid y₀)
        (principalAxisRestrict (fun a => ¬grid a) y₀) rows := by
    funext z
    simp only [allocatedGridWindowWeight, allocatedGridWindowFactor, ↓reduceIte,
      allocatedWholeGridJetPMF_toReal, allocatedGridJetDensity]
  have hprob : allocatedGridWindowPMF B U b S O (fun _ => False) windows laws hW = laws := by
    funext a
    simp only [allocatedGridWindowPMF, ↓reduceDIte]
  have hF := allocatedLongProfileDensity_period_bound (Q := Q) B U b S x rows q residue
    (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
    d q hperiod CM Cf hCM hm f hfb
  have h := allocatedGridlessWindow_le_probability_majorant B U b S x
    (principalAxisRestrict grid y₀) (principalAxisRestrict (fun a => ¬grid a) y₀)
    rows hb o bW d (fun _ => False) windows laws hW
    (allocatedLongProfileDensity B U b S x rows q residue f)
    1 zero_le_one 1 amplitude (by simp) hF C V hC hV y
  rw [allocatedWholeMaskedCoveredProfile_grid_multiplier]
  simpa only [one_mul, hweight, hprob, allocatedWholeMaskedGridlessProfile] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (q : ℕ)
variable (y₀ : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S))
variable (f : ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a},
  O (Sigma.fst (Subtype.val a))) → ℝ) → ℝ)
variable [NeZero q]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "laws" => allocatedWholeGridJetPMF B U b hR hσ S x rows y₀
local notation "residue" => fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
  (principalAxisRestrict grid y₀) rows j (principalAxisRestrict (fun a => ¬grid a) y₀)) q

variable (CM Cf : ℝ≥0) (hCM : 1 ≤ (CM : ℝ)) (hfb : ∀ v, |f v| ≤ Cf)
variable (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ∧
  allocatedIntegerKernelMask B U b S x rows j q
    (integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x
      (principalAxisRestrict (allocatedGridAxis (I := I) U b S.value) y₀) rows j
      (principalAxisRestrict (fun a => ¬allocatedGridAxis (I := I) U b S.value a) y₀)) q) z ≤ CM)

local notation "amplitude" => Real.toNNReal (coefficientDeckPeriodCap O Q q) *
  CM ^ Fintype.card (LayerSamplerAxis I n) * Cf

include hCM hfb hm in
omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] [Fintype α] in
theorem allocatedWholeMaskedProfile_uniform_cap
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (C V : Fin m → ℝ≥0)
    (hC : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (y : EuclideanJetLayers U O) :
    |allocatedWholeMaskedCoveredProfile B U b hR hσ S x rows hb o bW d y₀ q f y| ≤
      allocatedErrorKernelCap B U b S (O := O) 1 amplitude V := by
  exact (allocatedWholeMaskedProfile_le_probability_majorant B U b hR hσ S x rows hb o bW d q y₀ f
    CM Cf hCM hfb hm hperiod C V hC hV y).trans
    ((allocatedProbabilityTorusKernel_bounds B U b S o laws 1 amplitude C V hC hV).1
      (coveredJetAmbientTorus U d y)).2

end Erdos3.VectorPolynomial

namespace Erdos3

theorem finiteMeanModel_norm_le_of_uniform_approximation
    {Y Z : Type*} [Fintype Y] (law : FiniteProbabilityWeights Y)
    (profile : Y → Z → ℝ) (model : Z → ℂ) {C ε : ℝ}
    (hprofile : ∀ y z, |profile y z| ≤ C)
    (happrox : ∀ z, ‖(law.mean (fun y => profile y z) : ℂ) - model z‖ ≤ ε)
    (hε : ε ≤ 1) (z : Z) : ‖model z‖ ≤ C + 1 := by
  have hmean : ‖(law.mean (fun y => profile y z) : ℂ)‖ ≤ C := by
    rw [← law.complexMean_ofReal]
    have hpoint (y : Y) : ‖(profile y z : ℂ)‖ ≤ C := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hprofile y z
    exact (law.norm_complexMean_le_mean_norm _).trans
      ((law.mean_mono hpoint).trans_eq (law.mean_const C))
  have ht : ‖model z‖ ≤ ‖model z - (law.mean (fun y => profile y z) : ℂ)‖ +
      ‖(law.mean (fun y => profile y z) : ℂ)‖ := norm_le_norm_sub_add _ _
  rw [norm_sub_rev] at ht
  linarith [happrox z]

end Erdos3

end

end OAI
end

