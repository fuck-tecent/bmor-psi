import Conjectures.Erdos.ProgressionsPort.G0114
import Conjectures.Erdos.ProgressionsPort.G0118
import Conjectures.Erdos.ProgressionsPort.G0125
import Conjectures.Erdos.ProgressionsPort.G0126

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelSiteMask
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))

local notation "rows" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "rowMap" => (fun j : Fin m => (Subtype.val : rows j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit rows I n grid

noncomputable def allocatedKernelSiteLift (period : ℕ)
    (r : Finset α → ∀ j, Fin (n j) → ZMod period) : AllocatedLongJetRows B U b S rows
  | ⟨⟨_, .inl _⟩, _⟩ => fun _ => 0
  | ⟨⟨j, .inr i⟩, _⟩ => fun t => (booleanCoefficient (fun s => r s j i) t.val).val

variable (x : G → IntegerScalarCubeBox α S.value) (modulus : ℕ)
variable (residue : ∀ j, Matrix {t : Finset α // t ∈ rowSets j}
  (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

noncomputable def allocatedKernelSiteMask (period : ℕ)
    (r : Finset α → ∀ j, Fin (n j) → ZMod period) : ℝ :=
  ∏ a, allocatedLongJetMask B U b S x rowMap modulus residue a
    (allocatedKernelSiteLift B U b S rowSets period r a)

variable {Q : Fin m → Type*}

theorem allocatedKernelSiteMask_reconstructed (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (rows j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rowMap j)).mulVecLin.range)
    (d : ℕ) (z : MixedCoveredJetSource I rows Q n d) :
    allocatedKernelSiteMask B U b S rowSets x modulus residue period
      (fun s j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period)) =
      ∏ a, allocatedLongJetMask B U b S x rowMap modulus residue a ((split z.1).2 a) := by
  unfold allocatedKernelSiteMask
  apply Finset.prod_congr rfl
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · rfl
  · change coefficientResidueMultiplier _ (residue j) _ =
      coefficientResidueMultiplier _ (residue j) ((z.1 j).2 i)
    apply coefficientResidueMultiplier_eq_of_output_residue _ _ period (hperiod j)
    funext t
    change (((booleanCoefficient (fun s =>
      (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period)) t.val).val : ℤ) :
        ZMod period) = ((z.1 j).2 i t : ZMod period)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, mixedCoveredRowsSiteValue_integer]
    have h := booleanCoefficient_map (Int.castRingHom (ZMod period))
      (integerBooleanSitesFromRows (rowSets j) ((z.1 j).2 i)) t.val
    rw [integerBooleanSitesFromRows_coefficient_mem] at h
    exact h.symm

omit [Fintype α] in
theorem allocatedKernelSiteMask_bound (period : ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rowMap j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rowMap j modulus (residue j) z ≤ C)
    (r : Finset α → ∀ j, Fin (n j) → ZMod period) :
    |allocatedKernelSiteMask B U b S rowSets x modulus residue period r| ≤
      C ^ Fintype.card (LayerSamplerAxis I n) :=
  allocatedLongJetMask_product_bound B U b S x rowMap modulus residue hC hm _

theorem allocatedLongProfileDensity_site_mask (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (rows j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rowMap j)).mulVecLin.range)
    (d : ℕ) (f : ((Σ a : {a // ¬grid a}, rows a.val.1) → ℝ) → ℝ)
    (z : MixedCoveredJetSource I rows Q n d) :
    allocatedLongProfileDensity B U b S x rowMap modulus residue f ((split z.1).2) =
      allocatedKernelSiteMask B U b S rowSets x modulus residue period
        (fun s j i => (((mixedCoveredRowsSiteValue rowSets d z s).1 j).2 i () : ZMod period)) *
      f (allocatedLongJetRealCoordinates B U b S ((split z.1).2)) /
        (∏ a, allocatedLongJetOutputScale B U b S (O := rows) a) := by
  rw [allocatedLongProfileDensity,
    allocatedKernelSiteMask_reconstructed B U b S rowSets x modulus residue period hperiod d z]

theorem allocatedKernelSiteMask_expansion (period : ℕ) [NeZero period]
    (hperiod : ∀ j, integerScalarLattice (rows j) (period : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rowMap j)).mulVecLin.range)
    (d : ℕ) {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → MixedCoveredJetSource I (fun _ => Unit) Q n d → ℂ)
    (z : MixedCoveredJetSource I rows Q n d) :
    ((∏ a, allocatedLongJetMask B U b S x rowMap modulus residue a ((split z.1).2 a) : ℝ) : ℂ) *
      (∑ k, c k * ∏ s, f k s (mixedCoveredRowsSiteValue rowSets d z s)) =
    ∑ r : Finset α → ∀ j, Fin (n j) → ZMod period, ∑ k,
      ((allocatedKernelSiteMask B U b S rowSets x modulus residue period r : ℂ) * c k) *
        ∏ s, maskedSiteFactor (fun _ v j i => ((v.1 j).2 i () : ZMod period)) r f k s
          (mixedCoveredRowsSiteValue rowSets d z s) := by
  rw [maskedSiteExpansion_identity,
    allocatedKernelSiteMask_reconstructed B U b S rowSets x modulus residue period hperiod d z]

theorem allocatedKernelSiteMask_coefficient_sum (period : ℕ) [NeZero period]
    {C A : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rowMap j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rowMap j modulus (residue j) z ≤ C)
    {T : Type*} [Fintype T] (c : T → ℂ) (hc : (∑ k, ‖c k‖) ≤ A) :
    (∑ r : Finset α → ∀ j, Fin (n j) → ZMod period, ∑ k,
      ‖(allocatedKernelSiteMask B U b S rowSets x modulus residue period r : ℂ) * c k‖) ≤
      (Fintype.card (∀ j, Fin (n j) → ZMod period) : ℝ) ^ Fintype.card (Finset α) *
        C ^ Fintype.card (LayerSamplerAxis I n) * A := by
  apply maskedSiteExpansion_coefficient_sum _ c (pow_nonneg (zero_le_one.trans hC) _) _ hc
  intro r
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact allocatedKernelSiteMask_bound B U b S rowSets x modulus residue period hC hm r

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.JointMeasureProductiveNarrowSampler
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem physicalSiteWidth_mono {K X : Type*} [Fintype K]
    (root : K → ℤ) {V W : Option K × X → ℝ} (h : ∀ z, V z ≤ W z) (x : X) :
    physicalSiteWidth root V x ≤ physicalSiteWidth root W x := by
  apply add_le_add (h (none,x))
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h (some k,x)) (abs_nonneg _))

theorem narrowTrimmedSpatialWidths_fit {G J X : Type*} [Fintype G] [Fintype J]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ1 : ξ ≤ 1)
    (root : G ⊕ J → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (N : X → ℕ) (hN : ∀ x, 0 < N x) (x : X) :
    physicalSiteWidth root (narrowTrimmedSpatialWidths W τ ξ N) x ≤
      (spatialTrimMargin τ N x : ℝ) :=
  (physicalSiteWidth_mono root (narrowTrimmedSpatialWidths_le hW hτ hξ1 N hN) x).trans
    (spatialTrimMargin_fits hW hτ.le root hroot N x)

theorem narrow_jointIntegerPhysicalSite_mem_box {G J X : Type*}
    [Fintype G] [Fintype J] [Fintype X] [DecidableEq X]
    {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hτhalf : τ ≤ 1/2) (hξ1 : ξ ≤ 1)
    (root : G ⊕ J → ℤ) (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (N : X → ℕ) (hN : ∀ x, 0 < N x) (hsize : ∀ x, 4 ≤ τ * (N x : ℝ))
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0 (narrowTrimmedSpatialWidths (G := G) (J := J) W τ ξ N) 1) :
    jointIntegerPhysicalSite root (z.1.val,z.2.val) ∈ integerBox N :=
  jointIntegerPhysicalSite_mem_box root N (spatialTrimMargin τ N)
    (fun x => (spatialTrimMargin_proper hτhalf N hN hsize x).le) _
    (narrowTrimmedSpatialWidths_fit hW hτ hξ1 root hroot N hN) z

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_narrow_sampler_threshold (a b : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      (spatialSamplingBudget (2*P) + a)^a ≤ (P+A)^A ∧
      (spatialSamplingBudget (2*P) + b)^b ≤ (P+A)^A ∧
      10*P+128 ≤ (P+A)^A := by
  let base : Polynomial ℕ := 8*Polynomial.X+128
  let cost := (base+Polynomial.C a)^a+(base+Polynomial.C b)^b+10*Polynomial.X+128
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget cost
  refine ⟨A, hA, fun P hP => ?_⟩
  have h := hbudget P hP
  have he : spatialSamplingBudget (2*P) = 8*P+128 := by unfold spatialSamplingBudget; ring
  have hc : (spatialSamplingBudget (2*P)+a)^a + (spatialSamplingBudget (2*P)+b)^b +
      10*P+128 ≤ (P+A)^A := by
    rw [he]
    simpa [cost, base, Polynomial.eval₂_pow] using h
  have hQ : 0 ≤ spatialSamplingBudget (2*P) := by unfold spatialSamplingBudget; positivity
  have ha : 0 ≤ (spatialSamplingBudget (2*P)+a)^a := by positivity
  have hb : 0 ≤ (spatialSamplingBudget (2*P)+b)^b := by positivity
  constructor
  · linarith
  constructor <;> linarith

theorem narrow_sampler_width_bounds {G J X : Type*} {P W τ ξ : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (hN : ∀ i, 0 < N i) :
    0 < spatialWidthFraction (2*P) (ξ*τ) ∧
    1/spatialWidthFraction (2*P) (ξ*τ) ≤ Real.exp (spatialSamplingBudget (2*P)) ∧
    ∀ z : Option (G ⊕ J) × X,
      spatialWidthFraction (2*P) (ξ*τ) * (N z.2 : ℝ) ≤ narrowTrimmedSpatialWidths W τ ξ N z := by
  have h2P : 0 ≤ 2*P := by positivity
  have hτξ : 0 < ξ*τ := mul_pos hξ hτ
  have hτξP : (ξ*τ)⁻¹ ≤ Real.exp (2*P) := by
    rw [mul_inv_rev]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hτP hξP (inv_nonneg.mpr hξ.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨spatialWidthFraction_pos (2*P) hτξ,
    spatialWidthFraction_inv_le h2P hτξ hτξP, ?_⟩
  intro z
  exact (spatialWidthFraction_le_allocated_width h2P hW
    (hWP.trans (Real.exp_le_exp.mpr (by linarith))) hτξ.le N z).trans
    (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)

theorem narrow_sampler_residue_scale {G J X : Type*} {P W τ ξ : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (N q : X → ℕ) (hq : ∀ i, 0 < q i) (hqP : ∀ i, (q i : ℝ) ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hsize : ∀ i, Real.exp (10*P+128) ≤ (N i : ℝ)) :
    ∀ z : Option (G ⊕ J) × X, 8*(probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N) z := by
  have h2P : 0 ≤ 2*P := by positivity
  have hτξ : 0 < ξ*τ := mul_pos hξ hτ
  have hτξP : (ξ*τ)⁻¹ ≤ Real.exp (2*P) := by
    rw [mul_inv_rev]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hτP hξP (inv_nonneg.mpr hξ.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hB4 : W ≤ Real.exp (2*(2*P)) := hWP.trans (Real.exp_le_exp.mpr (by linarith))
  have hN (i) : 0 < N i := by exact_mod_cast (Real.exp_pos _).trans_le (hsize i)
  have hsz (i) : 64*(probabilityProfileLipschitz : ℝ)*(q i : ℝ)*(1+W) ≤ (ξ*τ)*(N i : ℝ) := by
    calc
      _ ≤ 64*(probabilityProfileLipschitz : ℝ)*(q i : ℝ)*(1+Real.exp (2*(2*P))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hB4]) (by positivity)
      _ ≤ _ := spatial_scale_of_exp_size h2P hτξ hτξP (Nat.cast_nonneg _)
        ((hqP i).trans (Real.exp_le_exp.mpr (by linarith)))
        (hprofile.trans (Real.exp_le_exp.mpr (by linarith)))
        (by convert hsize i using 1; congr 2; ring)
  intro z
  exact (trimmedSpatialWidths_scale hW q hq N hsz z).trans
    (div_le_div_of_nonneg_right (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
      (Nat.cast_nonneg _))

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal

theorem exists_joint_sampler_uniform_box_law (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (root : LayerSamplerVariables G I n B → ℤ) (_hroot : ∀ k, |(root k : ℝ)| ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S ρ : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (_hρ : 0 < ρ) (_hρP : 1/ρ ≤ Real.exp P)
    (H : X → ℝ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ H k)
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) H Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty)
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ W z)
    (N margin : X → ℕ) (_hmargin : ∀ i, 2 * margin i < N i)
    (_hfit : ∀ i, physicalSiteWidth root W i ≤ (margin i : ℝ)),
    let pa := fun (a : X → ℤ) j => translate (fun i => (a i : ℝ)) (p j)
    let hma := fun (a : X → ℤ) j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j)
    let D := fun a center => translatedSelectedPhysicalDensity (G := G) B U b hb o R σ hR hσ L₀
      (coefficientConstantCenter U center) (pa a) (hma a)
    let Q := trimmedIntegerBox N margin
    let Z := fun center => selectedJointDensityMass Q stride T W (fun a => D a center)
    ∃ hQ : Q.Nonempty,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
      (∀ center, |Z center-1| ≤ 3*δ ∧ 1/2 ≤ Z center ∧ Z center ≤ 3/2) ∧
      ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
        let f := fun center =>
          (selectedJointFiniteLaw Q hQ stride T W hW hZ (fun a => D a center)
            (fun a => translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀
              (coefficientConstantCenter U center) (pa a) (hma a)) (hD center)).complexMean
            (fun z => φ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite root z.2.val))
        Integrable f μ ∧
        ‖(∫ center, f center ∂μ) - (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
          12*δ + 2 * ∑ i, 2 * (margin i : ℝ) / N i := by
  obtain ⟨A, hA, hlaw⟩ := exists_mixed_selected_sampler_uniform_box_law m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP root hroot p hp hm stride hs Rrank S ρ
    hS hSP hstride hρ hρP H hsize hrank hRrank T hT W hW hwidth N margin hmargin hfit
    pa hma D Q Z
  obtain ⟨hZ, hlocal, hclose, hmix⟩ := hlaw B U b hb o μ ν R σ hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall L₀ hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP
    hRP hσP root hroot p hp hm stride hs hS hSP hstride hρ hρP H hsize hrank hRrank
    T hT W hW hwidth N margin hmargin hfit
  have hQ : Q.Nonempty := trimmedIntegerBox_nonempty N margin hmargin
  have hjbounds (center) : Z center ∈ Set.Icc (1/2 : ℝ) (3/2) :=
    selectedJointDensityMass_bounds Q hQ stride T W _
      (fun a => ⟨(hclose a center).2.1, (hclose a center).2.2⟩)
  have hglobal (center) : 0 < Z center :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hjbounds center).1
  have hD0 (center) (a) := translatedSelectedPhysicalDensity_nonneg (G := G) B U b hb o R σ hR hσ L₀
    (coefficientConstantCenter U center) (pa a) (hma a)
  have hmeas (a) (z) : Measurable (fun center => D a center z) :=
    (translatedSelectedPhysicalDensity_measurable_center B U b hb o R σ hR hσ L₀ (pa a) (hma a) z).comp
      (coefficientConstantCenter_continuous U).measurable
  refine ⟨hQ, hZ, hglobal, ?_, ?_⟩
  · intro center
    exact ⟨selectedJointDensityMass_close Q hQ stride T W _ (fun a => (hclose a center).1),
      (hjbounds center).1, (hjbounds center).2⟩
  · intro φ hφ
    dsimp only
    constructor
    · have hi := (selectedJointReference Q hQ stride T W hW hZ).normalizedDensityTest_integrable μ
        (fun center z => D z.1.val center z.2.val)
        (fun z => hmeas z.1.val z.2.val) (fun center z => hD0 center z.1.val z.2.val)
        (fun center => by
          rw [selectedJointReference_densityMass Q hQ stride T W hW hZ (fun a => D a center)]
          exact hglobal center)
        (fun z => φ ((fun i => (z.1.val i : ℝ)) + physicalAffineSite root z.2.val))
        (fun z => hφ _)
      apply hi.congr
      filter_upwards [] with center
      exact (selectedJointFiniteLaw_complexMean Q hQ stride T W hW hZ
        (fun a => D a center) (hD0 center) (hglobal center)
        (fun a z => φ ((fun i => (a i : ℝ)) + physicalAffineSite root z))).symm
    · have h := selectedJointFiniteLaw_integral_local_comparison Q hQ stride T W hW hZ μ
        (fun center a => D a center) hmeas hD0 hglobal (fun center a => hlocal a center)
        (fun a z => φ ((fun i => (a i : ℝ)) + physicalAffineSite root z)) (fun a z => hφ _)
        (fun center a => (hclose a center).1)
      exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add h (hmix φ hφ))).trans_eq (by ring)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal Classical

theorem exists_narrow_joint_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G S₀ : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    [Fintype S₀] [DecidableEq S₀]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (site : S₀ → LayerSamplerVariables G I n B → ℤ) (_hsite : Function.Injective site)
    (rootBudget : ℝ) (_hrootBudget : 0 ≤ rootBudget) (_hrootBudgetP : rootBudget ≤ Real.exp P)
    (_hsitebound : ∀ q, (∑ k, |(site q k : ℝ)|) ≤ rootBudget)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτhalf : τ ≤ 1/2) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) rootBudget τ ξ N
    let Q := trimmedIntegerBox N (spatialTrimMargin τ N)
    let D := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm
    let Z := fun center => selectedJointDensityMass Q stride T W (D center)
    ∃ hQ : Q.Nonempty,
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
    let law := fun center => selectedJointFiniteLaw Q hQ stride T W hW hZ (D center)
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) (hD center)
    (∀ center, |Z center-1| ≤ 3*δ ∧ 1/2 ≤ Z center ∧ Z center ≤ 3/2) ∧
    (∀ root : LayerSamplerVariables G I n B → ℤ,
      (∑ k, |(root k : ℝ)|) ≤ rootBudget → ∀ z : Q × rectangularWeightIndices 0 W 1,
        jointIntegerPhysicalSite root (z.1.val,z.2.val) ∈ integerBox N) ∧
    (∀ center, ∃ c : ∀ j, U j, coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))) ∧
      ∀ z, 0 < (law center).weight z →
        allocatedAffineDensity B U b hb o hR hσ
          (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
          (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
    (∀ root : LayerSamplerVariables G I n B → ℤ,
      (∑ k, |(root k : ℝ)|) ≤ rootBudget → ∀ φ : (X → ℝ) → ℂ, (∀ v, ‖φ v‖ ≤ 1) →
      let f := fun center => (law center).complexMean
        (fun z => φ (fun i => (jointIntegerPhysicalSite root (z.1.val,z.2.val) i : ℝ)))
      Integrable f μ ∧
      ‖(∫ center, f center ∂μ) - (𝔼 x ∈ integerBox N, φ (fun i => (x i : ℝ)))‖ ≤
        12*δ + 2 * (Fintype.card X : ℝ) * τ) ∧
    ∀ center, (law center).mean
      (fun z => noninjectivityIndicator (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val))) ≤ δ := by
  obtain ⟨A₀, _, hsampler⟩ := exists_joint_sampler_uniform_box_law m
  obtain ⟨A₁, _, hcollisionBudget⟩ := exists_selectedCollisionLog_bound m
  obtain ⟨A, hA, hbudget⟩ := exists_narrow_sampler_threshold A₀ A₁
  refine ⟨A, hA, ?_⟩
  intro X G S₀ _ _ _ _ _ _ I _ n B _ J _ U basis hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
    rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT
    W Q D Z
  let P' := spatialSamplingBudget (2*P)
  have h2P : 0 ≤ 2*P := mul_nonneg (by norm_num) hP
  have hPP' : P ≤ P' := by dsimp [P', spatialSamplingBudget]; linarith
  have hP' : 0 ≤ P' := hP.trans hPP'
  have hexp := Real.exp_le_exp.mpr hPP'
  obtain ⟨hcut₀, hcut₁, hcutLarge⟩ := hbudget P hP
  have hlarge (i) : Real.exp (10*P+128) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hcutLarge).trans (hsize i)
  have hN (i) : 0 < N i := by exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  have hW : ∀ z, 0 < W z := narrowTrimmedSpatialWidths_pos hrootBudget hτ hξ N hN
  obtain ⟨hρ, hρP, hwidth⟩ := narrow_sampler_width_bounds (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    hP hrootBudget hrootBudgetP hτ hτP hξ hξ1 hξP N hN
  have hmarginSize (i) : 4 ≤ τ*(N i : ℝ) :=
    spatialTrimMargin_size_of_exp_size hP hτ hτP
      ((Real.exp_le_exp.mpr (by linarith : 5*P+128 ≤ 10*P+128)).trans (hlarge i))
  have hmargin := spatialTrimMargin_proper hτhalf N hN hmarginSize
  have hroot (root : LayerSamplerVariables G I n B → ℤ)
      (hr : (∑ k, |(root k : ℝ)|) ≤ rootBudget) (k) : |(root k : ℝ)| ≤ Real.exp P' :=
    ((Finset.single_le_sum (fun j _ => abs_nonneg (root j : ℝ)) (Finset.mem_univ k)).trans hr).trans
      (hrootBudgetP.trans hexp)
  have hsample (root : LayerSamplerVariables G I n B → ℤ)
      (hr : (∑ k, |(root k : ℝ)|) ≤ rootBudget) :=
    hsampler B U basis hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP' hδ hδsmall (hδP.trans hexp) (hX.trans hPP') (hK.trans hPP')
      (fun j => (hI j).trans hPP') (fun j => (hn j).trans hPP') (fun j => (hJ j).trans hPP')
      (hAP.trans hexp) (hL₀P.trans hexp) (fun j => (hCP j).trans hexp) (fun j => (hVP j).trans hexp)
      (fun j => (hRP j).trans hexp) (fun j => (hσP j).trans hexp) root (hroot root hr) p hp hm
      stride hs hS (hSP.trans hexp) hstride hρ hρP (fun i => (N i : ℝ))
      (fun i => (Real.exp_le_exp.mpr hcut₀).trans (hsize i)) hrank
      ((Real.exp_le_exp.mpr hcut₀).trans hRrank) T hT W hW hwidth N
      (spatialTrimMargin τ N) hmargin
      (narrowTrimmedSpatialWidths_fit hrootBudget hτ hξ1 root hr N hN)
  obtain ⟨hQ, hZ, hD, hclose, _⟩ := hsample 0 (by simpa using hrootBudget)
  have hscale := narrow_sampler_residue_scale (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hP hrootBudget hrootBudgetP
    hτ hτP hξ hξ1 hξP N stride hs (fun i => (hstride i).trans hSP) hAP hlarge
  refine ⟨hQ, hW, hZ, hD, hclose, ?_, ?_, ?_, ?_⟩
  · intro root hr z
    exact narrow_jointIntegerPhysicalSite_mem_box hrootBudget hτ hτhalf hξ1 root hr N hN hmarginSize z
  · intro center
    obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
    refine ⟨c, hc, ?_⟩
    intro z hz
    have hd := (selectedJointFiniteLaw_support Q hQ stride T W hW hZ (D center)
      (jointSelectedPhysicalDensity_nonneg B U basis hb o R σ hR hσ L₀ p hm center) (hD center) z hz).2
    change 0 < jointSelectedPhysicalDensity B U basis hb o R σ hR hσ L₀ p hm center z.1.val z.2.val at hd
    rw [jointSelectedPhysicalDensity_eq_allocated B U basis hb o R σ hR hσ L₀ p hm center c hc] at hd
    exact hd.ne'
  · intro root hr φ hφ
    obtain ⟨_, _, _, _, hmix⟩ := hsample root hr
    obtain ⟨hi, he⟩ := hmix φ hφ
    have hDfun (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :=
      jointSelectedPhysicalDensity_function B U basis hb o R σ hR hσ L₀ p hm center
    constructor
    · simpa only [D, hDfun, Q, jointIntegerPhysicalSite_cast] using hi
    · have he' := he.trans (add_le_add le_rfl (spatialTrimMargin_error_bound N hN hmarginSize))
      simpa only [D, hDfun, Q, jointIntegerPhysicalSite_cast] using he'

  · intro center
    let i : X := Classical.choice inferInstance
    exact selectedJointFiniteLaw_collision_small Q hQ m site hsite i hP' hδ (hδP.trans hexp)
      (hK.trans hPP') (fun q => hroot (site q) (hsitebound q))
      stride hs (((hstride i).trans hSP).trans hexp) T hT W hW hZ hscale hρ
      (hρP.trans (Real.exp_le_exp.mpr (le_spatialSamplingBudget hP')))
      ((Real.exp_le_exp.mpr (hcollisionBudget P' hP')).trans
        ((Real.exp_le_exp.mpr hcut₁).trans (hsize i)))
      (fun k => hwidth (some k,i)) (D center)
      (jointSelectedPhysicalDensity_nonneg B U basis hb o R σ hR hσ L₀ p hm center)
      (hD center) (hclose center).2.1
      (fun a z => translatedSelectedPhysicalDensity_le_exp B U basis hb o C V hC hV R σ hR hσ hσ1
        Cinv hCinv hchart hsmall L₀ hP' (hK.trans hPP')
        (fun j => (hRP j).trans hexp) (fun j => (hσP j).trans hexp)
        (fun j => (hI j).trans hPP') (fun j => (hn j).trans hPP') (fun j => (hJ j).trans hPP')
        (hAP.trans hexp) (hL₀P.trans hexp) (fun j => (hCP j).trans hexp) (fun j => (hVP j).trans hexp)
        (coefficientConstantCenter U center) (fun j => translate (fun t => (a t : ℝ)) (p j))
        (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (p j) (hm j)) z)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal Classical

theorem exists_joint_productive_narrow_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G S₀ : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    [Fintype S₀] [DecidableEq S₀] [Nonempty S₀]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (site : S₀ → LayerSamplerVariables G I n B → ℤ) (_hsite : Function.Injective site)
    (rootBudget : ℝ) (_hrootBudget : 0 ≤ rootBudget) (_hrootBudgetP : rootBudget ≤ Real.exp P)
    (_hsitebound : ∀ q, (∑ k, |(site q k : ℝ)|) ≤ rootBudget)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτhalf : τ ≤ 1/2) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) rootBudget τ ξ N
    let Q := trimmedIntegerBox N (spatialTrimMargin τ N)
    let D := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm
    let Z := fun center => selectedJointDensityMass Q stride T W (D center)
    ∃ hQ : Q.Nonempty,
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
    let law := fun center => selectedJointFiniteLaw Q hQ stride T W hW hZ (D center)
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) (hD center)
    ∀ (test : (X → ℝ) → ℝ), (∀ x, |test x| ≤ 1) →
    ∀ gain : ℝ, 0 < gain →
    δ ≤ gain / 16 → 12*δ + 2*(Fintype.card X : ℝ)*τ ≤ gain / 8 →
    gain ≤ (𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) →
    (gain / 4 ≤ ∫ center, (law center).mass (Finset.univ.filter (fun z =>
      Function.Injective (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) ∧
      gain / 2 ≤ 𝔼 q : S₀, test (fun i => (jointIntegerPhysicalSite (site q)
        (z.1.val,z.2.val) i : ℝ)))) ∂μ) ∧
    (∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      ∃ c : ∀ j, U j,
      coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c s.1))) ∧
      ∀ z, 0 < (law center).weight z →
        allocatedAffineDensity B U b hb o hR hσ
          (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
          (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
      ∀ z : Q × rectangularWeightIndices 0 W 1, ∀ q,
        jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) ∈ integerBox N := by
  obtain ⟨A, hA, hsampler⟩ := exists_narrow_joint_sampler m
  refine ⟨A, hA, ?_⟩
  intro X G S₀ _ _ _ _ _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
    rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT W Q D Z
  obtain ⟨hQ, hW, hZ, hD, _, hinside, hdensity, hmarginal, hcollision⟩ :=
    hsampler B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
      rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
      stride hs hS hSP hstride N hsize hrank hRrank T hT
  refine ⟨hQ, hW, hZ, hD, ?_⟩
  intro law test htest gain hgain hbad herror hscore
  let image := fun (z : Q × rectangularWeightIndices 0 W 1) (q : S₀) =>
    jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)
  have hcm (q : S₀) := hmarginal (site q) (hsitebound q)
    (fun x => (test x : ℂ)) (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using htest x)
  have hmeanCast : (𝔼 x ∈ integerBox N, (test (fun i => (x i : ℝ)) : ℂ)) =
      ((𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)) : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  have hDm (a : X → ℤ) (z) : Measurable (fun center => D center a z) :=
    jointSelectedPhysicalDensity_measurable_center B U b hb o R σ hR hσ L₀ p hm a z
  have hproductive := selectedJointFiniteLaw_integral_productivity Q hQ stride T W hW hZ
    μ D hDm (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm) hD
    (FiniteProbabilityWeights.uniform S₀)
    (fun a z q => jointIntegerPhysicalSite (site q) (a,z))
    (fun x => test (fun i => (x i : ℝ)))
    hgain herror hscore (fun x => (le_abs_self _).trans (htest _))
    (fun q => ⟨(hcm q).1, by rw [← hmeanCast]; exact (hcm q).2⟩)
    (fun center => (hcollision center).trans hbad)
  refine ⟨?_, hdensity, fun z q => hinside (site q) (hsitebound q) z⟩
  simpa only [FiniteProbabilityWeights.uniform_mean, image] using hproductive

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal Classical

theorem exists_productive_narrow_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G S₀ : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    [Fintype S₀] [DecidableEq S₀] [Nonempty S₀]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (site : S₀ → LayerSamplerVariables G I n B → ℤ) (_hsite : Function.Injective site)
    (rootBudget : ℝ) (_hrootBudget : 0 ≤ rootBudget) (_hrootBudgetP : rootBudget ≤ Real.exp P)
    (_hsitebound : ∀ q, (∑ k, |(site q k : ℝ)|) ≤ rootBudget)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτhalf : τ ≤ 1/2) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) rootBudget τ ξ N
    let Q := trimmedIntegerBox N (spatialTrimMargin τ N)
    let D := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm
    let Z := fun center => selectedJointDensityMass Q stride T W (D center)
    ∃ hQ : Q.Nonempty,
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
    let law := fun center => selectedJointFiniteLaw Q hQ stride T W hW hZ (D center)
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) (hD center)
    ∀ (test : (X → ℝ) → ℝ), (∀ x, |test x| ≤ 1) →
    ∀ gain : ℝ, 0 < gain →
    δ ≤ gain / 16 → 12*δ + 2*(Fintype.card X : ℝ)*τ ≤ gain / 8 →
    gain ≤ (𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) →
    ∃ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (c : ∀ j, U j),
      coefficientConstantCenter U center =
        -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
          (constantCoefficientArray U (fun s => c s.1))) ∧
      gain / 4 ≤ (law center).mass (Finset.univ.filter (fun z =>
        Function.Injective (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) ∧
        gain / 2 ≤ 𝔼 q : S₀, test (fun i => (jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) i : ℝ)))) ∧
      (∀ z, 0 < (law center).weight z →
        allocatedAffineDensity B U b hb o hR hσ
          (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
          (fun k v => (jointIntegerFrame (z.1.val,z.2.val) k v : ℝ)) ≠ 0) ∧
      ∀ z : Q × rectangularWeightIndices 0 W 1, ∀ q,
        jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) ∈ integerBox N := by
  obtain ⟨A, hA, hsampler⟩ := exists_narrow_joint_sampler m
  refine ⟨A, hA, ?_⟩
  intro X G S₀ _ _ _ _ _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
    rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT W Q D Z
  obtain ⟨hQ, hW, hZ, hD, _, hinside, hdensity, hmarginal, hcollision⟩ :=
    hsampler B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
      rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
      stride hs hS hSP hstride N hsize hrank hRrank T hT
  refine ⟨hQ, hW, hZ, hD, ?_⟩
  intro law test htest gain hgain hbad herror hscore
  let image := fun (z : Q × rectangularWeightIndices 0 W 1) (q : S₀) =>
    jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)
  have hcm (q : S₀) := hmarginal (site q) (hsitebound q)
    (fun x => (test x : ℂ)) (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using htest x)
  have hmeanCast : (𝔼 x ∈ integerBox N, (test (fun i => (x i : ℝ)) : ℂ)) =
      ((𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)) : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
  obtain ⟨center, hproductive⟩ := exists_productive_injective_center_of_complex_marginals μ law
    (FiniteProbabilityWeights.uniform S₀) image (fun x => test (fun i => (x i : ℝ)))
    hgain herror hscore (fun x => (le_abs_self _).trans (htest _))
    (fun q => (hcm q).1)
    (fun q => by rw [← hmeanCast]; exact (hcm q).2)
    (fun center => (hcollision center).trans hbad)
  obtain ⟨c, hc, hd⟩ := hdensity center
  refine ⟨center, c, hc, ?_, hd, fun z q => hinside (site q) (hsitebound q) z⟩
  simpa only [FiniteProbabilityWeights.uniform_mean, image] using hproductive

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped BigOperators NNReal Classical

theorem exists_joint_measure_productive_narrow_sampler (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G S₀ : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    [Fintype S₀] [DecidableEq S₀] [Nonempty S₀]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ)+1) * R j ≤ 1/4)
    (L₀ : ℕ) {P δ : ℝ} (_hP : 0 ≤ P) (_hδ : 0 < δ) (_hδsmall : δ ≤ 1/6)
    (_hδP : δ⁻¹ ≤ Real.exp P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hL₀P : (L₀ : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (site : S₀ → LayerSamplerVariables G I n B → ℤ) (_hsite : Function.Injective site)
    (rootBudget : ℝ) (_hrootBudget : 0 ≤ rootBudget) (_hrootBudgetP : rootBudget ≤ Real.exp P)
    (_hsitebound : ∀ q, (∑ k, |(site q k : ℝ)|) ≤ rootBudget)
    (ξ : ℝ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (τ : ℝ) (_hτ : 0 < τ) (_hτhalf : τ ≤ 1/2) (_hτP : τ⁻¹ ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val+1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ k, 0 < stride k)
    {Rrank S : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (N : X → ℕ) (_hsize : ∀ k, Real.exp ((P+A)^A) ≤ (N k : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val+1) (fun i => (N i : ℝ)) Rrank (U j) (p j))
    (_hRrank : Real.exp ((P+A)^A) ≤ Rrank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let W := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) rootBudget τ ξ N
    let Q := trimmedIntegerBox N (spatialTrimMargin τ N)
    let D := jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm
    let Z := fun center => selectedJointDensityMass Q stride T W (D center)
    ∃ hQ : Q.Nonempty,
    ∃ hW : ∀ z, 0 < W z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T W z,
    ∃ hD : ∀ center, 0 < Z center,
    let law := fun center => selectedJointFiniteLaw Q hQ stride T W hW hZ (D center)
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) (hD center)
    ∀ (test : (X → ℝ) → ℝ), (∀ x, |test x| ≤ 1) →
    ∀ gain : ℝ, 0 < gain →
    δ ≤ gain / 16 → 12*δ + 2*(Fintype.card X : ℝ)*τ ≤ gain / 8 →
    gain ≤ (𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) →
    let productive := Finset.univ.filter (fun z : Q × rectangularWeightIndices 0 W 1 =>
      Function.Injective (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) ∧
      gain / 2 ≤ 𝔼 q : S₀, test (fun i => (jointIntegerPhysicalSite (site q)
        (z.1.val,z.2.val) i : ℝ)))
    let joint := centeredFiniteProbabilityMeasure μ law
    IsProbabilityMeasure joint ∧
      MeasurableSet {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (Q × rectangularWeightIndices 0 W 1) | z.2 ∈ productive} ∧
      gain / 4 ≤ joint.real {z | z.2 ∈ productive} ∧
      (∀ᵐ z ∂joint, ∃ c : ∀ j, U j,
        coefficientConstantCenter U z.1 =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun s => c s.1))) ∧
        allocatedAffineDensity B U b hb o hR hσ
          (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
          (fun k v => (jointIntegerFrame (z.2.1.val,z.2.2.val) k v : ℝ)) ≠ 0) ∧
      ∀ z : Q × rectangularWeightIndices 0 W 1, ∀ q,
        jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) ∈ integerBox N := by
  obtain ⟨A, hA, hsampler⟩ := exists_joint_productive_narrow_sampler m
  refine ⟨A, hA, ?_⟩
  intro X G S₀ _ _ _ _ _ _ _ I _ n B _ J _ U b hb o _ _ _ _ μ _ _ ν _ _
    R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀ P δ hP hδ hδsmall hδP
    hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
    rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
    stride hs Rrank S hS hSP hstride N hsize hrank hRrank T hT W Q D Z
  obtain ⟨hQ, hW, hZ, hD, hproductive⟩ :=
    hsampler B U b hb o μ ν R σ hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall L₀
      hP hδ hδsmall hδP hX hK hI hn hJ hAP hL₀P hCP hVP hRP hσP site hsite
      rootBudget hrootBudget hrootBudgetP hsitebound ξ hξ hξ1 hξP τ hτ hτhalf hτP p hp hm
      stride hs hS hSP hstride N hsize hrank hRrank T hT
  refine ⟨hQ, hW, hZ, hD, ?_⟩
  intro law test htest gain hgain hbad herror hscore productive joint
  obtain ⟨hmass, hdensity, hinside⟩ :=
    hproductive test htest gain hgain hbad herror hscore
  have hDm (a : X → ℤ) (z) : Measurable (fun center => D center a z) :=
    jointSelectedPhysicalDensity_measurable_center B U b hb o R σ hR hσ L₀ p hm a z
  have hweight (z : Q × rectangularWeightIndices 0 W 1) :
      Measurable (fun center => (law center).weight z) :=
    selectedJointFiniteLaw_weight_measurable Q hQ stride T W hW hZ D hDm
      (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm) hD z
  let Qgood := fun z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
      (Q × rectangularWeightIndices 0 W 1) => ∃ c : ∀ j, U j,
    coefficientConstantCenter U z.1 =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))) ∧
    allocatedAffineDensity B U b hb o hR hσ
      (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c
      (fun k v => (jointIntegerFrame (z.2.1.val,z.2.2.val) k v : ℝ)) ≠ 0
  have hgood (center) (z : Q × rectangularWeightIndices 0 W 1)
      (hz : 0 < (law center).weight z) : Qgood (center, z) := by
    obtain ⟨c, hc, hsupport⟩ := hdensity center
    exact ⟨c, hc, hsupport z hz⟩
  obtain ⟨hprob, hmeas, hmassJoint, hgoodJoint⟩ :=
    centeredFiniteProbabilityMeasure_productive_family μ law hweight productive Qgood hgood hmass
  exact ⟨hprob, hmeas, hmassJoint, hgoodJoint, hinside⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFixedPathForecastErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel VectorPolynomial

private theorem twoTermErrorWidth_le_error {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    twoTermErrorWidth B ε ≤ ε := by
  apply (min_le_right (1 : ℝ) (ε / (2 * (1 + B)))).trans
  exact div_le_self hε (by linarith)

private theorem spatialTupleTolerance_le_error (n : ℕ) {G V ε : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hε : 0 ≤ ε) :
    spatialTupleTolerance n G V ε ≤ ε := by
  have ha : (1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hb : (1 : ℝ) ≤ (2 + G) ^ n := one_le_pow₀ (by linarith)
  have hc : (1 : ℝ) ≤ 1 + V := by linarith
  have hab : (1 : ℝ) ≤ 2 * (n + 1 : ℝ) * (2 + G) ^ n := by
    simpa only [one_mul] using mul_le_mul ha hb (by norm_num) (zero_le_one.trans ha)
  have hden : (1 : ℝ) ≤ 2 * (n + 1 : ℝ) * (2 + G) ^ n * (1 + V) := by
    simpa only [one_mul] using mul_le_mul hab hc (by norm_num) (zero_le_one.trans hab)
  exact (min_le_right _ _).trans (div_le_self hε hden)

theorem normalizedTupleNarrowWidth_le_exp (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (selection : Fin q ↪ G) (M : ℕ) (p E : ℝ) :
    normalizedTupleNarrowWidth X N selection M p E ≤ Real.exp (-E) := by
  have ht := (spatialTupleTolerance_spec (Fintype.card X)
    (Real.exp_nonneg (p ^ 3 + anisotropicSpatialCapLog p))
    (Real.exp_nonneg (coefficientErrorVolumeLog p + 4))
    (half_pos (Real.exp_pos (-(E + 2))))).1
  calc
    _ ≤ normalizedTupleTolerance X p E :=
      twoTermErrorWidth_le_error (smoothSpatialDisplacementCost_nonneg N selection M) ht.le
    _ ≤ normalizedSpatialShare E / 2 :=
      spatialTupleTolerance_le_error (Fintype.card X) (Real.exp_nonneg _)
        (Real.exp_nonneg _) (by unfold normalizedSpatialShare; positivity)
    _ ≤ normalizedSpatialShare E := div_le_self (Real.exp_nonneg _) (by norm_num)
    _ ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith)

theorem normalizedTupleNarrowWidth_mul_le_exp (X N : Type*) [Fintype X] [Fintype N]
    {G : Type*} [Fintype G] {q : ℕ} (selection : Fin q ↪ G) (M : ℕ)
    {p E F T C : ℝ} (hC : 0 ≤ C) (hCF : C ≤ Real.exp F) (hE : F + T ≤ E) :
    normalizedTupleNarrowWidth X N selection M p E * C ≤ Real.exp (-T) := by
  calc
    _ ≤ Real.exp (-E) * Real.exp F :=
      mul_le_mul (normalizedTupleNarrowWidth_le_exp X N selection M p E) hCF hC (Real.exp_nonneg _)
    _ = Real.exp (-E + F) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-T) := Real.exp_le_exp.mpr (by linarith only [hE])

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

noncomputable def allocatedJointForecastError
    (d a g q S : ℕ) (K C L A δ ξ : ℝ) : ℝ :=
  ((4 * (4 : ℝ) ^ d * (2 * K + 2 * ((d : ℝ) * A)) * δ + K * ξ) +
    2 * ((2 * C + K * L * 2) * ((a : ℝ) * ((q : ℝ) / S)) +
      K * L * (1 / S)) + 4 * a * ((q : ℝ) / S)) +
    2 * ((1 + 2 * (2 * C + K)) * ((g : ℝ) * ((q : ℝ) / S)))

theorem jointForecast_mesh_prefactor_bound
    {D P K C L : ℝ} {a g : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P)
    (ha : (a : ℝ) ≤ D) (hg : (g : ℝ) ≤ D)
    (hK : 0 ≤ K) (_hC : 0 ≤ C) (hL : 0 ≤ L)
    (hKP : K ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hLP : L ≤ Real.exp P) :
    2 * ((2 * C + 2 * K * L) * (a : ℝ) + K * L) + 4 * a +
      2 * (1 + 2 * (2 * C + K)) * g ≤ Real.exp (8 * (D + P + 8)) := by
  have hexp1 : 1 ≤ Real.exp P := Real.one_le_exp hP
  have he : 0 ≤ Real.exp P := Real.exp_nonneg _
  have hsq : Real.exp P ≤ (Real.exp P) ^ 2 := by nlinarith
  have hsq1 : 1 ≤ (Real.exp P) ^ 2 := hexp1.trans hsq
  have hpoly :
      2 * ((2 * C + 2 * K * L) * (a : ℝ) + K * L) + 4 * a +
        2 * (1 + 2 * (2 * C + K)) * g ≤
      2 * ((2 * Real.exp P + 2 * Real.exp P * Real.exp P) * D + Real.exp P * Real.exp P) +
        4 * D + 2 * (1 + 2 * (2 * Real.exp P + Real.exp P)) * D := by
    gcongr
  have hpolysimple :
      2 * ((2 * Real.exp P + 2 * Real.exp P * Real.exp P) * D + Real.exp P * Real.exp P) +
        4 * D + 2 * (1 + 2 * (2 * Real.exp P + Real.exp P)) * D ≤
      32 * (D + 1) * (Real.exp P) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hD,
      mul_le_mul_of_nonneg_left hsq1 hD]
  have h32 : (32 : ℝ) ≤ Real.exp 32 := by linarith [Real.add_one_le_exp (32 : ℝ)]
  calc
    _ ≤ 32 * (D + 1) * (Real.exp P) ^ 2 := hpoly.trans hpolysimple
    _ ≤ Real.exp 32 * Real.exp D * (Real.exp P) ^ 2 := by
      gcongr
      exact Real.add_one_le_exp D
    _ = Real.exp (32 + D + 2 * P) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem jointForecast_spatial_prefactor_bound
    {D P K A : ℝ} {d : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hd : (d : ℝ) ≤ D)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hKP : K ≤ Real.exp P) (hAP : A ≤ Real.exp P) :
    4 * (4 : ℝ) ^ d * (2 * K + 2 * ((d : ℝ) * A)) ≤
        Real.exp (8 * (D + P + 8)) ∧
      (4 : ℝ) ^ d * ((d : ℝ) * A) ≤ Real.exp (8 * (D + P + 8)) := by
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    linarith only [h]
  have hpow : (4 : ℝ) ^ d ≤ Real.exp (2 * D) := by
    calc
      _ ≤ (Real.exp 2) ^ d := by gcongr
      _ = Real.exp ((d : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hd])
  have hdexp : (d : ℝ) ≤ Real.exp D := hd.trans (by linarith only [Real.add_one_le_exp D])
  have hdA : (d : ℝ) * A ≤ Real.exp (D + P) := by
    rw [Real.exp_add]
    exact mul_le_mul hdexp hAP hA (Real.exp_nonneg _)
  have hKDP : K ≤ Real.exp (D + P) :=
    hKP.trans (Real.exp_le_exp.mpr (by linarith only [hD]))
  have hsum : 2 * K + 2 * ((d : ℝ) * A) ≤ 4 * Real.exp (D + P) := by
    linarith only [hKDP, hdA]
  constructor
  · calc
      _ ≤ 4 * Real.exp (2 * D) * (4 * Real.exp (D + P)) := by gcongr
      _ ≤ Real.exp 2 * Real.exp (2 * D) * (Real.exp 2 * Real.exp (D + P)) := by gcongr
      _ = Real.exp (2 + 2 * D + (2 + (D + P))) := by
        simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hD, hP])
  · calc
      _ ≤ Real.exp (2 * D) * Real.exp (D + P) := by gcongr
      _ = Real.exp (2 * D + (D + P)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hD, hP])

private theorem jointForecast_log_ge_parameter {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    P ≤ 8 * (D + P + 8) := by linarith only [hD, hP]

private theorem jointForecast_scaled_small {B E z : ℝ}
    (hz : z ≤ Real.exp (-(B + E + 4))) :
    Real.exp B * z ≤ Real.exp (-(E + 4)) := by
  calc
    _ ≤ Real.exp B * Real.exp (-(B + E + 4)) :=
      mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem jointForecast_small_half {E : ℝ} (hE : 0 ≤ E) :
    Real.exp (-(E + 4)) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hE, Real.add_one_le_exp (E + 4)]

theorem allocatedJointForecastError_le_prefactor
    {D P K C L A δ ξ : ℝ} {d a g q S : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hd : (d : ℝ) ≤ D) (ha : (a : ℝ) ≤ D) (hg : (g : ℝ) ≤ D)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hKP : K ≤ Real.exp P) (hCP : C ≤ Real.exp P)
    (hLP : L ≤ Real.exp P) (hAP : A ≤ Real.exp P)
    (hq : 0 < q) (_hS : 0 < S) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) :
    allocatedJointForecastError d a g q S K C L A δ ξ ≤
      Real.exp (8 * (D + P + 8)) * δ + Real.exp (8 * (D + P + 8)) * ξ +
        Real.exp (8 * (D + P + 8)) * ((q : ℝ) / S) := by
  have hspatial := (jointForecast_spatial_prefactor_bound hD hP hd hK hA hKP hAP).1
  have hmesh := jointForecast_mesh_prefactor_bound hD hP ha hg hK hC hL hKP hCP hLP
  have hKbig := hKP.trans (Real.exp_le_exp.mpr (jointForecast_log_ge_parameter hD hP))
  have hratio : (1 : ℝ) / S ≤ (q : ℝ) / S := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hq
  have hKL := mul_le_mul_of_nonneg_left hratio (mul_nonneg hK hL)
  have hraw : allocatedJointForecastError d a g q S K C L A δ ξ ≤
      (4 * (4 : ℝ) ^ d * (2 * K + 2 * ((d : ℝ) * A))) * δ + K * ξ +
        (2 * ((2 * C + 2 * K * L) * (a : ℝ) + K * L) + 4 * a +
          2 * (1 + 2 * (2 * C + K)) * g) * ((q : ℝ) / S) := by
    unfold allocatedJointForecastError
    nlinarith only [hKL]
  exact hraw.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hspatial hδ)
      (mul_le_mul_of_nonneg_right hKbig hξ))
    (mul_le_mul_of_nonneg_right hmesh (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

theorem allocatedJointForecastError_absorb
    {D P E K C L A δ ξ : ℝ} {d a g q S : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hd : (d : ℝ) ≤ D) (ha : (a : ℝ) ≤ D) (hg : (g : ℝ) ≤ D)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hKP : K ≤ Real.exp P) (hCP : C ≤ Real.exp P)
    (hLP : L ≤ Real.exp P) (hAP : A ≤ Real.exp P)
    (hq : 0 < q) (hS : 0 < S) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hδsmall : δ ≤ Real.exp (-(8 * (D + P + 8) + E + 4)))
    (hξsmall : ξ ≤ Real.exp (-(8 * (D + P + 8) + E + 4)))
    (hfloor : Real.exp (8 * (D + P + 8)) * ((q : ℝ) / S) ≤ Real.exp (-(E + 4))) :
    allocatedJointForecastError d a g q S K C L A δ ξ ≤ Real.exp (-E) ∧
      δ ≤ 1 ∧ (4 : ℝ) ^ d * ((d : ℝ) * A) * δ ≤ 1 / 2 := by
  have hfirst := allocatedJointForecastError_le_prefactor hD hP hd ha hg hK hC hL hA
    hKP hCP hLP hAP hq hS hδ hξ
  have hδbound := jointForecast_scaled_small hδsmall
  have hξbound := jointForecast_scaled_small hξsmall
  have htotal : allocatedJointForecastError d a g q S K C L A δ ξ ≤
      3 * Real.exp (-(E + 4)) := by linarith only [hfirst, hδbound, hξbound, hfloor]
  have hthree : (3 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
  refine ⟨htotal.trans ?_, hδsmall.trans ?_, ?_⟩
  · calc
      _ ≤ Real.exp 4 * Real.exp (-(E + 4)) := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
      _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring
  · exact Real.exp_le_one_iff.mpr (by linarith only [hD, hP, hE])
  · exact (mul_le_mul_of_nonneg_right
      (jointForecast_spatial_prefactor_bound hD hP hd hK hA hKP hAP).2 hδ).trans
        (hδbound.trans (jointForecast_small_half hE))

theorem exists_allocatedJointForecastErrorBudget
    {D P V E : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let B := 8 * (D + P + 8)
    let δ := Real.exp (-(B + E + 4))
    ∃ Lmin : ℕ, 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (B + V + E + 6) ∧
      ∀ {d a g q S : ℕ} {K C L A : ℝ},
      (d : ℝ) ≤ D → (a : ℝ) ≤ D → (g : ℝ) ≤ D →
      0 ≤ K → 0 ≤ C → 0 ≤ L → 0 ≤ A →
      K ≤ Real.exp P → C ≤ Real.exp P → L ≤ Real.exp P → A ≤ Real.exp P →
      0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S →
      ∀ {G N X : Type*} [Fintype G] [Fintype N] [Fintype X]
        {r M : ℕ} (selection : Fin r ↪ G) {p lateTarget : ℝ},
      B + E + 4 ≤ lateTarget →
      let ξ := normalizedTupleNarrowWidth X N selection M p lateTarget
      0 < δ ∧ δ ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧
      2 ≤ S ∧ q ≤ S ∧ C * ((q : ℝ) / S) < 1 ∧
      (4 : ℝ) ^ d * ((d : ℝ) * A) * δ ≤ 1 / 2 ∧
      allocatedJointForecastError d a g q S K C L A δ ξ ≤ Real.exp (-E) := by
  intro B δ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨Lmin, hL, hLbound, hfloor⟩ := exists_forecast_mesh_floor hB hV
    (show 0 ≤ E + 4 by linarith only [hE])
  refine ⟨Lmin, hL, ?_, ?_⟩
  · convert hLbound using 1
    congr 1
    ring
  intro d a g q S K C L A hd ha hg hK hC hLip hA hKP hCP hLP hAP hq hqV hLS
    G N X _ _ _ r M selection p lateTarget hlate ξ
  have hS : 0 < S := hL.trans_le hLS
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hratio : 0 ≤ (q : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hSr.le
  have hmesh := hfloor (Real.exp_nonneg B) (le_refl (Real.exp B)) hqV hLS
  have hδ0 : 0 < δ := Real.exp_pos _
  have hξ0 : 0 < ξ := normalizedTupleNarrowWidth_pos X N selection M p lateTarget
  have hξsmall : ξ ≤ Real.exp (-(B + E + 4)) :=
    (normalizedTupleNarrowWidth_le_exp X N selection M p lateTarget).trans
      (Real.exp_le_exp.mpr (neg_le_neg hlate))
  obtain ⟨herror, hδone, hmass⟩ := allocatedJointForecastError_absorb hD hP hE
    hd ha hg hK hC hLip hA hKP hCP hLP hAP hq hS hδ0.le hξ0.le
    (le_refl δ) hξsmall hmesh
  have hsmall : Real.exp (-(E + 4)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hE])
  have hratioSmall : (q : ℝ) / S < 1 :=
    (le_mul_of_one_le_left hratio (Real.one_le_exp hB)).trans_lt (hmesh.trans_lt hsmall)
  have hqS : q < S := Nat.cast_lt.mp ((div_lt_one hSr).mp hratioSmall)
  have hCmesh : C * ((q : ℝ) / S) < 1 :=
    (mul_le_mul_of_nonneg_right
      (hCP.trans (Real.exp_le_exp.mpr (jointForecast_log_ge_parameter hD hP))) hratio).trans_lt
        (hmesh.trans_lt hsmall)
  refine ⟨hδ0, hδone, hξ0, hξsmall.trans ?_, by omega, hqS.le, hCmesh, hmass, herror⟩
  exact Real.exp_le_one_iff.mpr (by linarith only [hB, hE])

theorem allocatedJointForecast_mesh_of_exp_size
    {G J X : Type*} {P W τ ξ H : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (N modulus : X → ℕ) (hmodulus : ∀ i, (modulus i : ℝ) ≤ Real.exp P)
    (hsize : ∀ i, Real.exp (spatialSamplingBudget (2 * P) + P + H) ≤ (N i : ℝ)) :
    ∀ z : Option (G ⊕ J) × X, (modulus z.2 : ℝ) /
      narrowTrimmedSpatialWidths W τ ξ N z ≤ Real.exp (-H) := by
  have hN (i : X) : 0 < N i :=
    Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hsize i))
  obtain ⟨hβ, hβinv, hwidth⟩ :=
    narrow_sampler_width_bounds (G := G) (J := J) hP hW hWP hτ hτP hξ hξ1 hξP N hN
  intro z
  have hNr : (0 : ℝ) < N z.2 := Nat.cast_pos.mpr (hN z.2)
  have hnum : (modulus z.2 : ℝ) * (spatialWidthFraction (2 * P) (ξ * τ))⁻¹ ≤
      Real.exp (P + spatialSamplingBudget (2 * P)) := by
    rw [Real.exp_add]
    exact mul_le_mul (hmodulus z.2) (by simpa only [one_div] using hβinv)
      (inv_nonneg.mpr hβ.le) (Real.exp_nonneg _)
  have hden : Real.exp (P + spatialSamplingBudget (2 * P)) ≤
      Real.exp (-H) * (N z.2 : ℝ) := by
    calc
      _ = Real.exp (-H) * Real.exp (spatialSamplingBudget (2 * P) + P + H) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsize z.2) (Real.exp_nonneg _)
  calc
    _ ≤ (modulus z.2 : ℝ) /
        (spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hβ hNr) (hwidth z)
    _ = ((modulus z.2 : ℝ) * (spatialWidthFraction (2 * P) (ξ * τ))⁻¹) / (N z.2 : ℝ) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := (div_le_iff₀ hNr).mpr (hnum.trans hden)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def fixedPathForecastError
    (a g q S : ℕ) (K C L η ξ : ℝ) : ℝ :=
  ((a : ℝ) * ((q : ℝ) / S) +
    (2 * ((2 * C + K * L * 2) * ((a : ℝ) * ((q : ℝ) / S)) +
      K * L * (1 / S)) + 2 * η)) +
    (1 + 2 * (2 * C + K)) * ((g : ℝ) * ((q : ℝ) / S)) + K * ξ

theorem fixedPathForecastError_eq_joint
    {Input G : Type*} [Fintype Input] [Fintype G]
    (q S : ℕ) (K C L η ξ : ℝ) :
    fixedPathForecastError (Fintype.card Input) (Fintype.card G) q S K C L η ξ =
      (((Fintype.card Input : ℝ) * ((q : ℝ) / S) +
        (2 * ((2 * C + K * L * 2) * (∑ _ : Input, (q : ℝ) / S) +
          K * L * (1 / S)) + 2 * η)) +
      (1 + 2 * (2 * C + K)) * ((Fintype.card G : ℝ) * ((q : ℝ) / S))) + K * ξ := by
  simp only [fixedPathForecastError, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem fixedPathForecastError_le_prefactor
    {D P K C H L η ξ : ℝ} {a g q S : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : (a : ℝ) ≤ D) (hg : (g : ℝ) ≤ D)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (_hH : 0 ≤ H) (hL : 0 ≤ L) (hLH : L ≤ 2 * H)
    (hKP : K ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hHP : H ≤ Real.exp P)
    (hq : 0 < q) (hη : 0 ≤ η) (hξ : 0 ≤ ξ) :
    fixedPathForecastError a g q S K C L η ξ ≤
      Real.exp (8 * (D + P + 9)) * ((q : ℝ) / S) +
      Real.exp (8 * (D + P + 9)) * η + Real.exp (8 * (D + P + 9)) * ξ := by
  have hexp : Real.exp P ≤ Real.exp (P + 1) := Real.exp_le_exp.mpr (by linarith)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hLP : L ≤ Real.exp (P + 1) := by
    rw [Real.exp_add]
    exact hLH.trans ((mul_le_mul_of_nonneg_left hHP (by norm_num)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg P)]))
  have hmesh := jointForecast_mesh_prefactor_bound hD (show 0 ≤ P + 1 by linarith)
    ha hg hK hC hL (hKP.trans hexp) (hCP.trans hexp) hLP
  have hmesh' :
      (a : ℝ) + 2 * ((2 * C + 2 * K * L) * a + K * L) +
        (1 + 2 * (2 * C + K)) * g ≤ Real.exp (8 * (D + P + 9)) := by
    have hnon : 0 ≤ (1 + 2 * (2 * C + K)) * g := by positivity
    have he : 8 * (D + (P + 1) + 8) = 8 * (D + P + 9) := by ring
    rw [he] at hmesh
    exact (show (a : ℝ) + 2 * ((2 * C + 2 * K * L) * a + K * L) +
        (1 + 2 * (2 * C + K)) * g ≤
        2 * ((2 * C + 2 * K * L) * a + K * L) + 4 * a +
          2 * (1 + 2 * (2 * C + K)) * g by
        nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]).trans hmesh
  have hratio : (1 : ℝ) / S ≤ (q : ℝ) / S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hq) (Nat.cast_nonneg _)
  have hKL := mul_le_mul_of_nonneg_left hratio (mul_nonneg hK hL)
  have hraw : fixedPathForecastError a g q S K C L η ξ ≤
      ((a : ℝ) + 2 * ((2 * C + 2 * K * L) * a + K * L) +
        (1 + 2 * (2 * C + K)) * g) * ((q : ℝ) / S) + 2 * η + K * ξ := by
    unfold fixedPathForecastError
    nlinarith only [hKL]
  have hPbig : P ≤ 8 * (D + P + 9) := by linarith
  have hKbig := hKP.trans (Real.exp_le_exp.mpr hPbig)
  have htwobig : (2 : ℝ) ≤ Real.exp (8 * (D + P + 9)) :=
    htwo.trans (Real.exp_le_exp.mpr (by linarith))
  exact hraw.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hmesh' (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (mul_le_mul_of_nonneg_right htwobig hη))
    (mul_le_mul_of_nonneg_right hKbig hξ))

private theorem fixedPath_scaled_small {B E z : ℝ}
    (hz : z ≤ Real.exp (-(B + E + 4))) :
    Real.exp B * z ≤ Real.exp (-(E + 4)) := by
  calc
    _ ≤ Real.exp B * Real.exp (-(B + E + 4)) :=
      mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem fixedPathForecastError_absorb
    {D P E K C H L η ξ : ℝ} {a g q S : ℕ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) (ha : (a : ℝ) ≤ D) (hg : (g : ℝ) ≤ D)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H) (hL : 0 ≤ L) (hLH : L ≤ 2 * H)
    (hKP : K ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hHP : H ≤ Real.exp P)
    (hq : 0 < q) (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (hηsmall : η ≤ Real.exp (-(8 * (D + P + 9) + E + 4)))
    (hξsmall : ξ ≤ Real.exp (-(8 * (D + P + 9) + E + 4)))
    (hfloor : Real.exp (8 * (D + P + 9)) * ((q : ℝ) / S) ≤ Real.exp (-(E + 4))) :
    fixedPathForecastError a g q S K C L η ξ ≤ Real.exp (-E) := by
  have hpre := fixedPathForecastError_le_prefactor (S := S) hD hP ha hg hK hC hH hL hLH
    hKP hCP hHP hq hη hξ
  have hηb := fixedPath_scaled_small hηsmall
  have hξb := fixedPath_scaled_small hξsmall
  have htotal : fixedPathForecastError a g q S K C L η ξ ≤ 3 * Real.exp (-(E + 4)) := by
    linarith only [hpre, hηb, hξb, hfloor]
  have hthree : (3 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
  refine htotal.trans ?_
  calc
    _ ≤ Real.exp 4 * Real.exp (-(E + 4)) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem exists_fixedPathForecastErrorBudget
    {D P V E : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let B := 8 * (D + P + 9)
    let η := Real.exp (-(B + E + 4))
    ∃ Lmin : ℕ, 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (B + V + E + 6) ∧
      ∀ {a g q S : ℕ} {K C H L : ℝ},
      (a : ℝ) ≤ D → (g : ℝ) ≤ D →
      0 ≤ K → 0 ≤ C → 0 ≤ H → 0 ≤ L → L ≤ 2 * H →
      K ≤ Real.exp P → C ≤ Real.exp P → H ≤ Real.exp P →
      0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S →
      ∀ {G N X : Type*} [Fintype G] [Fintype N] [Fintype X]
        {r M : ℕ} (selection : Fin r ↪ G) {p lateTarget : ℝ},
      B + E + 4 ≤ lateTarget →
      let ξ := normalizedTupleNarrowWidth X N selection M p lateTarget
      0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧
      2 ≤ S ∧ q ≤ S ∧ C * ((q : ℝ) / S) < 1 ∧
      fixedPathForecastError a g q S K C L η ξ ≤ Real.exp (-E) := by
  intro B η
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨Lmin, hLmin, hLbound, hfloor⟩ := exists_forecast_mesh_floor hB hV
    (show 0 ≤ E + 4 by linarith only [hE])
  refine ⟨Lmin, hLmin, ?_, ?_⟩
  · convert hLbound using 1
    congr 1
    ring
  intro a g q S K C H L ha hg hK hC hH hL hLH hKP hCP hHP hq hqV hLS
    G N X _ _ _ r M selection p lateTarget hlate ξ
  have hS : 0 < S := hLmin.trans_le hLS
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hratio : 0 ≤ (q : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hSr.le
  have hmesh := hfloor (Real.exp_nonneg B) (le_refl (Real.exp B)) hqV hLS
  have hη0 : 0 < η := Real.exp_pos _
  have hξ0 : 0 < ξ := normalizedTupleNarrowWidth_pos X N selection M p lateTarget
  have hξsmall : ξ ≤ Real.exp (-(B + E + 4)) :=
    (normalizedTupleNarrowWidth_le_exp X N selection M p lateTarget).trans
      (Real.exp_le_exp.mpr (neg_le_neg hlate))
  have herror := fixedPathForecastError_absorb hD hP ha hg hK hC hH hL hLH
    hKP hCP hHP hq hη0.le hξ0.le (le_refl η) hξsmall hmesh
  have hsmall : Real.exp (-(E + 4)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hE])
  have hratioSmall : (q : ℝ) / S < 1 :=
    (le_mul_of_one_le_left hratio (Real.one_le_exp hB)).trans_lt (hmesh.trans_lt hsmall)
  have hqS : q < S := Nat.cast_lt.mp ((div_lt_one hSr).mp hratioSmall)
  have hPbig : P ≤ B := by dsimp only [B]; linarith only [hD, hP]
  have hCmesh : C * ((q : ℝ) / S) < 1 :=
    (mul_le_mul_of_nonneg_right
      (hCP.trans (Real.exp_le_exp.mpr hPbig)) hratio).trans_lt (hmesh.trans_lt hsmall)
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hB, hE])
  exact ⟨hη0, hηone, hξ0, hξsmall.trans hηone, by omega, hqS.le, hCmesh, herror⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_normalizedTupleForecastWidth_budget :
    ∃ A : ℕ, 2 ≤ A ∧
    ∀ {G N X : Type*} [Fintype G] [Fintype N] [Fintype X]
      {q M : ℕ} (selection : Fin q ↪ G) {p E : ℝ},
      0 ≤ p → 0 ≤ E → (M : ℝ) ≤ Real.exp p →
      ((q + 1 : ℕ) : ℝ) ≤ p → (Fintype.card G : ℝ) ≤ p →
      (Fintype.card N : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
      let ξ := normalizedTupleNarrowWidth X N selection M p E
      0 < ξ ∧ ξ ≤ Real.exp (-E) ∧ ξ⁻¹ ≤ Real.exp ((p + E + A) ^ A) := by
  obtain ⟨A, hA, hbound⟩ := exists_spatialParameterBudget_bound
  refine ⟨A, hA, ?_⟩
  intro G N X _ _ _ q M selection p E hp hE hM hq hG hN hX ξ
  have hwidth := (normalizedTupleEarlyParameters_bound selection hp hE (le_refl 0)
    hM hq hG hN hX).2
  have hprimitive := (spatialParameterBudget_bounds hp hE (le_refl 0)).2.1
  have hpoly := hbound hp hE (le_refl 0)
  have hlog : 2 * (spatialPrimitiveEnvelope p E 0 +
      spatialTupleToleranceLog (spatialPrimitiveEnvelope p E 0)) + 4 ≤ (p + E + A) ^ A := by
    simpa only [add_zero] using hprimitive.trans hpoly
  exact ⟨normalizedTupleNarrowWidth_pos X N selection M p E,
    normalizedTupleNarrowWidth_le_exp X N selection M p E,
    hwidth.trans (Real.exp_le_exp.mpr hlog)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem fixedPath_scalarCubeBoundary_empty : scalarCubeGridBoundaryConstant Empty = 4 := by
  norm_num [scalarCubeGridBoundaryConstant]

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}

theorem exists_allocatedFixedPathForecastErrorBudget
    {D P V E : ℝ} (hD : 0 ≤ D) (hP : 2 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hG : (Fintype.card G : ℝ) ≤ D)
    (hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ P) :
    let early := 8 * (D + P + 9)
    let η := Real.exp (-(early + E + 4))
    ∃ Lmin : ℕ, 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (early + V + E + 6) ∧
      ∀ (S : LayerSamplerScale (G := G) B U basis R σ) {t : ℝ},
      0 ≤ t → t ≤ 1 → ∀ (Kφ : ℝ≥0), (Kφ : ℝ) ≤ Real.exp P →
      ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S.value →
      ∀ {G' N X : Type*} [Fintype G'] [Fintype N] [Fintype X]
        {r M : ℕ} (selection : Fin r ↪ G') {p lateTarget : ℝ},
      early + E + 4 ≤ lateTarget →
      let ξ := normalizedTupleNarrowWidth X N selection M p lateTarget
      0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧
      2 ≤ S.value ∧ q ≤ S.value ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1 ∧
      fixedPathForecastError
        (Fintype.card (PrincipalTupleIndex
          (fun a : {a // ¬allocatedShortAxis (I := I) U basis S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val)))
        (Fintype.card G) q S.value Kφ (scalarCubeGridBoundaryConstant Empty)
        (allocatedOriginalSampleFullSliceLip B U basis S t) η ξ ≤ Real.exp (-E) := by
  intro early η
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨Lmin, hL, hLbound, hbudget⟩ := exists_fixedPathForecastErrorBudget hD hP0 hV hE
  refine ⟨Lmin, hL, hLbound, ?_⟩
  intro S t ht0 ht1 Kφ hK q hq hqV hLS G' N X _ _ _ r M selection p lateTarget hlate ξ
  have ha : (Fintype.card (PrincipalTupleIndex
      (fun a : {a // ¬allocatedShortAxis (I := I) U basis S.value a} => B a.val)
      (fun a => layerSamplerDegree I n a.val)) : ℝ) ≤ D := by
    apply le_trans _ hInput
    exact_mod_cast allocatedOriginalSampleLiftInput_card_le_allAxis B U basis S
  have hC0 : 0 ≤ scalarCubeGridBoundaryConstant Empty := by
    rw [fixedPath_scalarCubeBoundary_empty]
    norm_num
  have hCP : scalarCubeGridBoundaryConstant Empty ≤ Real.exp P := by
    rw [fixedPath_scalarCubeBoundary_empty]
    have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h2
    exact (by linarith : (4 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr hP)
  exact hbudget (G := G') (N := N) (X := X) (M := M) (p := p) ha hG Kφ.coe_nonneg hC0
    (allocatedOriginalSampleLiftLip B U basis S).coe_nonneg
    (allocatedOriginalSampleFullSliceLip B U basis S t).coe_nonneg
    (allocatedOriginalSampleFullSliceLip_coe_le_two B U basis S ht0 ht1)
    hK hCP (allocatedOriginalSampleLiftLip_le_exp_of_allAxis B U basis S hLift)
    hq hqV hLS selection hlate

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathAmbientUniformPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

def fixedPathComparisonPrecision (E : ℝ) : ℝ := E + 4

noncomputable def fixedPathForecastTolerance (E : ℝ) : ℝ :=
  Real.exp (-(E + 8))

def fixedPathAmbientPrecision (Q E : ℝ) : ℝ := Q + E + 8

theorem fixedPathAmbientScalarPrecision_parameters {Q E : ℝ}
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    0 ≤ fixedPathComparisonPrecision E ∧
    0 < fixedPathForecastTolerance E ∧ fixedPathForecastTolerance E ≤ 1 ∧
    0 ≤ fixedPathAmbientPrecision Q E ∧
    fixedPathForecastTolerance E ≤ Real.exp (-(fixedPathComparisonPrecision E + 4)) ∧
    Q + fixedPathComparisonPrecision E + 4 ≤ fixedPathAmbientPrecision Q E := by
  unfold fixedPathComparisonPrecision fixedPathForecastTolerance fixedPathAmbientPrecision
  refine ⟨by linarith, Real.exp_pos _, ?_, by linarith, ?_, by linarith⟩
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · apply Real.exp_le_exp.mpr
    linarith

theorem fixedPathAmbientScalarPrecision_ambient {Q E M : ℝ}
    (hM : M ≤ Real.exp Q) :
    2 * fixedPathForecastTolerance E + M * Real.exp (-fixedPathAmbientPrecision Q E) ≤
      Real.exp (-fixedPathComparisonPrecision E) := by
  apply forecast_ambient_exp_error (Q := Q)
  · unfold fixedPathForecastTolerance fixedPathComparisonPrecision
    apply Real.exp_le_exp.mpr
    linarith
  · exact hM
  · unfold fixedPathComparisonPrecision fixedPathAmbientPrecision
    linarith

theorem fixedPathAmbientScalarPrecision_error {Q E M sourceError : ℝ}
    (hM : M ≤ Real.exp Q)
    (hsource : sourceError ≤ Real.exp (-fixedPathComparisonPrecision E)) :
    sourceError + Real.exp (-fixedPathComparisonPrecision E) +
      (2 * fixedPathForecastTolerance E + M * Real.exp (-fixedPathAmbientPrecision Q E)) ≤
      Real.exp (-E) := by
  have hambient := fixedPathAmbientScalarPrecision_ambient (E := E) hM
  have hthree : (3 : ℝ) ≤ Real.exp 4 := by
    linarith only [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 3 * Real.exp (-fixedPathComparisonPrecision E) := by
      linarith only [hsource, hambient]
    _ ≤ Real.exp 4 * Real.exp (-fixedPathComparisonPrecision E) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = Real.exp (-E) := by
      rw [← Real.exp_add]
      unfold fixedPathComparisonPrecision
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

theorem fixedPathSlicedAmbientScalarPrecision_error
    (dout dj dc d : ℕ) (hdout : dout ≤ d) (hdj : dj ≤ d) (hdc : dc ≤ d)
    {Pg E Q Mmass sourceError Dgrid L C K δgrid : ℝ}
    (hPg : 0 ≤ Pg) (hE : 0 ≤ E)
    (hsource : sourceError ≤ Real.exp (-(E + 4))) (hM : Mmass ≤ Real.exp Q)
    (hD : 0 ≤ Dgrid) (hL : 0 ≤ L) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hDP : Dgrid ≤ Real.exp Pg) (hLP : L ≤ Real.exp Pg)
    (hCP : C ≤ Real.exp Pg) (hKP : K ≤ Real.exp Pg)
    (hδ : 0 ≤ δgrid) (hmesh : δgrid ≤ forecastJointGridMesh d Pg (E + 4)) :
    sourceError + (2 * Real.exp (-(E + 8)) + Mmass * Real.exp (-(Q + E + 8))) +
      forecastJointGridError dout dj dc (forecastJointGridCutoff Pg (E + 4))
        Dgrid L C K δgrid ≤ Real.exp (-E) := by
  have hgrid := (forecastJointGridErrorBudget d hPg (show 0 ≤ E + 4 by linarith)).2.2.2.2
    hdout hdj hdc hD hL hC hK hDP hLP hCP hKP hδ hmesh
  have htotal := fixedPathAmbientScalarPrecision_error hM hsource
  dsimp only [fixedPathComparisonPrecision, fixedPathForecastTolerance,
    fixedPathAmbientPrecision] at htotal
  linarith only [hgrid, htotal]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical

noncomputable def allocatedFixedPathAmbientFloorLog
    (d : ℕ) (D P V E Pg PR : ℝ) : ℝ :=
  max (8 * (D + P + 9) + V + E + 10)
    (forecastJointGridSamplerLog d Pg (E + 4) V PR + 1)

namespace VectorPolynomial
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}

theorem exists_allocatedFixedPathAmbientPrecision
    (d : ℕ) {D P V E Pg PR Q : ℝ}
    (hD : 0 ≤ D) (hP : 2 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hPg : 0 ≤ Pg) (hPR : 0 ≤ PR) (hQ : 0 ≤ Q)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hG : (Fintype.card G : ℝ) ≤ D)
    (hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ P) :
    let early := 8 * (D + P + 9)
    let η := Real.exp (-(early + E + 8))
    let δforecast := Real.exp (-(E + 8))
    let Aambient := Q + E + 8
    0 < δforecast ∧ 0 ≤ Aambient ∧
    ∃ Lmin : ℕ, 0 < Lmin ∧
      (Lmin : ℝ) ≤ Real.exp (allocatedFixedPathAmbientFloorLog d D P V E Pg PR) ∧
      ∀ (S : LayerSamplerScale (G := G) B U basis R σ) {t : ℝ},
      0 ≤ t → t ≤ 1 → ∀ (Kφ : ℝ≥0), (Kφ : ℝ) ≤ Real.exp P →
      ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S.value →
      ∀ {G' N X : Type*} [Fintype G'] [Fintype N] [Fintype X]
        {r Mperiod : ℕ} (selection : Fin r ↪ G') {p lateTarget : ℝ},
      early + E + 8 ≤ lateTarget →
      let ξ := normalizedTupleNarrowWidth X N selection Mperiod p lateTarget
      0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧
      2 ≤ S.value ∧ q ≤ S.value ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1 ∧
      forecastJointGridSamplerFloor d Pg (E + 4) V PR ≤ S.value ∧
      ∀ {Mmass : ℝ}, Mmass ≤ Real.exp Q →
      fixedPathForecastError
        (Fintype.card (PrincipalTupleIndex
          (fun a : {a // ¬allocatedShortAxis (I := I) U basis S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val)))
        (Fintype.card G) q S.value Kφ (scalarCubeGridBoundaryConstant Empty)
        (allocatedOriginalSampleFullSliceLip B U basis S t) η ξ +
        Real.exp (-(E + 4)) +
        (2 * δforecast + Mmass * Real.exp (-Aambient)) ≤ Real.exp (-E) := by
  intro early η δforecast Aambient
  have hE4 : 0 ≤ E + 4 := by linarith
  obtain ⟨Lsrc, hLsrc, hLbound, hbudget⟩ :=
    exists_allocatedFixedPathForecastErrorBudget B U basis hD hP hV hE4 hInput hG hLift
  let Lgrid := forecastJointGridSamplerFloor d Pg (E + 4) V PR
  refine ⟨Real.exp_pos _, by dsimp only [Aambient]; linarith, max Lsrc Lgrid,
    hLsrc.trans_le (le_max_left _ _), ?_, ?_⟩
  · rw [Nat.cast_max]
    apply max_le
    · refine hLbound.trans (Real.exp_le_exp.mpr ?_)
      dsimp only [allocatedFixedPathAmbientFloorLog]
      calc
        _ = 8 * (D + P + 9) + V + E + 10 := by ring
        _ ≤ _ := le_max_left _ _
    · exact (forecastJointGridSamplerFloor_le_exp d hPg hE4 hV hPR).trans
        (Real.exp_le_exp.mpr (le_max_right _ _))
  intro S t ht0 ht1 Kφ hK q hq hqV hLS G' N X _ _ _ r Mperiod selection p lateTarget hlate ξ
  have hsourceFloor : Lsrc ≤ S.value := (le_max_left _ _).trans hLS
  have hgridFloor : Lgrid ≤ S.value := (le_max_right _ _).trans hLS
  have hlate' : early + (E + 4) + 4 ≤ lateTarget := by linarith only [hlate]
  have h := hbudget S ht0 ht1 Kφ hK hq hqV hsourceFloor
    (G' := G') (N := N) (X := X) (M := Mperiod) (p := p) selection hlate'
  have heta : Real.exp (-(early + (E + 4) + 4)) = η := by
    dsimp only [η]
    congr 1
    ring
  rw [heta] at h
  change 0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧ 2 ≤ S.value ∧ q ≤ S.value ∧
    scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1 ∧
    fixedPathForecastError _ _ _ _ _ _ _ η ξ ≤ Real.exp (-(E + 4)) at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, hgridFloor, ?_⟩
  intro Mmass hM
  exact fixedPathAmbientScalarPrecision_error hM h.2.2.2.2.2.2.2

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical

namespace VectorPolynomial
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem exists_allocatedFixedPathAmbientUniformPrecision
    (d : ℕ) {D P V E Pg PR Q : ℝ}
    (hD : 0 ≤ D) (hP : 2 ≤ P) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hPg : 0 ≤ Pg) (hPR : 0 ≤ PR) (hQ : 0 ≤ Q)
    (hInput : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) ≤ D)
    (hG : (Fintype.card G : ℝ) ≤ D)
    (hLift : (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) : ℝ) * m ≤ P) :
    let early := 8 * (D + P + 9)
    let η := Real.exp (-(early + E + 8))
    let δforecast := Real.exp (-(E + 8))
    let Aambient := Q + E + 8
    0 < δforecast ∧ 0 ≤ Aambient ∧
    ∃ Lmin : ℕ, 0 < Lmin ∧
      (Lmin : ℝ) ≤ Real.exp (allocatedFixedPathAmbientFloorLog d D P V E Pg PR + 1) ∧
      ∀ {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ) {t : ℝ},
      0 ≤ t → t ≤ 1 → ∀ (Kφ : ℝ≥0), (Kφ : ℝ) ≤ Real.exp P →
      ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ Real.exp V → Lmin ≤ S.value →
      ∀ {G' N X : Type*} [Fintype G'] [Fintype N] [Fintype X]
        {r Mperiod : ℕ} (selection : Fin r ↪ G') {p lateTarget : ℝ},
      early + E + 8 ≤ lateTarget →
      let ξ := normalizedTupleNarrowWidth X N selection Mperiod p lateTarget
      0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧ ξ ≤ 1 ∧
      2 ≤ S.value ∧ q ≤ S.value ∧
      scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1 ∧
      forecastJointGridSamplerFloor d Pg (E + 4) V PR ≤ S.value ∧
      ∀ {Mmass : ℝ}, Mmass ≤ Real.exp Q →
      fixedPathForecastError
        (Fintype.card (PrincipalTupleIndex
          (fun a : {a // ¬allocatedShortAxis (I := I) U basis S.value a} => B a.val)
          (fun a => layerSamplerDegree I n a.val)))
        (Fintype.card G) q S.value Kφ (scalarCubeGridBoundaryConstant Empty)
        (allocatedOriginalSampleFullSliceLip B U basis S t) η ξ +
        Real.exp (-(E + 4)) +
        (2 * δforecast + Mmass * Real.exp (-Aambient)) ≤ Real.exp (-E) := by
  intro early η δforecast Aambient
  let H := allocatedFixedPathAmbientFloorLog d D P V E Pg PR
  let Lmin : ℕ := ⌈Real.exp H⌉₊
  have hH : 0 ≤ H := by
    apply le_trans _ (le_max_left _ _)
    linarith
  have hLbound : (Lmin : ℝ) ≤ Real.exp (H + 1) := by
    calc
      _ ≤ Real.exp H + 1 := (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
      _ = 1 + Real.exp H := add_comm _ _
      _ ≤ _ := one_add_le_exp_succ hH le_rfl
  have hLpos : 0 < Lmin := by
    exact_mod_cast (Real.exp_pos H).trans_le (Nat.le_ceil (Real.exp H))
  refine ⟨Real.exp_pos _, by dsimp only [Aambient]; linarith, Lmin, hLpos, hLbound, ?_⟩
  intro R σ S t ht0 ht1 Kφ hK q hq hqV hLS
  obtain ⟨_, _, Lold, _, holdbound, hbudget⟩ :=
    exists_allocatedFixedPathAmbientPrecision (R := R) (σ := σ) B U basis
      d hD hP hV hE hPg hPR hQ hInput hG hLift
  have holdle : Lold ≤ Lmin := by
    exact_mod_cast holdbound.trans (Nat.le_ceil (Real.exp H))
  intro G' N X _ _ _ r Mperiod selection p lateTarget hlate ξ
  exact hbudget S ht0 ht1 Kφ hK hq hqV (holdle.trans hLS)
    (G' := G') (N := N) (X := X) (Mperiod := Mperiod) (p := p) selection hlate

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedDiscreteIdeal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def allocatedSlicedPhysicalEndpointIdeal : (Output → ℝ) → ℝ :=
  diagonalDensityTransport (fun o => R o.1.2.val.1) (fun o => (hR o.1.2.val.1).ne')
    (allocatedSlicedAveragedIdealDensity B U basis S hB lower width)

noncomputable def allocatedSlicedPhysicalJetIdeal : (Jet → ℝ) → ℝ :=
  fun z => allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width (oneCubeJointJetEndpoints grid z)

theorem allocatedSlicedPhysicalEndpointIdeal_measurable :
    Measurable (allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width) := by
  have hm : Measurable (allocatedSlicedAveragedIdealDensity B U basis S hB lower width) :=
    (allocatedSlicedConditionalIdealDensity_measurable B U basis S hB lower width).stronglyMeasurable.integral_prod_left'.measurable
  exact linearDensityPullback_measurable _ hm

theorem allocatedSlicedPhysicalJetIdeal_measurable :
    Measurable (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width) :=
  (allocatedSlicedPhysicalEndpointIdeal_measurable B U basis S hR hB lower width).comp
    (oneCubeJointJetEndpoints_measurable grid)

theorem allocatedSlicedPhysicalEndpointIdeal_probability {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p) :
    (∀ z, 0 ≤ allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width z) ∧
      Integrable (allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width) ∧
      (∫ z, allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width z) = 1 := by
  have hp := (allocatedSlicedAveragedIdealDensity_law_probability B U basis S hB lower width
    ha hδ hprincipal hw hl).2
  refine ⟨linearDensityPullback_nonneg _ hp.1, linearDensityPullback_integrable _ hp.2.1, ?_⟩
  change (∫ z, linearDensityPullback _ _ z) = 1
  rw [linearDensityPullback_integral, hp.2.2]

theorem allocatedSlicedPhysicalJetIdeal_probability {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p) :
    (∀ z, 0 ≤ allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z) ∧
      Integrable (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width) ∧
      (∫ z, allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z) = 1 := by
  have hp := allocatedSlicedPhysicalEndpointIdeal_probability B U basis S hR hB lower width ha hδ hprincipal hw hl
  have hv := oneCubeJointJetEndpoints_volume grid
  exact ⟨fun z => hp.1 _, hv.integrable_comp_of_integrable hp.2.1,
    (hv.integral_comp (by rw [oneCubeJointJetEndpoints_equiv]; exact MeasurableEquiv.measurableEmbedding _) _).trans hp.2.2⟩

omit [∀ a, DecidableEq (B a)] in
theorem allocatedSlicedPhysicalJetIdeal_test [∀ a, DecidableEq (B a)]
    (φ : (Jet → ℝ) → ℝ) :
    (∫ z, allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z * φ z) =
      ∫ y, allocatedSlicedAveragedIdealDensity B U basis S hB lower width y *
        φ ((oneCubeJetEndpointEquiv {a // ¬grid a}).symm (fun o => R o.1.2.val.1 * y o)) := by
  let e := oneCubeJetEndpointEquiv {a // ¬grid a}
  have hv := oneCubeJetEndpointEquiv_volume {a // ¬grid a}
  have hi := hv.integral_comp e.measurableEmbedding
    (fun y => allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width y * φ (e.symm y))
  simp only [e, MeasurableEquiv.symm_apply_apply] at hi
  change (∫ z, allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width (oneCubeJointJetEndpoints grid z) * φ z) = _
  rw [oneCubeJointJetEndpoints_equiv, hi]
  exact diagonalDensityTransport_test_integral _ _ _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "Jac" => ‖(∏ o : Output, R (Sigma.fst (Subtype.val (Prod.snd (Sigma.fst o)))))⁻¹‖₊

theorem allocatedSlicedPhysicalJetIdeal_uniform_bounds
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (M : ℝ≥0) (hInv : ∀ j, (R j)⁻¹ ≤ M) :
    let C : ℝ≥0 := ⟨Real.exp (slicedJointDensityLogBudget O m P), Real.exp_nonneg _⟩
    (∀ z, |allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z| ≤ (Jac : ℝ) * C) ∧
      LipschitzWith ((Jac * (C * M)) * 2)
        (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width) := by
  intro C
  have hb := allocatedSlicedAveragedIdealDensity_uniform_bounds B U basis S O hO hB lower width
    ha hδ hP haP hδP hprincipal hw hl
  have hc (y) : |allocatedSlicedAveragedIdealDensity B U basis S hB lower width y| ≤ (C : ℝ) := by
    rw [abs_of_nonneg (hb.1 y).1]
    exact (hb.1 y).2
  constructor
  · intro z
    have he := diagonalDensityTransport_bound (fun o : Output => R o.1.2.val.1)
      (fun o => (hR o.1.2.val.1).ne') _ hc (oneCubeJointJetEndpoints grid z)
    convert he using 1 <;> rfl
  · have he := diagonalDensityTransport_lipschitz (fun o : Output => R o.1.2.val.1)
      (fun o => (hR o.1.2.val.1).ne') _ hb.2
      (fun o => (abs_of_pos (inv_pos.mpr (hR o.1.2.val.1))).le.trans (hInv o.1.2.val.1))
    have hcomp := he.comp (oneCubeJetEndpointEquiv_lipschitz {a // ¬grid a})
    change LipschitzWith _ (allocatedSlicedPhysicalEndpointIdeal B U basis S hR hB lower width ∘ oneCubeJointJetEndpoints grid)
    rw [oneCubeJointJetEndpoints_equiv]
    exact hcomp

theorem allocatedSlicedPhysicalJetIdeal_zero_off_ball
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (M : ℝ≥0) (hRM : ∀ j, R j ≤ M) (z : Jet → ℝ) (hz : 4 * (M : ℝ) < ‖z‖) :
    allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z = 0 := by
  let e := oneCubeJetEndpointEquiv {a // ¬grid a}
  let w : Output → ℝ := fun o => e z o / R o.1.2.val.1
  have hrec : (fun o : Output => R o.1.2.val.1 * w o) = e z := by
    funext o
    exact mul_div_cancel₀ _ (hR o.1.2.val.1).ne'
  have hs := coordinateScale_lipschitz (fun o : Output => R o.1.2.val.1)
    (fun o => (abs_of_pos (hR o.1.2.val.1)).le.trans (hRM o.1.2.val.1))
  have hnorm : ‖e z‖ ≤ (M : ℝ) * ‖w‖ := by
    have hh := hs.dist_le_mul w 0
    simp only [Pi.zero_apply, mul_zero] at hh
    change dist (fun o => R o.1.2.val.1 * w o) 0 ≤ (M : ℝ) * dist w 0 at hh
    simpa only [hrec, dist_zero_right] using hh
  have hw2 : 2 < ‖w‖ := by
    have he := oneCubeJet_norm_le {a // ¬grid a} z
    change ‖z‖ ≤ 2 * ‖e z‖ at he
    nlinarith [M.coe_nonneg]
  unfold allocatedSlicedPhysicalJetIdeal allocatedSlicedPhysicalEndpointIdeal
  rw [diagonalDensityTransport_eq, oneCubeJointJetEndpoints_equiv]
  have he := allocatedSlicedAveragedIdealDensity_zero_off_ball B U basis S hB lower width hwidth
    ha hδ hprincipal hw hl w hw2
  change |∏ o : Output, R o.1.2.val.1|⁻¹ * allocatedSlicedAveragedIdealDensity B U basis S hB lower width w = 0
  rw [he, mul_zero]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "Output" => (Σ _e : Row, Unit)

theorem allocatedSlicedLongJetProxy_uniform_l1
    (hR : ∀ j, 0 < R j) (hσpos : ∀ j, 0 < σ j)
    (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
    (hKernel : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hx : ∀ g, IntegerScalarCube S.value (fun j => (x g j : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun a => (u j a : ℤ)))
    {a δ η : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hσ : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a δ A η)
    : (∫ z, |allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z -
        allocatedSlicedLongJetProxy B U basis S x u s hKernel lower width z|) ≤ η := by
  have ht := slicedEndpointUniformScale_spec N O m ha hδ A.coe_nonneg hη
  have hσ1 (j) : σ j ≤ 1 := (le_abs_self _).trans ((hσ j).trans ht.2.1)
  have hi := allocatedSlicedPhysicalJetIdeal_probability B U basis S hR hB lower width ha hδ hprincipal hw hl
  have hp := allocatedSlicedLongJetProxy_probability B U basis S x u s hKernel lower width hR hσpos hσ1
  have hmi := allocatedSlicedPhysicalJetIdeal_measurable B U basis S hR hB lower width
  have hmp : Measurable (allocatedSlicedLongJetProxy B U basis S x u s hKernel lower width) :=
    (allocatedSlicedLongJetDensity_measurable B U basis S x u s hKernel lower width hR hσpos hσ1).stronglyMeasurable.integral_prod_left'.measurable
  apply density_l1_le_of_bounded_tests volume _ _ hmi hmp hi.2.1 hp.2.1
  intro φ hφ hφone
  let e := oneCubeJetEndpointEquiv {a // ¬grid a}
  let ψ : (Output → ℝ) → ℝ := φ ∘ e.symm
  have hψ : Measurable ψ := hφ.comp e.symm.measurable
  have he := allocatedSlicedOneCube_uniform_density_comparison B U basis S x u
    N O hN hO hB lower width hwidth hx hu ha hδ hδone hη hprincipal hw hl A hA hσ
    ψ hψ (fun y => hφone _)
  rw [allocatedSlicedPhysicalJetIdeal_test]
  have htest := allocatedSlicedLongJetProxy_endpoint_test B U basis S x u s hKernel lower width hR hσpos hσ1 ψ hψ
  have hcompose : (fun z => ψ (oneCubeJointJetEndpoints grid z)) = φ := by
    funext z
    simp only [ψ, e, Function.comp_apply, oneCubeJointJetEndpoints_equiv, MeasurableEquiv.symm_apply_apply]
  simp_rw [show ∀ z, ψ (oneCubeJointJetEndpoints grid z) = φ z from congrFun hcompose] at htest
  rw [htest]
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [∀ a, DecidableEq (B a)] in
theorem allocatedSlicedPhysicalJetIdeal_normalized_sites [∀ a, DecidableEq (B a)]
    (v : Finset (Fin 1) → LayerSamplerAxis I n → ℝ) :
    (∏ o : Output, R o.1.2.val.1) * allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
      (booleanSiteJets (fun _ : {a // ¬grid a} => id) (fun t a => R a.val.1 * v t a.val)) =
      allocatedSlicedAveragedIdealDensity B U basis S hB lower width (oneCubeSiteRestriction grid v) := by
  have hprod : 0 < ∏ o : Output, R o.1.2.val.1 := Finset.prod_pos (fun o _ => hR _)
  change (∏ o : Output, R o.1.2.val.1) *
    diagonalDensityTransport (fun o : Output => R o.1.2.val.1) (fun o => (hR _).ne')
      (allocatedSlicedAveragedIdealDensity B U basis S hB lower width)
      (oneCubeJointJetEndpoints grid
        (booleanSiteJets (fun _ : {a // ¬grid a} => id) (fun t a => R a.val.1 * v t a.val))) = _
  rw [oneCubeJointJetEndpoints_booleanSiteJets grid (fun t a => R a.1 * v t a),
    diagonalDensityTransport_eq, abs_of_pos hprod]
  have hcancel : (fun o : Output => oneCubeSiteRestriction grid (fun t a => R a.1 * v t a) o /
      R o.1.2.val.1) = oneCubeSiteRestriction grid v := by
    funext o
    exact mul_div_cancel_left₀ _ (hR _).ne'
  rw [hcancel, ← mul_assoc, mul_inv_cancel₀ hprod.ne', one_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable [DecidableEq G]
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) id (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P))
  (le_of_lt (Real.exp_pos _))
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
local notation "radius" => Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)

include hR hσ hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedSlicedLongJetProxy_output_bounds (hσ1 : ∀ j, σ j ≤ 1) :
    (∀ z, allocatedSlicedLongJetProxy B U basis S x u s hA lower width z ∈ Set.Icc (0 : ℝ) cap) ∧
      LipschitzWith lip (allocatedSlicedLongJetProxy B U basis S x u s hA lower width) := by
  have hm := allocatedSlicedLongJetDensity_measurable B U basis S x u s hA lower width hR hσ hσ1
  have hb (y : Endpoint → ℝ) := allocatedNormalizedLongJetDensity_output_bounds
    B U basis hR hσ S x (fun _ => id) s hA hM hi hP hMP hRP hRi hσi hcount u hσ1
      (oneCubeSlicedParameter degree grid lower width y)
  exact densityMixture_uniform_bound (unitBoxMeasure Endpoint)
    (allocatedSlicedLongJetDensity B U basis S x u s hA lower width) cap lip
    (fun z => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hb)

include hR hσ hM hi hP hMP hRP hRi hσi hcount in
omit [∀ a, DecidableEq (B a)] in
theorem allocatedSlicedLongJetProxy_zero_off_ball [∀ a, DecidableEq (B a)]
    (hσ1 : ∀ j, σ j ≤ 1)
    (hw : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (z : Jet → ℝ) (hz : radius < ‖z‖) :
    allocatedSlicedLongJetProxy B U basis S x u s hA lower width z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [oneCubeSlicedParameter_ae_norm_le degree grid lower width hw] with y hy
  exact allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x (fun _ => id) s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 (oneCubeSlicedParameter degree grid lower width y) hy z hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

omit [∀ a, DecidableEq (B a)] in
theorem allocatedSlicedPhysicalJetIdeal_normalized_coordinates [∀ a, DecidableEq (B a)]
    (z : Jet → ℝ) :
    (∏ o : Output, R o.1.2.val.1) * allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z =
      allocatedSlicedAveragedIdealDensity B U basis S hB lower width
        (oneCubeSiteRestriction grid (oneCubeNormalizedSites grid (fun a => R a.1) z)) := by
  have hprod : 0 < ∏ o : Output, R o.1.2.val.1 := Finset.prod_pos (fun o _ => hR _)
  rw [oneCubeNormalizedSites_restriction]
  change (∏ o : Output, R o.1.2.val.1) *
    diagonalDensityTransport (fun o : Output => R o.1.2.val.1) (fun o => (hR _).ne')
      (allocatedSlicedAveragedIdealDensity B U basis S hB lower width)
      (oneCubeJointJetEndpoints grid z) = _
  rw [diagonalDensityTransport_eq, abs_of_pos hprod, ← mul_assoc, mul_inv_cancel₀ hprod.ne', one_mul]

theorem allocatedSlicedPhysicalJetIdeal_cutoff
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (χ : (LayerSamplerAxis I n → ℝ) → ℝ)
    (hone : ∀ v, (∀ d, |v d| ≤ 2) → χ v = 1) (z : Jet → ℝ) :
    (∏ t : Finset (Fin 1), χ (oneCubeNormalizedSites grid (fun a => R a.1) z t)) *
      allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z =
      allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z := by
  by_cases hz : allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width z = 0
  · simp only [hz, mul_zero]
  · have hnorm : ‖fun o : Output => oneCubeJointJetEndpoints grid z o / R o.1.2.val.1‖ ≤ 2 := by
      by_contra! hn
      have he := allocatedSlicedAveragedIdealDensity_zero_off_ball B U basis S hB lower width
        hwidth ha hδ hprincipal hw hl _ hn
      apply hz
      change diagonalDensityTransport _ _ _ _ = 0
      rw [diagonalDensityTransport_eq, he, mul_zero]
    have hsites := oneCubeNormalizedSites_bound grid (fun a => R a.1) z (by norm_num) hnorm
    have hprod : (∏ t : Finset (Fin 1), χ (oneCubeNormalizedSites grid (fun a => R a.1) z t)) = 1 :=
      Finset.prod_eq_one (fun t _ => hone _ (hsites t))
    rw [hprod, one_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))

local notation "Output" => (Σ _e : OneCubeActiveRow grid, Unit)

variable (hR : ∀ j, 0 < R j)
variable (hB : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, 4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "Jac" => ‖(∏ o : Output, R (Sigma.fst (Subtype.val (Prod.snd (Sigma.fst o)))))⁻¹‖₊

theorem allocatedSlicedLongProfile_integrable
    (O : ℕ) (hO : Fintype.card (OneCubeActiveRow grid) ≤ O)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    {a δ P : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (hRbound : ∀ j, R j ≤ Real.exp P) (hInv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (modulus : ℕ)
    (residue : ∀ j, Matrix (Finset (Fin 1)) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {Cmask : ℝ} (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U basis S x (fun _ => id) j modulus (residue j) z ≤ Cmask) :
    Integrable (allocatedLongProfileDensity B U basis S x (fun _ => id) modulus residue
      (allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width))
      (allocatedLongJetReference B U basis S (fun _ => Finset (Fin 1))) := by
  have hb := allocatedSlicedPhysicalJetIdeal_uniform_bounds B U basis S hR hB lower width
    O hO ha hδ hP haP hδP hprincipal hw hl (NNReal.mk (Real.exp P) (Real.exp_nonneg _)) hInv
  have hs := allocatedSlicedPhysicalJetIdeal_zero_off_ball B U basis S hR hB lower width hwidth
    ha hδ hprincipal hw hl (NNReal.mk (Real.exp P) (Real.exp_nonneg _)) hRbound
  exact allocatedLongProfileDensity_integrable B U basis S x (fun _ => id) modulus residue
    _ (allocatedSlicedPhysicalJetIdeal_measurable B U basis S hR hB lower width)
    (mul_nonneg (by norm_num) (Real.exp_nonneg _)) hs hCmask
    (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)) hb.1 hmask

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedLongJetProxy_residue_l1 (hσ1 : ∀ j, σ j ≤ 1)
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option (Fin 1) → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε) :
    let Δ := fun z : Jet → ℝ => (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z) -
      allocatedSlicedLongJetProxy B U basis S x u s hA
        (fun a p => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩)
        (fun a p => (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩) z
    Integrable Δ ∧ (∫ z, |Δ z|) ≤
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet := by
  intro Δ
  let weights := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
    (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))
  let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
  let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
    (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
  let F := fun (v : ∀ j, IntegerScalarCubeBox (Fin 1) (H j)) =>
    principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
      (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)
  let proxy := allocatedSlicedLongJetProxy B U basis S x u s hA lower width
  let density := allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
  let radius := Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 :=
    (progression_slice_endpoint_geometry (c ⟨a,p⟩) (hL _) (hstep _) (hH _) hδ
      (hsubset _) (hdense _)).2.2.1
  have hF (v) (hv : 0 < weights.weight v) : ‖F v‖ ≤ 1 := by
    apply (principalTupleFlatten_norm_apply_le _ _ _ _).trans
    apply progressionTuple_norm_le L step H c hH (fun j => hw j.1 j.2) v
    intro j
    exact scalarCubeResidueWeights_cube_support (Fin 1) (H j) (M j) (by have := hH j; omega)
      (modulus j) (residue j) (hm j) (hmM j) (hsize j) (v j)
      (FiniteProbabilityWeights.pi_weight_pos_component _ v hv j)
  have hs (z : Jet → ℝ) (hz : radius < ‖z‖) : Δ z = 0 := by
    have hp : proxy z = 0 := allocatedSlicedLongJetProxy_zero_off_ball B U basis S x u s hA
      lower width hR hσ hMk hi hP hMkP hRP hRi hσi hcount hσ1 hw z hz
    have hd : weights.mean (fun v => density (F v) z) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : weights.weight v = 0
      · simp only [hv, zero_mul]
      · have hf := allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x
          (fun _ => id) s hA hMk hi hP hMkP hRP hRi hσi hcount u hσ1 (F v)
          (hF v (lt_of_le_of_ne (weights.nonneg v) (Ne.symm hv))) z hz
        exact mul_eq_zero_of_right _ hf
    exact sub_eq_zero.mpr (hd.trans hp.symm)
  have hint : Integrable (fun z => weights.mean (fun v => density (F v) z)) := by
    apply integrable_finsetSum
    intro v _
    exact ((allocatedNormalizedLongJetDensity_probability B U basis hR hσ S x u
      (fun _ => id) s hA hσ1 (F v)).2.1).const_mul (weights.weight v)
  have hip := (allocatedSlicedLongJetProxy_probability B U basis S x u s hA
    lower width hR hσ hσ1).2.1
  refine ⟨hint.sub hip, ?_⟩
  apply integral_norm_le_box Δ (Real.exp_nonneg _) hs
  intro z _
  exact allocatedSlicedLongJetProxy_residue_error B U basis hR hσ S x u s hA hMk hi hP hMkP
    hRP hRi hσi hcount hσ1 L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedDiscreteIdeal_l1
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option (Fin 1) → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun i => (u j i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let discrete := fun z =>
      (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
    (∫ z, |ideal z - discrete z|) ≤ η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet := by
  intro lower width ideal discrete
  let proxy := allocatedSlicedLongJetProxy B U basis S x u s hA lower width
  have hδhalf : 0 < δ / 2 := half_pos hδ
  have hδhalf1 : δ / 2 ≤ 1 := by linarith
  have ht := slicedEndpointUniformScale_spec N O m ha hδhalf A.coe_nonneg hη
  have hσ1 (j) : σ j ≤ 1 := (le_abs_self _).trans ((hσsmall j).trans ht.2.1)
  have hg (a) (p) := progression_slice_endpoint_geometry (c ⟨a,p⟩)
    (hL _) (hstep _) (hH _) hδ (hsubset _) (hdense _)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 := (hg a p).2.2.1
  have hl (a) (p) : 0 ≤ lower a p := (hg a p).1
  have hwδ (a) (p) : δ / 2 ≤ width a p := (hg a p).2.1
  have hcont := allocatedSlicedLongJetProxy_uniform_l1 B U basis S x u hR hσ s hA
    N O hN hO hB lower width hw hx hu ha hδhalf hδhalf1 hη hprincipal hwδ hl A hTransition hσsmall
  have hdisc := allocatedSlicedLongJetProxy_residue_l1 B U basis hR hσ S x u s hA hMk hi hP hMkP
    hRP hRi hσi hcount hσ1 L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh
  have hi := (allocatedSlicedPhysicalJetIdeal_probability B U basis S hR hB lower width
    ha hδhalf hprincipal hwδ hl).2.1
  have hp := (allocatedSlicedLongJetProxy_probability B U basis S x u s hA lower width hR hσ hσ1).2.1
  have hdiff : Integrable (fun z => ideal z - proxy z) := hi.sub hp
  calc
    _ ≤ ∫ z, (|ideal z - proxy z| + |discrete z - proxy z|) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
        (hdiff.abs.add hdisc.1.abs)
      apply Filter.Eventually.of_forall
      intro z
      change |ideal z - discrete z| ≤ |ideal z - proxy z| + |discrete z - proxy z|
      simpa only [abs_sub_comm (proxy z) (discrete z)] using
        abs_sub_le (ideal z) (proxy z) (discrete z)
    _ = (∫ z, |ideal z - proxy z|) + ∫ z, |discrete z - proxy z| :=
      integral_add hdiff.abs hdisc.1.abs
    _ ≤ _ := add_le_add hcont hdisc.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFiniteCoefficientL1
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedLongJet_residue_coefficient_comparison {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (u : PrincipalAxisTuples (α := α) grid sides)
    (p : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hr : ∀ v, p.weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j)
    (z : AllocatedLongJetRows B U basis S O) :
    let C := Real.exp (allocatedDensityLog (G := G) B α O P)
    let CM : ℝ := layerKernelIndexBound m M
    let normalized := fun v => principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v
    |p.mean (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
        allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
      (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        p.mean (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
          (normalized v) (allocatedLongJetRealCoordinates B U basis S z))| ≤
      Fintype.card {a // ¬grid a} * ε * (1 + CM * C + ε)^Fintype.card {a // ¬grid a} := by
  intro C CM normalized
  have hreplace := allocatedFixedKernel_replacement B U basis hR hσ S x rows hM selection hx hq
    hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hlarge modulus hperiod s hA hi u p residue hr
  have hcap := (allocatedLongJetTarget_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1).2.1
  have hCM : 1 ≤ CM := by
    change (1 : ℝ) ≤ (layerKernelIndexBound m M : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  have hm (a : {a // ¬grid a}) :
      0 ≤ allocatedLongJetMask B U basis S x rows modulus residue a (z a) ∧
        allocatedLongJetMask B U basis S x rows modulus residue a (z a) ≤ CM := by
    rcases a with ⟨⟨j,a⟩, ha⟩
    cases a with
    | inl i => exact ⟨zero_le_one, hCM⟩
    | inr i => exact (hreplace j i (Nat.lt_of_not_ge ha)).1 _
  have herr (v) (hv : p.weight v ≠ 0) (a : {a // ¬grid a}) :
      |allocatedLongJetOutputScale B U basis S (O := O) a *
          allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a) -
        allocatedLongJetMask B U basis S x rows modulus residue a (z a) *
          allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a (z a)| ≤ ε := by
    rcases a with ⟨⟨j,a⟩, ha⟩
    cases a with
    | inl i => simpa only [allocatedLongJetOutputScale, allocatedLongJetFactor,
        allocatedLongJetMask, allocatedLongJetTarget, normalized, sub_self, abs_zero] using hε.le
    | inr i => exact (hreplace j i (Nat.lt_of_not_ge ha)).2 v hv _
  have hid (v) : allocatedNormalizedLongJetDensity B U basis S x u rows s hA
      (normalized v) (allocatedLongJetRealCoordinates B U basis S z) =
      ∏ a, allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a (z a) := by
    exact Finset.prod_congr rfl (fun a _ =>
      (allocatedLongJetTarget_normalized B U basis S x u rows s hA (normalized v) z a).symm)
  simp_rw [hid]
  rw [← p.mean_const_mul, ← p.mean_sub]
  apply p.abs_mean_le_on_support
  intro v hv
  rw [allocatedLongJet_scaled_density]
  exact masked_product_error _ _ _ (Real.exp_nonneg _) (zero_le_one.trans hCM) hε.le
    (fun a => hcap _ a (z a))
    (fun a => by rw [abs_of_nonneg (hm a).1]; exact (hm a).2) (herr v hv)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m,
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
variable (hσ1 : ∀ j, σ j ≤ 1)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "T" => Real.exp (allocatedJetSupportLog (G := G) B α O P)
local notation "Q" => ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a
local notation "V" => (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))
local notation "reference" => allocatedLongJetReference B U basis S O

variable (w : FiniteProbabilityWeights (PrincipalAxisTuples (α := α)
  (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) (allocatedPrincipalSides B U basis S)))
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "density" => (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1)
local notation "normalized" => principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides)
local notation "target" => (fun (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
  (z : AllocatedLongJetRows B U basis S O) =>
  ∏ a, allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a (z a))
local notation "proxy" => (fun (z : AllocatedLongJetRows B U basis S O) =>
  (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) * w.mean (fun v => target v z))

omit [DecidableEq G] [∀ layer, DecidableEq (I layer)] [∀ axis, DecidableEq (B axis)] in
include hR hσ hσ1 in
theorem allocatedPrincipalLongJetTarget_measurable
    [DecidableEq G] [∀ layer, DecidableEq (I layer)] [∀ axis, DecidableEq (B axis)]
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    Measurable (target v) := by
  apply Finset.measurable_prod
  intro a _
  have he : Measurable (allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a) :=
    Measurable.of_uncurry_left
      (f := fun y za => allocatedLongJetTarget B U basis S x u rows s hA y a za)
      (x := normalized v)
      (allocatedLongJetTarget_row_measurable B U basis hR hσ S x u rows s hA hσ1 a)
  exact he.comp (measurable_pi_apply a)

include hR hσ hσ1 in
theorem allocatedFiniteLongJetProxy_measurable :
    Measurable (proxy : AllocatedLongJetRows B U basis S O → ℝ) := by
  have hm : Measurable (fun z : AllocatedLongJetRows B U basis S O =>
      ∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) :=
    Finset.measurable_prod _ (fun a _ =>
      (allocatedLongJetMask_measurable B U basis S x rows modulus residue a).comp (measurable_pi_apply a))
  exact hm.mul (w.mean_measurable (fun z v => target v z)
    (fun v => allocatedPrincipalLongJetTarget_measurable B U basis hR hσ S x u rows s hA hσ1 v))

omit [∀ layer, DecidableEq (I layer)] [∀ axis, DecidableEq (B axis)] in
include hR hσ hσ1 hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedLongJetTarget_principal_product_zero
    [∀ layer, DecidableEq (I layer)] [∀ axis, DecidableEq (B axis)]
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (z : AllocatedLongJetRows B U basis S O)
    (hz : z ∉ allocatedLongJetBox B U basis S O T) : target v z = 0 := by
  have hv : ‖normalized v‖ ≤ 1 :=
    principalTupleNormalized_norm_le (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) (principalAxisLength (fun a => ¬grid a) sides)
      (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩) v
  have ha : ∃ a, z a ∉ allocatedLongJetRowBox B U basis S O T a := by
    simpa only [allocatedLongJetBox, Set.mem_univ_pi, not_forall] using hz
  obtain ⟨a, ha⟩ := ha
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (allocatedLongJetTarget_zero_off_box B U basis S hR hσ x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 (normalized v) hv a (z a) ha)

include hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedFiniteLongJet_l1_comparison {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z, |w.mean (fun v => Q * density v z) - proxy z| ≤ ε) :
    Integrable (fun z => proxy z/Q) reference ∧
      (∫ z, |w.mean (fun v => density v z)-proxy z/Q| ∂reference) ≤ V*ε := by
  have hQ : 0 < Q := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U basis S a)
  have hf : Measurable (fun z => w.mean (fun v => density v z)) :=
    w.mean_measurable _ (fun v => allocatedLongJetDensity_measurable B U basis hR hσ S x u v rows s hA hσ1)
  have hfi : Integrable (fun z => w.mean (fun v => density v z)) reference :=
    integrable_finsetSum _ (fun v _ =>
      ((allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).2.1).const_mul (w.weight v))
  have hzero (z) (hz : z ∉ allocatedLongJetBox B U basis S O T) : w.mean (fun v => density v z) = 0 := by
    have hh : (fun v => density v z) = fun _ => 0 := by
      funext v
      exact allocatedLongJetDensity_zero_off_box B U basis S hR hσ x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1 v z hz
    rw [hh, w.mean_const]
  have hgzero (z) (hz : z ∉ allocatedLongJetBox B U basis S O T) : proxy z = 0 := by
    have hh (v) : target v z = 0 := by
      exact allocatedLongJetTarget_principal_product_zero B U basis hR hσ S x u rows s hA
        hM hi hP hMP hRP hRi hσi hcount hσ1 v z hz
    simp only [hh, w.mean_const, mul_zero]
  have hgm : Measurable (proxy : AllocatedLongJetRows B U basis S O → ℝ) := by
    exact allocatedFiniteLongJetProxy_measurable B U basis hR hσ S x u rows s hA hσ1 w modulus residue
  apply normalized_box_density_l1 reference (allocatedLongJetBox B U basis S O T)
    (allocatedLongJetBox_measurable B U basis S O T) (allocatedLongJetBox_measure_lt_top B U basis S O T)
    _ _ hf hgm hfi hzero hgzero hQ hε (allocatedLongJetBox_measure_bound B U basis S O (Real.exp_pos _).le)
  intro z
  simpa only [w.mean_const_mul] using he z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSlicedSupportedSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Coeff" => ActiveProfileCoefficientIndex G B degree grid
local notation "Row" => OneCubeActiveRow grid
local notation "axis" => (fun e : Row => Subtype.val (Prod.snd e))

theorem exists_allocatedSlicedIdeal_supported_site_expansion
    [∀ j, DecidableEq (I j)]
    (O : ℕ) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a // ¬grid a}, B a.val × Fin (degree a.val) → ℝ)
    {a δ P ε : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hP : 0 ≤ P)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (hw : ∀ j p, δ ≤ width j p) (hl : ∀ j p, 0 ≤ lower j p)
    (radius : ℝ≥0) (hradius : 0 < radius) (hε : 0 < ε)
    (hHP : 2 * (radius : ℝ) ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let Q := slicedJointDensityLogBudget O m P + P
    let C : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * radius)
    ∃ χ : (LayerSamplerAxis I n → ℝ) → ℝ,
      (∀ v, (∀ d, |v d| ≤ (radius : ℝ)) → χ v = 1) ∧
    ∃ z : ℕ, (z : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (c : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → ℂ)
        (f : (Finset (Fin 1) × LayerSamplerAxis I n → Fin z) → Finset (Fin 1) → (LayerSamplerAxis I n → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((2 * Fintype.card (LayerSamplerAxis I n) : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (NNReal.mk (Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12)) (Real.exp_nonneg _) + C) (f k s)) ∧
        (∀ k s v, (∃ d, 2 * (radius : ℝ) < |v d|) → f k s v = 0) ∧
        ∀ x : Finset (Fin 1) → LayerSamplerAxis I n → ℝ,
          ‖(∏ s, (χ (x s) : ℂ)) * (allocatedSlicedAveragedIdealDensity B U basis S hB lower width
              (oneCubeSiteRestriction grid x) : ℂ) - ∑ k, c k * ∏ s, f k s (x s)‖ ≤ ε := by
  intro Q C
  obtain ⟨χ, _, _, hχ, hone, hsupport, hLip⟩ :=
    exists_normalized_site_cutoff (D := LayerSamplerAxis I n) radius hradius
  have hχC : LipschitzWith C (fun v => (χ v : ℂ)) := by
    simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp hLip
  have hχ1 (s : Finset (Fin 1)) (v) : ‖(χ v : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ v).1] using (hχ v).2
  obtain ⟨z, hz, c, f, hc, hf, hLf, herr⟩ :=
    exists_allocatedSlicedIdeal_boolean_site_expansion B U basis S O hO hB lower width
      ha hδ hP haP hδP hprincipal hw hl (mul_pos (by norm_num) hradius) hε hHP hεP
  let g := bufferedSiteFactor (fun (_ : Finset (Fin 1)) (v : LayerSamplerAxis I n → ℝ) => v)
    (fun _ v => (χ v : ℂ)) f
  refine ⟨χ, hone, z, hz, c, g, hc, ?_, ?_, ?_, ?_⟩
  · exact bufferedSiteFactor_bound _ _ f hχ1 hf
  · intro k s
    have he := bufferedSiteFactor_lipschitz _ _ f
      (K := NNReal.mk (Real.exp (Fintype.card (LayerSamplerAxis I n) + 6 * Q + 12)) (Real.exp_nonneg _))
      (L := 1) (C := C) (fun _ => LipschitzWith.id) (fun _ => hχC) hLf hχ1 hf k s
    rw [mul_one] at he
    convert he using 1
    rfl
  · intro k s v hv
    have hzero : χ v = 0 := by
      by_contra hn
      obtain ⟨d, hd⟩ := hv
      exact (not_lt_of_ge (hsupport v hn d)) hd
    simp only [g, bufferedSiteFactor, hzero, Complex.ofReal_zero, zero_mul]
  · intro x
    apply bufferedSiteExpansion_error _ _ _ c f hε.le hχ1
      (fun _ v hv d => hsupport v (by exact_mod_cast hv) d) herr x

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActualHaarComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable {α : Type*} [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value) (rows : ∀ j, O j → Finset α)
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U b S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U b S (O := O))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "density" => allocatedLongProfileDensity B U b S x rows modulus residue

theorem allocatedLongReference_l1_comparison
    (f g : (output → ℝ) → ℝ) {Kf Kg : ℝ≥0} (Ro : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (Ro : ℝ) < ‖v‖ → g v = 0)
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hfb : ∀ v, |f v| ≤ Cf) (hgb : ∀ v, |g v| ≤ Cg)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    {mesh C : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C) :
    (∫ z, |density f z - density g z| ∂reference) ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (ε + (2 * (Ro : ℝ)) ^ Fintype.card realOutput *
          ((2 * (Ro : ℝ) + 2) ^ Fintype.card integerOutput * ((Kf : ℝ) + Kg) * mesh)) := by
  apply density_l1_le_of_complex_tests reference (density f) (density g)
    (allocatedLongProfileDensity_measurable B U b S x rows modulus residue f hf.continuous.measurable)
    (allocatedLongProfileDensity_measurable B U b S x rows modulus residue g hg.continuous.measurable)
    (allocatedLongProfileDensity_integrable B U b S x rows modulus residue f
      hf.continuous.measurable Ro.coe_nonneg hfs hC hCf hfb hm)
    (allocatedLongProfileDensity_integrable B U b S x rows modulus residue g
      hg.continuous.measurable Ro.coe_nonneg hgs hC hCg hgb hm)
  intro φ hφ hφb
  have h := allocatedLongReference_test_comparison B U b S x rows modulus residue
    f g Ro hf hg hfs hgs hCf hCg hfb hgb hfg he hmesh0 hmesh1 hmesh hC hm φ hφ hφb
  simpa only [allocatedLongProfileDensity, Complex.ofReal_div, div_mul_eq_mul_div] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))
local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U b S q}
local notation "realOutput" => UnselectedColumn (allocatedLongIntegerSelect B U b S (O := O))
local notation "reference" => allocatedLongJetReference B U b S O
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "test" => allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d

theorem allocatedCoveredProfile_test_comparison
    (f g : AllocatedLongJetRows B U b S O → ℝ)
    (hf : Integrable f reference) (hg : Integrable g reference)
    {ε : ℝ} (he : (∫ z, |f z - g z| ∂reference) ≤ ε)
    (F : AllocatedFrozenCoefficients B U b S × EuclideanJetLayers U O → ℂ)
    (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ 1) :
    ‖(∫ a₀, ∫ z, (f z : ℂ) * test F a₀ z ∂reference ∂frozenSource) -
      (∫ a₀, ∫ z, (g z : ℂ) * test F a₀ z ∂reference ∂frozenSource)‖ ≤ ε := by
  let : IsProbabilityMeasure frozenSource := allocatedFrozenCoefficientSource_probability B U b hR hσ S
  have h := retained_density_nested_test_error frozenSource reference f g hf hg
    (fun p => test F p.1 p.2)
    (allocatedCoveredFixedTest_measurable B U b S x u v₀ rows Q hb o bW d F hF)
    (fun p => allocatedCoveredFixedTest_norm_le B U b S x u v₀ rows Q hb o bW d F hFb p.1 p.2)
  exact h.trans (by simpa only [one_mul] using he)

theorem allocatedCoveredLongProfile_test_comparison
    (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f g : (output → ℝ) → ℝ) {Kf Kg : ℝ≥0} (Ro : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (Ro : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (Ro : ℝ) < ‖v‖ → g v = 0)
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hfb : ∀ v, |f v| ≤ Cf) (hgb : ∀ v, |g v| ≤ Cg)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    {mesh C : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hC : 1 ≤ C)
    (hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ∧
      allocatedIntegerKernelMask B U b S x rows j modulus (residue j) z ≤ C)
    (F : AllocatedFrozenCoefficients B U b S × EuclideanJetLayers U O → ℂ)
    (hF : Measurable F) (hFb : ∀ p, ‖F p‖ ≤ 1) :
    ‖(∫ a₀, ∫ z, (allocatedLongProfileDensity B U b S x rows modulus residue f z : ℂ) *
        test F a₀ z ∂reference ∂frozenSource) -
      (∫ a₀, ∫ z, (allocatedLongProfileDensity B U b S x rows modulus residue g z : ℂ) *
        test F a₀ z ∂reference ∂frozenSource)‖ ≤
      C ^ Fintype.card (LayerSamplerAxis I n) *
        (ε + (2 * (Ro : ℝ)) ^ Fintype.card realOutput *
          ((2 * (Ro : ℝ) + 2) ^ Fintype.card integerOutput * ((Kf : ℝ) + Kg) * mesh)) := by
  apply allocatedCoveredProfile_test_comparison B U b hR hσ S x u v₀ rows Q hb o bW d
    _ _
    (allocatedLongProfileDensity_integrable B U b S x rows modulus residue f
      hf.continuous.measurable Ro.coe_nonneg hfs hC hCf hfb hm)
    (allocatedLongProfileDensity_integrable B U b S x rows modulus residue g
      hg.continuous.measurable Ro.coe_nonneg hgs hC hCg hgb hm)
    _ F hF hFb
  exact allocatedLongReference_l1_comparison B U b S x rows modulus residue f g Ro
    hf hg hfs hgs hCf hCg hfb hgb hfg he hmesh0 hmesh1 hmesh hC hm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_long_actual_l1
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {M : ℕ} (_hM : 0 < M)
        (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
        {P : ℝ} (_hP : 0 ≤ P) (_hMP : (M : ℝ) ≤ Real.exp P)
        (_hRP : ∀ j, R j ≤ Real.exp P) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
        (modulus : ℕ)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
        {mesh C : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh) (_hC : 1 ≤ C)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let Q := {q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) //
        allocatedLongIntegerCoordinate B U basis S q}
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
      let Kp : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
        bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
          (NNReal.mk (Real.exp P) (Real.exp_pos P).le))
      let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
        (Real.exp P * (partitionedIdealRadius α m + 1)))
      let proxy := allocatedLongProfileDensity B U basis S x rows modulus residue
        (allocatedContinuousLongJetProxy B U basis S x u rows s hA)
      let target := allocatedLongProfileDensity B U basis S x rows modulus residue ideal
      Integrable proxy (allocatedLongJetReference B U basis S O) ∧
        Integrable target (allocatedLongJetReference B U basis S O) ∧
        (∫ z, |proxy z - target z| ∂allocatedLongJetReference B U basis S O) ≤
        C ^ Fintype.card (LayerSamplerAxis I n) *
          (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
            ((2 * (Ro : ℝ) + 2) ^ Fintype.card Q * ((Kp : ℝ) + Ki) * mesh)) := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_allocated_proxy_l1_comparison
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount modulus residue mesh C hmesh0 hmesh1 hmesh hC hm
  dsimp only
  have hσ1 : ∀ j, σ j ≤ 1 := fun j => (hσt j).trans ht1
  have hL1 := (hcompare U basis hR hσ hσt S x u rows hrows hcard block s hA).1
  have hp := allocatedContinuousLongJetProxy_output_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hip := physicalActiveProfileIdeal_probability (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hpp := allocatedContinuousLongJetProxy_probability B U basis hR hσ S x u rows s hA hσ1
  have hil := physicalActiveProfileIdeal_lipschitz (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRi a.1)
  let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
    (Real.exp P * (partitionedIdealRadius α m + 1)))
  have hRoP : Real.exp (allocatedJetSupportLog (G := G) B α O P) ≤ (Ro : ℝ) :=
    (le_max_left _ _).trans (Real.le_coe_toNNReal _)
  have hRoI : Real.exp P * (partitionedIdealRadius α m + 1) ≤ (Ro : ℝ) :=
    (le_max_right _ _).trans (Real.le_coe_toNNReal _)
  have hib := physicalActiveProfileIdeal_bound (G := G) (B := B) (G × Option α)
    hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
    (fun a => R a.1) (fun a => hR a.1) δ hδ
  have hps : ∀ v, (Ro : ℝ) < ‖v‖ →
      allocatedContinuousLongJetProxy B U basis S x u rows s hA v = 0 := fun v hv =>
    allocatedContinuousLongJetProxy_zero_off_ball B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 v (hRoP.trans_lt hv)
  have his : ∀ v, (Ro : ℝ) < ‖v‖ →
      physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ v = 0 := fun v hv =>
    physicalActiveProfileIdeal_zero_outside (G := G) (B := B) (G × Option α)
      hLayer (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
      (fun a => R a.1) (fun a => hR a.1) (fun a => Nat.succ_le_of_lt a.1.isLt) δ hδ hδ1
      ⟨Real.exp P, (Real.exp_pos P).le⟩ (fun a => hRP a.1) v (hRoI.trans_lt hv)
  have hpb : ∀ v, |allocatedContinuousLongJetProxy B U basis S x u rows s hA v| ≤
      (Real.exp (allocatedDensityLog (G := G) B α O P)) ^ Fintype.card (LayerSamplerAxis I n) := by
    intro v
    rw [abs_of_nonneg (hp.1 v).1]
    exact (hp.1 v).2
  have hpi := allocatedLongProfileDensity_integrable B U basis S x rows modulus residue
    _ hp.2.continuous.measurable Ro.coe_nonneg hps hC ((abs_nonneg _).trans (hpb 0)) hpb hm
  have hii := allocatedLongProfileDensity_integrable B U basis S x rows modulus residue
    _ hil.continuous.measurable Ro.coe_nonneg his hC ((abs_nonneg _).trans (hib 0)) hib hm
  refine ⟨hpi, hii, ?_⟩
  apply allocatedLongReference_l1_comparison B U basis S x rows modulus residue
    _ _ Ro hp.2 hil hps his ((abs_nonneg _).trans (hpb 0)) ((abs_nonneg _).trans (hib 0))
    hpb hib (hpp.2.1.sub hip.2.1) _ hmesh0 hmesh1 hmesh hC hm
  simpa only [abs_sub_comm] using hL1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedDiscreteIdeal_reference_l1
    (L step H M : Tuple → ℕ) (c : Tuple → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Tuple → Option (Fin 1) → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((M j : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun i => (u j i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (outputModulus : ℕ)
    (outputResidue : ∀ j, Matrix (Finset (Fin 1)) (AllocatedNonkernelCoefficient (G := G) B j)
      (ZMod outputModulus))
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      outputModulus (outputResidue j) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      outputModulus (outputResidue j) z ≤ Cmask) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let discrete := fun z =>
      (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun v => allocatedNormalizedLongJetDensity B U basis S x u (fun _ => id) s hA
          (principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
            (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)) z)
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    (∫ z, |allocatedLongProfileDensity B U basis S x (fun _ => id) outputModulus outputResidue ideal z -
      allocatedLongProfileDensity B U basis S x (fun _ => id) outputModulus outputResidue discrete z|
      ∂allocatedLongJetReference B U basis S jetRows) ≤
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (M j : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal discrete radius Ki select
  have hδhalf : 0 < δ / 2 := half_pos hδ
  have ht := slicedEndpointUniformScale_spec N O m ha hδhalf A.coe_nonneg hη
  have hσ1 (j) : σ j ≤ 1 := (le_abs_self _).trans ((hσsmall j).trans ht.2.1)
  have hg (a) (p) := progression_slice_endpoint_geometry (c ⟨a,p⟩)
    (hL _) (hstep _) (hH _) hδ (hsubset _) (hdense _)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 := (hg a p).2.2.1
  have hl (a) (p) : 0 ≤ lower a p := (hg a p).1
  have hwδ (a) (p) : δ / 2 ≤ width a p := (hg a p).2.1
  let weights := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights (Fin 1) (H j) (M j)
    (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))
  let F := fun (v : ∀ j, IntegerScalarCubeBox (Fin 1) (H j)) =>
    principalTupleFlatten (fun a : {a // ¬grid a} => B a.val) (fun a => degree a.val) (Fin 1)
      (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / L j)
  have hF (v) (hv : weights.weight v ≠ 0) : ‖F v‖ ≤ 1 := by
    apply (principalTupleFlatten_norm_apply_le _ _ _ _).trans
    apply progressionTuple_norm_le L step H c hH (fun j => hw j.1 j.2) v
    intro j
    exact scalarCubeResidueWeights_cube_support (Fin 1) (H j) (M j) (by have := hH j; omega)
      (modulus j) (residue j) (hm j) (hmM j) (hsize j) (v j)
      (FiniteProbabilityWeights.pi_weight_pos_component _ v
        (lt_of_le_of_ne (weights.nonneg v) (Ne.symm hv)) j)
  have hreg := allocatedFiniteLongJetDensity_regularity B U basis hR hσ S x (fun _ => id) s hA
    hMk hi hP hMkP hRP hRi hσi hcount u hσ1 weights F hF
  have hIb := allocatedSlicedPhysicalJetIdeal_uniform_bounds B U basis S hR hB lower width
    O hO ha hδhalf hP haP hδP hprincipal hwδ hl ⟨Real.exp P, Real.exp_nonneg _⟩ hRi
  have hIi := (allocatedSlicedPhysicalJetIdeal_probability B U basis S hR hB lower width
    ha hδhalf hprincipal hwδ hl).2.1
  have hIs (z : Jet → ℝ) (hz : radius < ‖z‖) : ideal z = 0 :=
    allocatedSlicedPhysicalJetIdeal_zero_off_ball B U basis S hR hB lower width hw
      ha hδhalf hprincipal hwδ hl ⟨Real.exp P, Real.exp_nonneg _⟩ hRP z ((le_max_left _ _).trans_lt hz)
  have hDs (z : Jet → ℝ) (hz : radius < ‖z‖) : discrete z = 0 :=
    hreg.2.2.1 z ((le_max_right _ _).trans_lt hz)
  have he := allocatedSlicedDiscreteIdeal_l1 B U basis hR hσ S x u s hA hMk hi hP hMkP
    hRP hRi hσi hcount L step H M c hL hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh N O hN hO hB hx hu ha hδone hη
    hprincipal A hTransition hσsmall
  exact allocatedLongReference_l1_comparison B U basis S x (fun _ => id) outputModulus outputResidue
    ideal discrete ⟨radius, (Real.exp_nonneg _).trans (le_max_right _ _)⟩ hIb.2 hreg.2.1 hIs hDs
    (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _)) (NNReal.coe_nonneg cap) hIb.1 hreg.1
    (hIi.sub hreg.2.2.2) he hmesh0 hmesh1 hscaleMesh hCmask hmask

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped ContDiff NNReal Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] [∀ j, Nonempty (O j)]

local notation "hLayer" => layerSamplerDegree I n

theorem exists_allocated_haar_ideal_comparison
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α)
        ((G × Option α) ⊕ (Σ d, SamplerCoefficientSlot G B hLayer d)) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T m 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
        {R : Fin m → ℝ} (hR : ∀ j, 0 < R j)
        {σ : Fin m → ℝ} (_hσ : ∀ j, 0 < σ j) (_hσt : ∀ j, σ j ≤ t)
        (S : LayerSamplerScale (G := G) B U basis R σ)
        (x : G → IntegerScalarCubeBox α S.value)
        (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
          (allocatedPrincipalSides B U basis S))
        (rows : ∀ j, O j → Finset α)
        (_hrows : ∀ j, Function.Injective (rows j))
        (_hcard : ∀ j o, (rows j o).card ≤ j.val + 1)
        (_block : ∀ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1 ↪ B a.val)
        (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
        {M : ℕ} (_hM : 0 < M)
        (_hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
        {P : ℝ} (_hP : 0 ≤ P) (_hMP : (M : ℝ) ≤ Real.exp P)
        (_hRP : ∀ j, R j ≤ Real.exp P) (_hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
        (_hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m, (Fintype.card
          (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
        (modulus : ℕ)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
        {mesh C : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh) (_hC : 1 ≤ C)
        (_hm : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ C),
      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let Q := {q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) //
        allocatedLongIntegerCoordinate B U basis S q}
      let select := allocatedLongIntegerSelect B U basis S (O := O)
      let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
      let Kp : ℝ≥0 := (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound *
        bound ^ Fintype.card (LayerSamplerAxis I n)
      let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
        R q.1.val.1)⁻¹‖₊ *
        (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
          (NNReal.mk (Real.exp P) (Real.exp_pos P).le))
      let Ro := Real.toNNReal (max (Real.exp (allocatedJetSupportLog (G := G) B α O P))
        (Real.exp P * (partitionedIdealRadius α m + 1)))
      let proxy := allocatedLongProfileDensity B U basis S x rows modulus residue
        (allocatedContinuousLongJetProxy B U basis S x u rows s hA)
      let target := allocatedLongProfileDensity B U basis S x rows modulus residue ideal
      ∀ (v₀ : PrincipalAxisTuples (α := α)
          (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) (allocatedPrincipalSides B U basis S))
        (Kcov : Fin m → Type*) [∀ j, Fintype (Kcov j)]
        [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
        (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (bW : ∀ j, Module.Basis (Kcov j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (d : ℕ) [NeZero d]
        (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
        [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
        (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
        (_hΩm : ∀ j t, MeasurableSet (Ω j t))
        (_hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)),
      let covered := fun f => allocatedCoveredProfileDensity B U basis hR _hσ S x u v₀ rows hb o bW d Ω f
      let law := Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
      Measurable (covered proxy) ∧ Measurable (covered target) ∧
        Integrable (covered proxy) law ∧ Integrable (covered target) law ∧
        (∫ y, |covered proxy y - covered target y| ∂law) ≤
        C ^ Fintype.card (LayerSamplerAxis I n) *
          (ε + (2 * (Ro : ℝ)) ^ Fintype.card (UnselectedColumn select) *
            ((2 * (Ro : ℝ) + 2) ^ Fintype.card Q * ((Kp : ℝ) + Ki) * mesh)) := by
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcompare⟩ := exists_allocated_long_actual_l1
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x u rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount modulus residue mesh C hmesh0 hmesh1 hmesh hC hm
  have hdata := hcompare U basis hR hσ hσt S x u rows hrows hcard block s hA
    hM hi hP hMP hRP hRi hσi hcount modulus residue hmesh0 hmesh1 hmesh hC hm
  have hp := allocatedContinuousLongJetProxy_output_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u (fun j => (hσt j).trans ht1)
  have hpm := allocatedLongProfileDensity_measurable B U basis S x rows modulus residue
    _ hp.2.continuous.measurable
  have him := allocatedLongProfileDensity_measurable B U basis S x rows modulus residue
    _ (physicalActiveProfileIdeal_measurable (G := G) (B := B) (G × Option α) hLayer
      (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
      (fun a => R a.1) (fun a => hR a.1) δ)
  dsimp only
  intro v₀ Kcov _ _ hb o bW d _ ν _ _ Ω hΩm hΩ
  refine ⟨allocatedCoveredProfileDensity_measurable B U basis hR hσ S x u v₀ rows hb o bW d Ω hΩm hΩ _ hpm,
    allocatedCoveredProfileDensity_measurable B U basis hR hσ S x u v₀ rows hb o bW d Ω hΩm hΩ _ him,
    allocatedCoveredProfileDensity_integrable B U basis hR hσ S x u v₀ rows hb o bW d Ω hΩm hΩ ν _ hpm hdata.1,
    allocatedCoveredProfileDensity_integrable B U basis hR hσ S x u v₀ rows hb o bW d Ω hΩm hΩ ν _ him hdata.2.1, ?_⟩
  exact (allocatedCoveredProfileDensity_l1 B U basis hR hσ S x u v₀ rows hb o bW d Ω hΩm hΩ ν
    _ _ hpm him hdata.1 hdata.2.1).trans hdata.2.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedResidueCoefficientL1
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedLongJet_residue_coefficient_l1 {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (u : PrincipalAxisTuples (α := α) grid sides)
    (p : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hr : ∀ v, p.weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j)
 :
    let C := Real.exp (allocatedDensityLog (G := G) B α O P)
    let CM : ℝ := layerKernelIndexBound m M
    let T := Real.exp (allocatedJetSupportLog (G := G) B α O P)
    let normalized := fun v => principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v
    let proxy := fun z => p.mean (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA (normalized v) z)
    Integrable (allocatedLongProfileDensity B U basis S x rows modulus residue proxy)
      (allocatedLongJetReference B U basis S O) ∧
    (∫ z, |p.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
        allocatedLongProfileDensity B U basis S x rows modulus residue proxy z|
      ∂allocatedLongJetReference B U basis S O) ≤
      (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (Fintype.card {a // ¬grid a} * ε * (1 + CM * C + ε)^Fintype.card {a // ¬grid a}) := by
  intro C CM T normalized proxy
  have hid (v) (z : AllocatedLongJetRows B U basis S O) :
      allocatedNormalizedLongJetDensity B U basis S x u rows s hA
        (normalized v) (allocatedLongJetRealCoordinates B U basis S z) =
      ∏ a, allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a (z a) := by
    exact Finset.prod_congr rfl (fun a _ =>
      (allocatedLongJetTarget_normalized B U basis S x u rows s hA (normalized v) z a).symm)
  have he (z) := allocatedLongJet_residue_coefficient_comparison B U basis hR hσ S x rows
    hM selection hx hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hlarge
    modulus hperiod s hA hi u p residue hr z
  change ∀ z, |_ - _ * p.mean (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
    (normalized v) (allocatedLongJetRealCoordinates B U basis S z))| ≤
      Fintype.card {a // ¬grid a} * ε * (1 + CM * C + ε)^Fintype.card {a // ¬grid a} at he
  simp_rw [hid] at he
  have hε0 : 0 ≤ Fintype.card {a // ¬grid a} * ε *
      (1 + CM * C + ε)^Fintype.card {a // ¬grid a} := by
    dsimp [CM,C]
    positivity
  have hh := allocatedFiniteLongJet_l1_comparison B U basis hR hσ S x u rows s hA
    hM hi hP hMP hRP hRi hσi hcount hσ1 p modulus residue hε0 he
  have hprofile : allocatedLongProfileDensity B U basis S x rows modulus residue proxy =
      fun z => (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        p.mean (fun v => ∏ a, allocatedLongJetTarget B U basis S x u rows s hA (normalized v) a (z a)) /
        (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) := by
    funext z
    dsimp only [allocatedLongProfileDensity, proxy]
    simp_rw [hid]
  rw [hprofile]
  exact hh

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedOriginalLongComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => layerSamplerDegree I n (Subtype.val a))
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides
local notation "tupleIndex" => PrincipalTupleIndex activeB activeDegree
local notation "positiveLengths" => (fun j : tupleIndex => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

theorem allocatedSlicedLongJet_coefficient_l1 {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (u : PrincipalAxisTuples (α := α) grid sides)
    (H step : tupleIndex → ℕ) (c : tupleIndex → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (lengths j : ℤ))
    (hm : 0 < modulus) (r : tupleIndex → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize).weight v₀ ≠ 0) :
    let C := Real.exp (allocatedDensityLog (G := G) B α O P)
    let CM : ℝ := layerKernelIndexBound m M
    let T := Real.exp (allocatedJetSupportLog (G := G) B α O P)
    let law := containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize
    let residue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    let proxy := fun z => (principalResidueWeights activeB activeDegree H hH modulus hm r hsize).mean
      (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
        (principalTupleFlatten activeB activeDegree α
          (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / lengths j)) z)
    Integrable (allocatedLongProfileDensity B U basis S x rows modulus residue proxy)
      (allocatedLongJetReference B U basis S O) ∧
    (∫ z, |law.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
        allocatedLongProfileDensity B U basis S x rows modulus residue proxy z|
      ∂allocatedLongJetReference B U basis S O) ≤
      (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (Fintype.card {a // ¬grid a} * ε * (1 + CM * C + ε)^Fintype.card {a // ¬grid a}) := by
  intro C CM T law residue proxy
  have hr (v) (hv : law.weight v ≠ 0) (j : Fin m) :
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j := by
    exact containedProgressionResidueLaw_matrix activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize (allocatedNonkernelExponent B j)
      (partitionedPrincipalInput grid (fun g a => (g,a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (rows j) v v₀ hv hv₀
  have he := allocatedLongJet_residue_coefficient_l1 B U basis hR hσ S x rows
    hM selection hx hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hlarge
    modulus hperiod s hA hi u law residue hr
  have hp : (fun z => law.mean (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
      (principalTupleNormalized lengths v) z)) = proxy := by
    funext z
    exact containedProgressionResidueLaw_mean activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize (fun y => allocatedNormalizedLongJetDensity B U basis S x u rows s hA y z)
  dsimp only at he
  rw [hp] at he
  exact he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => layerSamplerDegree I n (Subtype.val a))
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides
local notation "tupleIndex" => PrincipalTupleIndex activeB activeDegree
local notation "positiveLengths" => (fun j : tupleIndex => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

theorem allocatedSlicedLongJet_ideal_transfer {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (u : PrincipalAxisTuples (α := α) grid sides)
    (H step : tupleIndex → ℕ) (c : tupleIndex → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (lengths j : ℤ))
    (hm : 0 < modulus) (r : tupleIndex → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α + 1) * modulus ≤ H j)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize).weight v₀ ≠ 0)
    (g : AllocatedLongJetRows B U basis S O → ℝ)
    (hg : Integrable g (allocatedLongJetReference B U basis S O)) {Eref : ℝ} :
    let C := Real.exp (allocatedDensityLog (G := G) B α O P)
    let CM : ℝ := layerKernelIndexBound m M
    let T := Real.exp (allocatedJetSupportLog (G := G) B α O P)
    let law := containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset modulus hm r hsize
    let residue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v₀) modulus
    let proxy := fun z => (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α
      (H j) modulus (hH j) (fun _ => modulus) (r j) (fun _ => hm) (fun _ => le_rfl) (hsize j))).mean
      (fun v => allocatedNormalizedLongJetDensity B U basis S x u rows s hA
        (principalTupleFlatten activeB activeDegree α
          (fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (v j i : ℝ)) / lengths j)) z)
    (∫ z, |g z - allocatedLongProfileDensity B U basis S x rows modulus residue proxy z|
      ∂allocatedLongJetReference B U basis S O) ≤ Eref →
    (∫ z, |law.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) - g z|
      ∂allocatedLongJetReference B U basis S O) ≤
      (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        (Fintype.card {a // ¬grid a} * ε * (1 + CM * C + ε)^Fintype.card {a // ¬grid a}) + Eref := by
  intro C CM T law residue proxy href
  have hcoef := allocatedSlicedLongJet_coefficient_l1 B U basis hR hσ S x rows
    hM selection hx hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hlarge
    modulus hperiod s hA hi u H step c hH hsubset hm r hsize v₀ hv₀
  have hfi : Integrable (fun z => law.mean
      (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z))
      (allocatedLongJetReference B U basis S O) :=
    law.mean_integrable _ _ (fun v =>
      (allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).2.1)
  exact density_l1_triangle_bound_reverse (allocatedLongJetReference B U basis S O)
    _ _ _ hfi hcoef.1 hg hcoef.2 href

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U (fun _ : Fin m => Finset (Fin 1)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
local notation "root" v => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v)
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" weights:max => (∫ p, FiniteProbabilityWeights.complexMean weights (fun v =>
  F (Prod.fst ((allocatedCoefficientSplit B U basis S) (Prod.fst p)),
    euclideanCoefficientJetMap U (root v) (dirs v) (fun _ => id)
      (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
  ∂(Measure.prod source (PMF.toMeasure deck)))

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedOriginalCovered_ideal_comparison
    (step H : Tuple → ℕ) (c : Tuple → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : ℕ) (hm : 0 < modulus) (residue : Tuple → Option (Fin 1) → ZMod modulus)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun i => (u j i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j => by have := hH j; omega) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask)
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let law := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j => by have := hH j; omega) hsubset modulus hm residue hsize
    let outputResidue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    ‖actual law - ∫ a₀, ∫ z,
      (allocatedLongProfileDensity B U basis S x (fun _ => id) modulus outputResidue ideal z : ℂ) *
        allocatedCoveredFixedTest B U basis S x u v₀ (fun _ => id) Q hb o bW d F a₀ z
      ∂reference ∂frozenSource‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  have hHpos (j) : 0 < H j := by have := hH j; omega
  have hrows (j : Fin m) (t : Finset (Fin 1)) : t.card ≤ j.val + 1 :=
    (Finset.card_le_univ t).trans (by simp)
  have href := allocatedSlicedDiscreteIdeal_reference_l1 B U basis hR hσ S x u s hA hMk hi hP hMkP
    hRP hRi hσi hcount L step H (fun _ => modulus) c positiveLengths hstep hH hδ hsubset hdense
    (fun _ _ => modulus) residue (fun _ _ => hm) (fun _ _ => le_rfl) hsize hsmall hε hmesh
    N O hN hO hB hx hu ha hδone hη hprincipal A hTransition hσsmall haP hδP
    modulus outputResidue hmesh0 hmesh1 hscaleMesh hCmask hmask
  have hg (a) (p) := progression_slice_endpoint_geometry (c ⟨a,p⟩)
    (positiveLengths _) (hstep _) (hH _) hδ (hsubset _) (hdense _)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 := (hg a p).2.2.1
  have hl (a) (p) : 0 ≤ lower a p := (hg a p).1
  have hwδ (a) (p) : δ / 2 ≤ width a p := (hg a p).2.1
  have hIi := allocatedSlicedLongProfile_integrable B U basis S x hR hB lower width O hO hw
    ha (half_pos hδ) hP haP hδP hprincipal hwδ hl hRP hRi modulus outputResidue hCmask hmask
  have hlong := allocatedSlicedLongJet_ideal_transfer B U basis hR hσ S x (fun _ => id)
    hMk selection hgood (by simp) (fun _ => Function.injective_id) hrows hσ1
    hP he hεcoef hMkP hRP hRi hσi hcount hεe hlarge modulus hperiod s hA hi u
    H step c hHpos hsubset hm residue hsize v₀ hv₀ _ hIi href

  exact allocatedSlicedPhysicalCovered_test_comparison_of_l1 B U basis hR hσ S x u v₀
    (fun _ => id) Q hb o bW d s hA hσ1 modulus hperiod F H step c hHpos hsubset
    hm residue hsize hv₀ _ hIi hlong hF hFbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
variable (u : PrincipalAxisTuples (α := Fin 1) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (s : ∀ j : Fin m, Finset (Fin 1) ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) id).submatrix id (s j)).det ≠ 0)
variable {Mk : ℕ} (hMk : 0 < Mk)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound (O := Finset (Fin 1))
  S.positive x (j.val + 1) id (s j) (hA j) (1 / (Mk : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMkP : (Mk : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "bound" => NNReal.mk
  (Real.exp (allocatedDensityLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) (Real.exp_nonneg _)
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap

local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

include hR hσ hMk hi hP hMkP hRP hRi hσi hcount in
theorem allocatedSlicedOriginalLongJet_ideal_l1
    (step H : Tuple → ℕ) (c : Tuple → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : ℕ) (hm : 0 < modulus) (residue : Tuple → Option (Fin 1) → ZMod modulus)
    (hsize : ∀ j, (Fintype.card (Fin 1) + 1) * modulus ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant (Fin 1) * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain (Fin 1)))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (N O : ℕ) (hN : Fintype.card Endpoint ≤ N) (hO : Fintype.card Row ≤ O)
    (hB : ∀ a : {a // ¬grid a}, 4 ≤ Fintype.card (B a.val))
    (hx : ∀ g, IntegerScalarCube S.value (fun i => (x g i : ℤ)))
    (hu : ∀ j, IntegerScalarCube (principalAxisLength grid (allocatedPrincipalSides B U basis S) j)
      (fun i => (u j i : ℤ)))
    {a η : ℝ} (ha : 0 < a) (hδone : δ ≤ 1) (hη : 0 < η)
    (hprincipal : ∀ j : {a // ¬grid a}, a ≤ unitProfilePrincipalSize (B := B) j.val)
    (A : ℝ≥0) (hTransition : LipschitzWith A Real.smoothTransition)
    (hσsmall : ∀ j, |σ j| ≤ slicedPolynomialScale N O N m m 1 1 a (δ / 2) A η)
    (haP : a⁻¹ ≤ Real.exp P) (hδP : (δ / 2)⁻¹ ≤ Real.exp P)
    (selection : Fin 1 ↪ G)
    (hgood : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (hσ1 : ∀ j, σ j ≤ 1)
    {e εcoef : ℝ} (he : 0 ≤ e) (hεcoef : 0 < εcoef) (hεe : εcoef⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B (Fin 1) jetRows P e) ≤ S.value)
    (hperiod : ∀ j : Fin m, integerScalarLattice (Finset (Fin 1)) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) id).mulVecLin.range)
    (v₀ : PrincipalAxisTuples (α := Fin 1) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j => by have := hH j; omega) hsubset modulus hm residue hsize).weight v₀ ≠ 0)
    {mesh Cmask : ℝ} (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1)
    (hscaleMesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
    (hCmask : 1 ≤ Cmask)
    (hmask : ∀ j z, 0 ≤ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ∧ allocatedIntegerKernelMask B U basis S x (fun _ => id) j
      modulus
      (integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus) z ≤ Cmask) :
    let lower := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) => (c ⟨a,p⟩ : ℝ) / L ⟨a,p⟩
    let width := fun (a : {a // ¬grid a}) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a,p⟩ : ℝ) * ((H ⟨a,p⟩ : ℝ) - 1) / L ⟨a,p⟩
    let ideal := allocatedSlicedPhysicalJetIdeal B U basis S hR hB lower width
    let law := containedProgressionResidueLaw activeB activeDegree L H step c positiveLengths
      (fun j => by have := hH j; omega) hsubset modulus hm residue hsize
    let outputResidue := fun j => integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u (fun _ => id) j v₀) modulus
    let radius := max (4 * Real.exp P) (Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P))
    let Ki : ℝ≥0 := (‖(∏ o : Output, R o.1.2.val.1)⁻¹‖₊ *
      (NNReal.mk (Real.exp (slicedJointDensityLogBudget O m P)) (Real.exp_nonneg _) *
        NNReal.mk (Real.exp P) (Real.exp_nonneg _))) * 2
    let select := allocatedLongIntegerSelect B U basis S (O := jetRows)
    (∫ z, |law.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v (fun _ => id) s hA hσ1 z) -
      allocatedLongProfileDensity B U basis S x (fun _ => id) modulus outputResidue ideal z|
      ∂allocatedLongJetReference B U basis S jetRows) ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) jetRows P) + 1)^
        Fintype.card (Σ _ : LayerSamplerAxis I n, Finset (Fin 1)) *
        (Fintype.card {a // ¬grid a} * εcoef *
          (1 + (layerKernelIndexBound m Mk : ℝ) * (bound : ℝ) + εcoef)^Fintype.card {a // ¬grid a}) +
      Cmask ^ Fintype.card (LayerSamplerAxis I n) *
        (η +
      ((2 * (cap : ℝ) * scalarCubeGridBoundaryConstant (Fin 1) / volume.real (scalarCubeDomain (Fin 1)) +
        (lip : ℝ) * 2) * ∑ j, (modulus : ℝ) / H j + (lip : ℝ) * ε) *
        (2 * Real.exp (allocatedJetSupportLog (G := G) B (Fin 1) (fun _ => Finset (Fin 1)) P)) ^ Fintype.card Jet + (2 * radius) ^ Fintype.card (UnselectedColumn select) *
          ((2 * radius + 2) ^ Fintype.card {o : Jet // allocatedLongIntegerCoordinate B U basis S (O := jetRows) o} *
            ((Ki : ℝ) + lip) * mesh)) := by
  intro lower width ideal law outputResidue radius Ki select
  have hHpos (j) : 0 < H j := by have := hH j; omega
  have hrows (j : Fin m) (t : Finset (Fin 1)) : t.card ≤ j.val + 1 :=
    (Finset.card_le_univ t).trans (by simp)
  have href := allocatedSlicedDiscreteIdeal_reference_l1 B U basis hR hσ S x u s hA hMk hi hP hMkP
    hRP hRi hσi hcount L step H (fun _ => modulus) c positiveLengths hstep hH hδ hsubset hdense
    (fun _ _ => modulus) residue (fun _ _ => hm) (fun _ _ => le_rfl) hsize hsmall hε hmesh
    N O hN hO hB hx hu ha hδone hη hprincipal A hTransition hσsmall haP hδP
    modulus outputResidue hmesh0 hmesh1 hscaleMesh hCmask hmask
  have hg (a) (p) := progression_slice_endpoint_geometry (c ⟨a,p⟩)
    (positiveLengths _) (hstep _) (hH _) hδ (hsubset _) (hdense _)
  have hw (a) (p) : |lower a p| + |width a p| ≤ 1 := (hg a p).2.2.1
  have hl (a) (p) : 0 ≤ lower a p := (hg a p).1
  have hwδ (a) (p) : δ / 2 ≤ width a p := (hg a p).2.1
  have hIi := allocatedSlicedLongProfile_integrable B U basis S x hR hB lower width O hO hw
    ha (half_pos hδ) hP haP hδP hprincipal hwδ hl hRP hRi modulus outputResidue hCmask hmask
  exact allocatedSlicedLongJet_ideal_transfer B U basis hR hσ S x (fun _ => id)
    hMk selection hgood (by simp) (fun _ => Function.injective_id) hrows hσ1
    hP he hεcoef hMkP hRP hRi hσi hcount hεe hlarge modulus hperiod s hA hi u
    H step c hHpos hsubset hm residue hsize v₀ hv₀ _ hIi href

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedSlicedCoveredExpectation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (x : G → IntegerScalarCubeBox (Fin 1) S.value)
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "Jet" => (Σ _a : {a // ¬grid a}, Finset (Fin 1))
local notation "Endpoint" => OneCubeActiveEndpoint (B := B) degree grid
local notation "Row" => OneCubeActiveRow grid

local notation "Output" => (Σ _e : Row, Unit)
local notation "jetRows" => (fun _ : Fin m => Finset (Fin 1))

local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U (fun _ : Fin m => Finset (Fin 1)) → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option (Fin 1) → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := Fin 1) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "embed" => (fun j : Tuple => (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j) : PrincipalTupleIndex B (layerSamplerDegree I n)))
local notation "H" => (fun j : Tuple => H₀ (embed j))
local notation "step" => (fun j : Tuple => step₀ (embed j))
local notation "c" => (fun j : Tuple => c₀ (embed j))
local notation "hsubset" => (fun j : Tuple => hsubset₀ (embed j))
local notation "residue" => (fun j : Tuple => r₀ (embed j))
local notation "GridTuples" => PrincipalAxisTuples (α := Fin 1) grid (allocatedPrincipalSides B U basis S)
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell grid
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => (∫ p, FiniteProbabilityWeights.complexMean wholeLaw (fun y =>
  F (Prod.fst ((allocatedCoefficientSplit B U basis S) (Prod.fst p)),
    euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) (fun _ => id)
      (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
  ∂(Measure.prod source (PMF.toMeasure deck)))

noncomputable def allocatedSlicedCoveredExpectation : ℂ := actual

omit [DecidableEq G] [∀ a, DecidableEq (B a)] in
theorem allocatedSlicedCoveredIntegrand_integrable
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin 1) (allocatedPrincipalSides B U basis S))
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    Integrable (fun p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
      CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d =>
      F (((allocatedCoefficientSplit B U basis S) p.1).1,
        euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) (fun _ => id)
          (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
      ((source).prod (deck).toMeasure) := by
  let : IsProbabilityMeasure source := allocatedCoefficientSource_probability B U basis hR hσ S
  apply Integrable.of_bound (C := 1)
  · exact (hF.comp
      ((((allocatedCoefficientSplit B U basis S).measurable.comp measurable_fst).fst).prodMk
        (canonicalCoefficientDeckSample_jet_measurable U o (wholeRoot y) (wholeDirs y)
          (fun _ => id) basis hb bW d))).aestronglyMeasurable
  · exact ae_of_all _ (fun _ => hFbound _)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedScaleCollisionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem collision_error_of_exp_size_with_cap {F P C q ρ δ N : ℝ}
    (hC0 : 0 ≤ C) (hq0 : 0 ≤ q) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hC : C ≤ Real.exp (P*(P+5))) (hq : q ≤ Real.exp P)
    (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P)) (hδP : δ⁻¹ ≤ Real.exp P)
    (hN : Real.exp (F + 2*P*(P+5) + spatialSamplingBudget P + 2*P + 4) ≤ N) :
    2*Real.exp F*(C^2*(2*q/(ρ*N))) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hmain : (4*Real.exp F*C^2*q*(1/ρ))/δ ≤ N := by
    calc
      _ = 4*Real.exp F*C^2*q*(1/ρ)*δ⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp 4*Real.exp F*(Real.exp (P*(P+5)))^2*Real.exp P*
          Real.exp (spatialSamplingBudget P)*Real.exp P := by gcongr
      _ = Real.exp (F + 2*P*(P+5) + spatialSamplingBudget P + 2*P + 4) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1
        norm_num
        ring
      _ ≤ N := hN
  have hnum := (div_le_iff₀ hδ).mp hmain
  calc
    _ = (4*Real.exp F*C^2*q*(1/ρ))/N := by ring
    _ ≤ δ := (div_le_iff₀ hN0).mpr (by simpa only [mul_comm N δ] using hnum)

noncomputable def allocatedFixedScaleCollisionLog (m : ℕ) (P : ℝ) : ℝ :=
  VectorPolynomial.allocatedFourierLogBudget m P + 2*P*(P+5) +
    spatialSamplingBudget P + 2*P + 4

theorem exists_allocatedFixedScaleCollisionLog_bound (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P → allocatedFixedScaleCollisionLog m P ≤ (P+A)^A := by
  obtain ⟨b, _, hb⟩ := VectorPolynomial.exists_allocatedFourierLogBudget_bound m
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C b)^b +
    2*Polynomial.X*(Polynomial.X+5) + (4*Polynomial.X+128) + 2*Polynomial.X + 4
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget q
  refine ⟨A, hA, ?_⟩
  intro P hP
  have hpoly : (P+b)^b + 2*P*(P+5) + spatialSamplingBudget P + 2*P + 4 ≤ (P+A)^A := by
    simpa [q, spatialSamplingBudget, Polynomial.eval₂_pow] using hbound P hP
  apply le_trans _ hpoly
  unfold allocatedFixedScaleCollisionLog
  gcongr
  exact hb P hP

namespace BooleanCubeKernel

open scoped BigOperators Classical

theorem selectedJointFiniteLaw_collision_small_with_cap {K X S : Type*}
    [Fintype K] [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    (A : Finset (X → ℤ)) (hA : A.Nonempty)
    (site : S → K → ℤ) (hsite : Function.Injective site) (i : X)
    {F P δ : ℝ} (hP : 0 ≤ P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hK : (Fintype.card K : ℝ) ≤ P) (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i) (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (T : Finset (ColumnResiduePattern (Option K) X modulus)) (hT : T.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (F + 2*P*(P+5) + spatialSamplingBudget P + 2*P + 4) ≤ N)
    (hwidth : ∀ k, ρ*N ≤ W (some k,i))
    (D : (X → ℤ) → (Option K × X → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T W D)
    (hlower : 1/2 ≤ selectedJointDensityMass A modulus T W D)
    (hcap : ∀ a z, D a z ≤ Real.exp F) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).mean
      (fun z => noninjectivityIndicator (fun s => jointIntegerPhysicalSite (site s) (z.1.val,z.2.val))) ≤ δ := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hcollision := selectedJointFiniteLaw_noninjectivity_le A hA site hsite i
    modulus hmodulus T hT W hW hZ hscale (mul_pos hρ hN0) hwidth D hD0 hD hlower
    (Real.exp_pos _).le hcap
  exact hcollision.trans (collision_error_of_exp_size_with_cap (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hρ hδ (integerSites_card_le_exp site hsite hP hK hbound)
    hmodP hρP hδP hN)

end BooleanCubeKernel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNarrowJointCollision
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)

local notation "K" => LayerSamplerVariables G I n B

include hC hV hσ1 hCinv hchart hsmall in

theorem allocatedFixedScaleJoint_collision_small
    {X Tsite : Type*} [Fintype X] [DecidableEq X] [Fintype Tsite] [DecidableEq Tsite]
    (point : (X → ℤ) → (Option K × X → ℤ) → CoefficientTorus («K» := K) U)
    {P δ : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent K (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hSP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
    (site : Tsite → K → ℤ) (hsite : Function.Injective site) (i : X)
    (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (cells : Finset (ColumnResiduePattern (Option K) X modulus)) (hcells : cells.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (allocatedFixedScaleCollisionLog m P) ≤ N)
    (hwidth : ∀ k, ρ*N ≤ W (some k,i)) :
    let D := fun a z => allocatedCoefficientDensity B U b hb o hR hσ S (point a z)
    ∀ (hD0 : ∀ a z, 0 ≤ D a z)
      (hD : 0 < selectedJointDensityMass bases modulus cells W D),
    1/2 ≤ selectedJointDensityMass bases modulus cells W D →
    (selectedJointFiniteLaw bases hbases modulus cells W hW hZ D hD0 hD).mean
      (fun z => noninjectivityIndicator
        (fun t => jointIntegerPhysicalSite (site t) (z.1.val,z.2.val))) ≤ δ := by
  intro D hD0 hD hlower
  apply selectedJointFiniteLaw_collision_small_with_cap bases hbases site hsite i hP hδ hδP
    hK hbound modulus hmodulus hmodP cells hcells W hW hZ hscale hρ hρP
    hN hwidth D hD0 hD hlower
  intro a z
  exact allocatedCoefficientDensity_fixedScale_le_exp B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall hP hm hK hRP hσP hcount hI hn hJ hAP hSP hCP hVP _

include hC hV hσ1 hCinv hchart hsmall in

theorem allocatedCenteredJointDensity_collision_small
    {X Tsite : Type*} [Fintype X] [DecidableEq X] [Fintype Tsite] [DecidableEq Tsite]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    (center : CoefficientTorus («K» := K) U)
    {P δ : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent K (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hSP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
    (site : Tsite → K → ℤ) (hsite : Function.Injective site) (i : X)
    (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P)
    (modulus : X → ℕ) (hmodulus : ∀ i, 0 < modulus i)
    (hmodP : (modulus i : ℝ) ≤ Real.exp P)
    (cells : Finset (ColumnResiduePattern (Option K) X modulus)) (hcells : cells.Nonempty)
    (W : Option K × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells W z)
    (hscale : ∀ z, 8*(probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth modulus W z)
    {ρ N : ℝ} (hρ : 0 < ρ) (hρP : 1/ρ ≤ Real.exp (spatialSamplingBudget P))
    (hN : Real.exp (allocatedFixedScaleCollisionLog m P) ≤ N)
    (hwidth : ∀ k, ρ*N ≤ W (some k,i)) :
    let D := allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center
    ∀ (hD0 : ∀ a z, 0 ≤ D a z)
      (hD : 0 < selectedJointDensityMass bases modulus cells W D),
    1/2 ≤ selectedJointDensityMass bases modulus cells W D →
    (selectedJointFiniteLaw bases hbases modulus cells W hW hZ D hD0 hD).mean
      (fun z => noninjectivityIndicator
        (fun t => jointIntegerPhysicalSite (site t) (z.1.val,z.2.val))) ≤ δ := by
  exact allocatedFixedScaleJoint_collision_small B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall
    (fun a z => coefficientConstantCenter U center +
      affineSampleCoefficientTorus U poly hmem
        (fun k i => (jointIntegerFrame (a, z) k i : ℝ)))
    hP hm hK hRP hσP hcount hI hn hJ hAP hSP hCP hVP bases hbases site hsite i
    hδ hδP hbound modulus hmodulus hmodP cells hcells W hW hZ hscale hρ hρP hN hwidth

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_joint_collision (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G Sites : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype G] [Fintype Sites] [DecidableEq Sites]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    {P δ : ℝ} (_hP : 0 ≤ P) (_hm : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (_hSP : (S.value : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
    (site : Sites → LayerSamplerVariables G I n B → ℤ) (_hsite : Function.Injective site)
    (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P)
    {W τ ξ : ℝ} (_hW : 0 ≤ W) (_hWP : W ≤ Real.exp P)
    (_hroot : ∀ q, (∑ k, |(site q k : ℝ)|) ≤ W)
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N stride : X → ℕ) (_hs : ∀ i, 0 < stride i) (_hsP : ∀ i, (stride i : ℝ) ≤ Real.exp P)
    (_hsize : ∀ i, Real.exp ((P + A)^A) ≤ (N i : ℝ))
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (_hcells : cells.Nonempty) (bases : Finset (X → ℤ)) (hbases : bases.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    ∀ (hwidths : ∀ z, 0 < widths z)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
      (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U),
    let density := allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center
    ∀ (hD : 0 < selectedJointDensityMass bases stride cells widths density),
    1/2 ≤ selectedJointDensityMass bases stride cells widths density →
    (selectedJointFiniteLaw bases hbases stride cells widths hwidths hmass density
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center) hD).mean
      (fun z => noninjectivityIndicator
        (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val))) ≤ δ := by
  obtain ⟨A₁, _, hcollisionBudget⟩ := exists_allocatedFixedScaleCollisionLog_bound m
  obtain ⟨A, hA, hbudget⟩ := exists_narrow_sampler_threshold 0 A₁
  refine ⟨A, hA, ?_⟩
  intro X G Sites _ _ _ _ _ _ I _ n B _ J _ U b hb o R σ hR hσ S _
    C V hC hV hσ1 Cinv hCinv hchart hsmall P δ hP hm hK hRP hσP hcount hI hn hJ
    hAP hSP hCP hVP poly hmem site hsite hδ hδP W τ ξ hW hWP hroot
    hτ hτP hξ hξ1 hξP N stride hs hsP hsize cells hcells bases hbases
    widths hwidths hmass center density hD hlower
  let P' := spatialSamplingBudget (2*P)
  have hPP' : P ≤ P' := by dsimp [P', spatialSamplingBudget]; linarith
  have hP' : 0 ≤ P' := hP.trans hPP'
  have hexp := Real.exp_le_exp.mpr hPP'
  obtain ⟨_, hcut, hlargeLog⟩ := hbudget P hP
  have hlarge i : Real.exp (10*P+128) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hlargeLog).trans (hsize i)
  have hN i : 0 < N i := by exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  obtain ⟨hρ, hρP, hwidth⟩ := narrow_sampler_width_bounds (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    hP hW hWP hτ hτP hξ hξ1 hξP N hN
  have hscale := narrow_sampler_residue_scale (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n))
    hP hW hWP hτ hτP hξ hξ1 hξP N stride hs hsP hAP hlarge
  let i : X := Classical.choice inferInstance
  apply allocatedFixedScaleJoint_collision_small B U b hb o hR hσ S C V hC hV hσ1
    Cinv hCinv hchart hsmall
    (fun a z => coefficientConstantCenter U center + affineSampleCoefficientTorus U poly hmem
      (fun k v => (jointIntegerFrame (a,z) k v : ℝ)))
    hP' (hm.trans hPP') (hK.trans hPP')
    (fun j => (hRP j).trans hexp) (fun j => (hσP j).trans hexp)
    (fun j => (hcount j).trans hPP') (fun j => (hI j).trans hPP')
    (fun j => (hn j).trans hPP') (fun j => (hJ j).trans hPP')
    (hAP.trans hexp) (hSP.trans hexp) (fun j => (hCP j).trans hexp) (fun j => (hVP j).trans hexp)
    bases hbases site hsite i hδ (hδP.trans hexp)
    (fun q k => ((Finset.single_le_sum (fun j _ => abs_nonneg (site q j : ℝ))
      (Finset.mem_univ k)).trans (hroot q)).trans (hWP.trans hexp))
    stride hs ((hsP i).trans hexp) cells hcells widths hwidths hmass hscale hρ
    (hρP.trans (Real.exp_le_exp.mpr (le_spatialSamplingBudget hP')))
    ((Real.exp_le_exp.mpr (hcollisionBudget P' hP')).trans
      ((Real.exp_le_exp.mpr hcut).trans (hsize i)))
    (fun k => hwidth (some k,i))
    (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center) hD hlower

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFixedScaleProductiveNarrowSampler
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

def AllocatedFixedScaleProductiveStatement (m A : ℕ) : Prop :=
    ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hLP : (S.value : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : X → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {W τ ξ : ℝ} (_hW : 0 ≤ W) (_hWP : W ≤ Real.exp P)
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P) (_hτhalf : τ ≤ 1 / 2)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    ∃ (_hN : ∀ i, 0 < N i) (hwidths : ∀ z, 0 < widths z)
      (hmargin : ∀ i, 2 * spatialTrimMargin τ N i < N i)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (hD : ∀ center, 0 < selectedJointDensityMass bases stride T widths (density center)),
    let law := fun center => selectedJointFiniteLaw bases
      (trimmedIntegerBox_nonempty N _ hmargin) stride T widths hwidths hmass
      (density center) (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
      (hD center)
    (∀ center,
      let Z := selectedJointDensityMass bases stride T widths (density center)
      |Z - 1| ≤ Real.exp (-P) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ Z⁻¹ ≤ 2) ∧
    ∀ {Sites : Type*} [Fintype Sites] [DecidableEq Sites] [Nonempty Sites]
      (site : Sites → LayerSamplerVariables G I n B → ℤ),
      Function.Injective site → (∀ q, (∑ k, |(site q k : ℝ)|) ≤ W) →
    ∀ (test : (X → ℝ) → ℝ), (∀ x, |test x| ≤ 1) →
    ∀ gain : ℝ, 0 < gain → Real.exp (-P) ≤ gain / 16 →
      12 * positiveProjectionAccuracy P + 2 * (Fintype.card X : ℝ) * τ ≤ gain / 8 →
      gain ≤ (𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ))) →
    let productive := Finset.univ.filter (fun z : bases × rectangularWeightIndices 0 widths 1 =>
      Function.Injective (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) ∧
        gain / 2 ≤ 𝔼 q : Sites, test
          (fun i => (jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) i : ℝ)))
    let joint := centeredFiniteProbabilityMeasure μ law
    IsProbabilityMeasure joint ∧
      MeasurableSet {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 widths 1) | z.2 ∈ productive} ∧
      gain / 4 ≤ joint.real {z | z.2 ∈ productive} ∧
      (∀ᵐ z ∂joint, ∃ c : ∀ j, U j,
        coefficientConstantCenter U z.1 =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun s => c s.1))) ∧
        allocatedAffineDensity B U basis hb o hR hσ S p hm c
          (fun k v => (jointIntegerFrame (z.2.1.val,z.2.2.val) k v : ℝ)) ≠ 0) ∧
      ∀ z : bases × rectangularWeightIndices 0 widths 1, ∀ q,
        jointIntegerPhysicalSite (site q) (z.1.val,z.2.val) ∈ integerBox N

theorem exists_allocated_fixedScale_productive_joint_measure (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ AllocatedFixedScaleProductiveStatement m A := by
  obtain ⟨A₁, _, hmarginal⟩ := exists_allocated_fixedScale_joint_marginal m
  obtain ⟨A₂, _, hcollision⟩ := exists_allocated_narrow_joint_collision m
  let A := max (max A₁ A₂) 256
  have hA : 256 ≤ A := le_max_right _ _
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : A₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨A, by omega, ?_⟩
  intro X G _ _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ
    hW hWP hτ hτP hτhalf hξ hξ1 hξP N hsize rank hrank hRank T hT widths bases density
  have hthreshold (a : ℕ) (ha : a ≤ A) :
      Real.exp ((P + a) ^ a) ≤ Real.exp ((P + A) ^ A) := by
    have hAr : (256 : ℝ) ≤ A := by exact_mod_cast hA
    have har : (a : ℝ) ≤ A := by exact_mod_cast ha
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by positivity)
      (by linarith only [har] : P + (a : ℝ) ≤ P + A) a).trans
      (pow_le_pow_right₀ (by linarith only [hP, hAr] : (1 : ℝ) ≤ P + A) ha)
  obtain ⟨hN, hwidths, hmargin, hmass, hD, hnormal, hmarginal⟩ :=
    hmarginal B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall
      hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm
      stride hs hsP hW hWP hτ hτP hτhalf hξ hξ1 hξP N
      (fun i => (hthreshold A₁ hA₁).trans (hsize i)) hrank
      ((hthreshold A₁ hA₁).trans hRank) T hT
  refine ⟨hN, hwidths, hmargin, hmass, hD, ?_⟩
  intro law
  refine ⟨hnormal, ?_⟩
  intro Sites _ _ _ site hsite hrootSum test htest gain hgain hbad herror hscore productive joint
  have hroot q k : |(site q k : ℝ)| ≤ Real.exp P :=
    ((Finset.single_le_sum (fun j _ => abs_nonneg (site q j : ℝ))
      (Finset.mem_univ k)).trans (hrootSum q)).trans hWP
  have hmarg q := hmarginal (site q) (hroot q) (hrootSum q)
    (fun x => (test x : ℂ))
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using htest x)
  have hmeanCast : (𝔼 x ∈ integerBox N, (test (fun i => (x i : ℝ)) : ℂ)) =
      ((𝔼 x ∈ integerBox N, test (fun i => (x i : ℝ)) : ℝ) : ℂ) := by
    simp only [Finset.expect_eq_sum_div_card, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast]
  have hprod := allocatedCenteredJoint_productivity B U basis hb o hR hσ S p hm μ
    bases (trimmedIntegerBox_nonempty N _ hmargin) stride T widths hwidths hmass hD
    site (fun x => test (fun i => (x i : ℝ))) hgain herror hscore
    (fun x => (le_abs_self _).trans (htest _))
    (fun q => by
      simpa only [jointIntegerPhysicalSite_cast, hmeanCast] using hmarg q)
    (fun center => (hcollision B U basis hb o hR hσ S C V hC hV hσ1 Cinv hCinv hchart hsmall
      hP hmSize hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hm site hsite
      (Real.exp_pos (-P)) (by simpa only [← Real.exp_neg, neg_neg] using
        (le_rfl : Real.exp P ≤ Real.exp P))
      hW hWP hrootSum hτ hτP hξ hξ1 hξP N stride hs hsP
      (fun i => (hthreshold A₂ hA₂).trans (hsize i)) T hT bases
      (trimmedIntegerBox_nonempty N _ hmargin) hwidths hmass center (hD center)
      (hnormal center).2.1.1).trans hbad)
  refine ⟨hprod.1, hprod.2.1, hprod.2.2.1, hprod.2.2.2, ?_⟩
  have hmarginSize i : 4 ≤ τ * (N i : ℝ) :=
    spatialTrimMargin_size_of_exp_size hP hτ hτP
      ((spatial_threshold_large hP hA).trans (hsize i))
  intro z q
  exact narrow_jointIntegerPhysicalSite_mem_box hW hτ hτhalf hξ1 (site q)
    (hrootSum q) N hN hmarginSize z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedJointPhysicalScalarBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def jointPhysicalBaseLog (Pwidth E V : ℝ) : ℝ := 8 * Pwidth + V + 2 * E + 134

theorem jointPhysicalScalarBudget {G J X : Type*} {Pwidth W τ ξ E V : ℝ}
    (hP : 0 ≤ Pwidth) (hW : 0 ≤ W) (hWP : W ≤ Real.exp Pwidth)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp Pwidth)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp Pwidth)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (Q : ℕ)
    (hQexp : (Q : ℝ) ≤ Real.exp V) (stride : X → ℕ)
    (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Pwidth) :
    let ρ := spatialWidthFraction (2 * Pwidth) (ξ * τ)
    let Smax := Real.exp (Pwidth + V + 2 * E + 6)
    let Pbase := jointPhysicalBaseLog Pwidth E V
    0 ≤ Pbase ∧ Pwidth ≤ Pbase ∧ E ≤ Pbase ∧ V ≤ Pbase ∧
      0 < ρ ∧ 1 / ρ ≤ Real.exp Pbase ∧
      0 ≤ Smax ∧ Smax ≤ Real.exp Pbase ∧
      (∀ x, ((stride x * max Q (quantitativeBadPrimeRadius E ^ 2) : ℕ) : ℝ) ≤ Smax) ∧
      ∀ (N : X → ℕ), (∀ x, 0 < N x) →
        ∀ z : Option (G ⊕ J) × X, ρ * (N z.2 : ℝ) ≤ narrowTrimmedSpatialWidths W τ ξ N z := by
  intro ρ Smax Pbase
  have hbase : 0 ≤ Pbase := by dsimp [Pbase, jointPhysicalBaseLog]; positivity
  have hPbase : Pwidth ≤ Pbase := by dsimp [Pbase, jointPhysicalBaseLog]; linarith
  have hEbase : E ≤ Pbase := by dsimp [Pbase, jointPhysicalBaseLog]; linarith
  have hVbase : V ≤ Pbase := by dsimp [Pbase, jointPhysicalBaseLog]; linarith
  have hρ : 0 < ρ := spatialWidthFraction_pos _ (mul_pos hξ hτ)
  have hτξ : (ξ * τ)⁻¹ ≤ Real.exp (2 * Pwidth) := by
    rw [mul_inv_rev]
    calc
      _ ≤ Real.exp Pwidth * Real.exp Pwidth :=
        mul_le_mul hτP hξP (inv_nonneg.mpr hξ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hρinv : 1 / ρ ≤ Real.exp Pbase :=
    (spatialWidthFraction_inv_le (by positivity : 0 ≤ 2 * Pwidth) (mul_pos hξ hτ) hτξ).trans
      (Real.exp_le_exp.mpr (by dsimp [Pbase, jointPhysicalBaseLog, spatialSamplingBudget]; linarith))
  have hcap := (quantitativeBadPrimeRadius_witness_budget hE hV Q hQexp).1
  refine ⟨hbase, hPbase, hEbase, hVbase, hρ, hρinv, (Real.exp_pos _).le,
    Real.exp_le_exp.mpr (by dsimp [Pbase, jointPhysicalBaseLog]; linarith), ?_, ?_⟩
  · intro x
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp Pwidth * Real.exp (V + 2 * E + 6) :=
        mul_le_mul (hstride x) hcap (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Smax := by dsimp [Smax]; rw [← Real.exp_add]; congr 1; ring
  · intro N hN
    exact (narrow_sampler_width_bounds hP hW hWP hτ hτP hξ hξ1 hξP N hN).2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualCandidateSpatialCenter
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}

namespace AllocatedExternalCandidateSampler

variable (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
  N poly hm τ ξ stride cells center)

theorem path_base_abs_le (z : A.Path) (x : X) : |(z.1.val x : ℝ)| ≤ N x := by
  have hz := z.1.property
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hz
  have hax := (mem_integerBox _ _).mp ha x
  have hx := congrFun he x
  simp only [Pi.add_apply] at hx
  have hi : |z.1.val x| ≤ (N x : ℤ) := by
    rw [abs_of_nonneg (by omega : 0 ≤ z.1.val x)]
    omega
  exact_mod_cast hi

theorem path_spatial_center_mass_le_trim (z : A.Path) (x : X) :
    |(jointIntegerFrame (z.1.val, z.2.val) none x : ℝ)| / (N x : ℝ) + τ / 8 ≤
      1 + τ / 4 := by
  have hN : (0 : ℝ) < N x := by exact_mod_cast A.size_pos x
  have hnoise := rectangularWeightIndices_zero_bound
    (allocatedExternalCandidateWidths B U b S N τ ξ) z.2.property (none, x)
  have hnoise' : |(z.2.val (none, x) : ℝ)| ≤ τ * (N x : ℝ) / 8 := by
    simpa only [allocatedExternalCandidateWidths, narrowTrimmedSpatialWidths,
      trimmedSpatialWidths, centeredSpatialWidths, one_mul, mul_div_assoc] using hnoise
  have hcenter : |(jointIntegerFrame (z.1.val, z.2.val) none x : ℝ)| ≤
      (N x : ℝ) + τ * (N x : ℝ) / 8 := by
    simp only [jointIntegerFrame, Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (A.path_base_abs_le z x) hnoise')
  have hnorm : |(jointIntegerFrame (z.1.val, z.2.val) none x : ℝ)| / (N x : ℝ) ≤
      1 + τ / 8 := by
    apply (div_le_iff₀ hN).mpr
    nlinarith
  linarith

theorem path_spatial_center_mass_le (hτ1 : τ ≤ 1) (z : A.Path) (x : X) :
    |(jointIntegerFrame (z.1.val, z.2.val) none x : ℝ)| / (N x : ℝ) + τ / 8 ≤ 2 := by
  have h := A.path_spatial_center_mass_le_trim z x
  linarith

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EmptyLayerPrescribedScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def layerSamplerTailScaleFloor (R σ : Fin m → ℝ) (j : Fin m) : ℝ :=
  32 * (probabilityProfileLipschitz : ℝ) *
    ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      (j.val + 1)) : ℝ) + 1) / (σ j * R j)

theorem layerSamplerTailWidth_of_scaleFloor
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {S0 : ℕ} (hfloor : ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤ S0) :
    ∀ j, 8 * (probabilityProfileLipschitz : ℝ) ≤
      layerSamplerTailWidth (G := G) B R σ j * S0 := by
  intro j
  have hj := (div_le_iff₀ (mul_pos (hσ j) (hR j))).mp (hfloor j)
  change 8 * (probabilityProfileLipschitz : ℝ) ≤
    (σ j * R j / (4 * ((Fintype.card
      (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1))) * S0
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  convert hj using 1 <;> ring

theorem layerSamplerTailScaleFloor_le_exp
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {a c r t : ℝ}
    (hprofile : 8 * (probabilityProfileLipschitz : ℝ) ≤ Real.exp a)
    (hcount : ∀ j : Fin m, 4 * ((Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1) ≤ Real.exp c)
    (hradius : ∀ j, (R j)⁻¹ ≤ Real.exp r)
    (htolerance : ∀ j, (σ j)⁻¹ ≤ Real.exp t) :
    ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤ Real.exp (a + c + r + t) := by
  intro j
  calc
    _ = (8 * (probabilityProfileLipschitz : ℝ)) *
        (4 * ((Fintype.card (BoundedCoefficientExponent
          (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1)) *
        (R j)⁻¹ * (σ j)⁻¹ := by
      unfold layerSamplerTailScaleFloor
      field_simp
      ring
    _ ≤ Real.exp a * Real.exp c * Real.exp r * Real.exp t := by
      have hRj := (hR j).le
      have hσj := (hσ j).le
      gcongr <;> first
        | exact hprofile
        | exact hcount j
        | exact hradius j
        | exact htolerance j
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]

variable [∀ j, IsEmpty (Fin (n j))]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}

def emptyLayerSamplerScale (S0 : ℕ) (hS0 : 0 < S0)
    (hwidth : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) ≤
      layerSamplerTailWidth (G := G) B R σ j * S0) :
    LayerSamplerScale (G := G) B U b R σ where
  value := S0
  positive := hS0
  width := hwidth
  gap := fun _ i => isEmptyElim i

@[simp] theorem emptyLayerSamplerScale_value (S0 : ℕ) (hS0 : 0 < S0)
    (hwidth : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) ≤
      layerSamplerTailWidth (G := G) B R σ j * S0) :
    (emptyLayerSamplerScale B U b S0 hS0 hwidth).value = S0 := rfl

def emptyLayerSamplerScaleOfFloor
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S0 : ℕ) (hS0 : 0 < S0)
    (hfloor : ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤ S0) :
    LayerSamplerScale (G := G) B U b R σ :=
  emptyLayerSamplerScale B U b S0 hS0 (layerSamplerTailWidth_of_scaleFloor B hR hσ hfloor)

@[simp] theorem emptyLayerSamplerScaleOfFloor_value
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S0 : ℕ) (hS0 : 0 < S0)
    (hfloor : ∀ j, layerSamplerTailScaleFloor (G := G) B R σ j ≤ S0) :
    (emptyLayerSamplerScaleOfFloor B U b hR hσ S0 hS0 hfloor).value = S0 := rfl

def emptyLayerSamplerScaleOfExp
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {a c r t : ℝ}
    (hprofile : 8 * (probabilityProfileLipschitz : ℝ) ≤ Real.exp a)
    (hcount : ∀ j : Fin m, 4 * ((Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1) ≤ Real.exp c)
    (hradius : ∀ j, (R j)⁻¹ ≤ Real.exp r)
    (htolerance : ∀ j, (σ j)⁻¹ ≤ Real.exp t)
    (S0 : ℕ) (hS0 : 0 < S0) (hS : Real.exp (a + c + r + t) ≤ S0) :
    LayerSamplerScale (G := G) B U b R σ :=
  emptyLayerSamplerScaleOfFloor B U b hR hσ S0 hS0 (fun j =>
    (layerSamplerTailScaleFloor_le_exp B hR hσ hprofile hcount hradius htolerance j).trans hS)

@[simp] theorem emptyLayerSamplerScaleOfExp_value
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    {a c r t : ℝ}
    (hprofile : 8 * (probabilityProfileLipschitz : ℝ) ≤ Real.exp a)
    (hcount : ∀ j : Fin m, 4 * ((Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1) ≤ Real.exp c)
    (hradius : ∀ j, (R j)⁻¹ ≤ Real.exp r)
    (htolerance : ∀ j, (σ j)⁻¹ ≤ Real.exp t)
    (S0 : ℕ) (hS0 : 0 < S0) (hS : Real.exp (a + c + r + t) ≤ S0) :
    (emptyLayerSamplerScaleOfExp B U b hR hσ hprofile hcount hradius htolerance
      S0 hS0 hS).value = S0 := rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedEmptyLayerLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, IsEmpty (I j)] [∀ j, IsEmpty (J j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [Fintype X] in

@[simp] theorem allocatedCenteredJointDensity_empty_layers
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center a z = 1 := by
  exact canonicalCoefficientDensity_empty U b hb o _ _ _ _

variable (N : X → ℕ) (τ ξ : ℝ) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

theorem allocatedCenteredJointDensityMass_empty_layers
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hwidth : ∀ z, 0 < allocatedExternalCandidateWidths B U b S N τ ξ z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ) z) :
    selectedJointDensityMass (trimmedIntegerBox N (spatialTrimMargin τ N)) stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ)
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center) = 1 := by
  rw [← selectedJointReference_densityMass _ hbase _ _ _ hwidth hZ]
  simp only [allocatedCenteredJointDensity_empty_layers, FiniteProbabilityWeights.mean_const]

theorem allocatedExternalCandidateSampler_empty_layers
    (hN : ∀ x, 0 < N x) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hstride : ∀ x, 0 < stride x)
    (hbase : (trimmedIntegerBox N (spatialTrimMargin τ N)).Nonempty)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells
      (allocatedExternalCandidateWidths B U b S N τ ξ) z) :
    AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center := by
  refine ⟨hN, hτ, hξ, hstride, hbase, hZ, ?_⟩
  rw [allocatedCenteredJointDensityMass_empty_layers B U b S hb o hR hσ poly hm
    center N τ ξ stride cells hbase
    (narrowTrimmedSpatialWidths_pos (allocatedExternalCandidateRootBudget_nonneg B U b S)
      hτ hξ N hN) hZ]
  norm_num

theorem AllocatedExternalCandidateSampler.law_empty_layers
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ
      N poly hm τ ξ stride cells center) :
    A.law = selectedJointReference (trimmedIntegerBox N (spatialTrimMargin τ N))
      A.bases_nonempty stride cells (allocatedExternalCandidateWidths B U b S N τ ξ)
      A.widths_pos A.smooth_mass_pos := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro z
  rw [AllocatedExternalCandidateSampler.law, selectedJointFiniteLaw,
    FiniteProbabilityWeights.reweightPositive_weight]
  simp only [allocatedCenteredJointDensity_empty_layers, FiniteProbabilityWeights.mean_const,
    mul_one, div_one]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UnconditionedWidthExponentialBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

private theorem widthBudget_le_exp (x : ℝ) : x ≤ Real.exp x :=
  (by linarith : x ≤ x + 1).trans (Real.add_one_le_exp x)

private theorem widthBudget_residue_bounds {n : ℕ} (P : Fin n → ℕ)
    [∀ i, NeZero (P i)] {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ i, (P i : ℝ) ≤ Real.exp t) :
    1 + unconditionedResidueSiteBound P ≤ Real.exp ((n : ℝ) + 1 + t) ∧
    (Fintype.card (∀ i, ZMod (P i)) : ℝ) ≤ Real.exp ((n : ℝ) * t) := by
  have hsum : unconditionedResidueSiteBound P ≤ (n : ℝ) * Real.exp t := by
    calc
      _ ≤ ∑ _i : Fin n, Real.exp t := Finset.sum_le_sum (fun i _ => hP i)
      _ = _ := by simp
  have hone : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  constructor
  · calc
      1 + unconditionedResidueSiteBound P ≤ ((n : ℝ) + 1) * Real.exp t := by nlinarith
      _ ≤ Real.exp ((n : ℝ) + 1) * Real.exp t :=
        mul_le_mul_of_nonneg_right (widthBudget_le_exp _) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  · calc
      (Fintype.card (∀ i, ZMod (P i)) : ℝ) = ∏ i, (P i : ℝ) := by
        simp [Fintype.card_pi]
      _ ≤ ∏ _i : Fin n, Real.exp t :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hP i)
      _ = Real.exp ((n : ℝ) * t) := by simp [Real.exp_nat_mul]

theorem unconditionedSpatialTrimFraction_inv_exp_bound {p : ℝ} {d : ℕ}
    (hd : (d : ℝ) ≤ p) :
    (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ ≤ Real.exp (2 * p + 33) := by
  have h32 : (32 : ℝ) ≤ Real.exp 32 := widthBudget_le_exp _
  have hdexp : (d : ℝ) + 1 ≤ Real.exp (p + 1) :=
    (by linarith : (d : ℝ) + 1 ≤ p + 1).trans (widthBudget_le_exp _)
  calc
    (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ =
        32 * ((d : ℝ) + 1) * Real.exp p := by
      simp [unconditionedSpatialTrimFraction, Real.exp_neg]
    _ ≤ Real.exp 32 * Real.exp (p + 1) * Real.exp p := by gcongr
    _ = Real.exp (2 * p + 33) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem widthBudget_collision {n : ℕ} (P : Fin n → ℕ)
    [∀ i, NeZero (P i)] {t p : ℝ}
    (hcard : (Fintype.card (∀ i, ZMod (P i)) : ℝ) ≤ Real.exp ((n : ℝ) * t)) :
    unconditionedCollisionWidth P (Real.exp (-p)) ≤
      Real.exp (32 + 2 * (n : ℝ) * t + p) := by
  calc
    _ = 32 * (Fintype.card (∀ i, ZMod (P i)) : ℝ)^2 * Real.exp p := by
      simp [unconditionedCollisionWidth, div_eq_mul_inv, Real.exp_neg]
    _ ≤ Real.exp 32 * (Real.exp ((n : ℝ) * t))^2 * Real.exp p := by
      gcongr
      exact widthBudget_le_exp _
    _ = Real.exp (32 + 2 * (n : ℝ) * t + p) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

private theorem widthBudget_cutoff {n : ℕ} (c : ℕ)
    (hc : 8 * (probabilityProfileLipschitz : ℝ) ≤ c)
    {p : ℝ} (hp : 0 ≤ p) (d : ℕ) (hd : (d : ℝ) ≤ p)
    (P : Fin n → ℕ) [∀ i, NeZero (P i)]
    (hP : ∀ i, (P i : ℝ) ≤ Real.exp (p + n + 2)) :
    unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction d (Real.exp (-p)))
      (unconditionedCollisionWidth P (Real.exp (-p))) ≤
      Real.exp ((c : ℝ) + 80 + n + (p + n + 2) + 2 * n * (p + n + 2) + 4 * p) := by
  let t : ℝ := p + n + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hcn : 0 ≤ (c : ℝ) := Nat.cast_nonneg _
  obtain ⟨hsite, hcard⟩ := widthBudget_residue_bounds P ht hP
  have hinv := unconditionedSpatialTrimFraction_inv_exp_bound hd
  have hcollision := widthBudget_collision P (p := p) hcard
  have hmax : max (8 * (probabilityProfileLipschitz : ℝ))
      (unconditionedCollisionWidth P (Real.exp (-p))) ≤
      Real.exp ((c : ℝ) + 32 + 2 * n * t + p) := by
    apply max_le
    · exact (hc.trans (widthBudget_le_exp _)).trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hn ht]))
    · exact hcollision.trans (Real.exp_le_exp.mpr (by linarith))
  have hsite0 : 0 ≤ 1 + unconditionedResidueSiteBound P := by
    have : 0 ≤ unconditionedResidueSiteBound P :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have hmax0 : 0 ≤ max (8 * (probabilityProfileLipschitz : ℝ))
      (unconditionedCollisionWidth P (Real.exp (-p))) :=
    (by positivity : (0 : ℝ) ≤ 8 * (probabilityProfileLipschitz : ℝ)).trans (le_max_left _ _)
  have hinv0 : 0 ≤ (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ := by
    unfold unconditionedSpatialTrimFraction
    positivity
  unfold unconditionedSpatialWidthCutoff
  apply max_le
  · calc
      _ = 4 * (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp 4 * Real.exp (2 * p + 33) :=
        mul_le_mul (widthBudget_le_exp _) hinv hinv0 (Real.exp_pos _).le
      _ = Real.exp (4 + (2 * p + 33)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [t] at *; nlinarith [mul_nonneg hn ht])
  · calc
      _ = 8 * (1 + unconditionedResidueSiteBound P) *
          max (8 * (probabilityProfileLipschitz : ℝ))
            (unconditionedCollisionWidth P (Real.exp (-p))) *
          (unconditionedSpatialTrimFraction d (Real.exp (-p)))⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp 8 * Real.exp ((n : ℝ) + 1 + t) *
          Real.exp ((c : ℝ) + 32 + 2 * n * t + p) * Real.exp (2 * p + 33) := by
        apply mul_le_mul _ hinv hinv0 (by positivity)
        apply mul_le_mul _ hmax hmax0 (by positivity)
        exact mul_le_mul (widthBudget_le_exp _) hsite hsite0 (Real.exp_pos _).le
      _ = Real.exp (8 + ((n : ℝ) + 1 + t) +
          ((c : ℝ) + 32 + 2 * n * t + p) + (2 * p + 33)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [t]; linarith)

theorem exists_unconditionedSpatialWidthCutoff_exp_budget (n₀ : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (p : ℝ), 2 ≤ p → ∀ (d : ℕ), (d : ℝ) ≤ p →
    ∀ (P : Fin n₀ → ℕ) [∀ i, NeZero (P i)],
    (∀ i, (P i : ℝ) ≤ Real.exp (p + n₀ + 2)) →
    unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction d (Real.exp (-p)))
      (unconditionedCollisionWidth P (Real.exp (-p))) ≤ Real.exp ((p + 2)^E) := by
  obtain ⟨c, hc⟩ := exists_nat_ge (8 * (probabilityProfileLipschitz : ℝ))
  let T : Polynomial ℕ := Polynomial.X + Polynomial.C n₀ + 2
  let Q : Polynomial ℕ := Polynomial.C c + 80 + Polynomial.C n₀ + T +
    2 * Polynomial.C n₀ * T + 4 * Polynomial.X
  obtain ⟨E, hE, hbudget⟩ := exists_natPolynomial_fixed_power_budget Q
  refine ⟨E, hE, ?_⟩
  intro p hp d hd P hne hP
  have hp0 : 0 ≤ p := by linarith
  apply (widthBudget_cutoff c hc hp0 d hd P hP).trans
  apply Real.exp_le_exp.mpr
  simpa [Q, T] using hbudget p hp0

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnconditionedCommonSideSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem unconditionedResidueSiteBound_le_commonSide
    {K J : Type*} [Fintype K] [Fintype J]
    (P : J → ℕ) (e : K ≃ J) (S : ℕ) (hP : ∀ j, P j ≤ S) :
    unconditionedResidueSiteBound P ≤ (Fintype.card K : ℝ) * S := by
  calc
    unconditionedResidueSiteBound P ≤ ∑ _j : J, (S : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact_mod_cast hP j
    _ = (Fintype.card K : ℝ) * S := by
      simp [Fintype.card_congr e]

theorem integerBox_commonSide_sum_abs_le
    {K : Type*} [Fintype K] [DecidableEq K]
    (S : ℕ) (x : K → ℤ) (hx : x ∈ integerBox (fun _ : K => S)) :
    (∑ k, |(x k : ℝ)|) ≤ (Fintype.card K : ℝ) * S := by
  calc
    (∑ k, |(x k : ℝ)|) ≤ ∑ _k : K, (S : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have hk := (mem_integerBox (fun _ : K => S) x).mp hx k
      rw [abs_of_nonneg (by exact_mod_cast hk.1 : (0 : ℝ) ≤ x k)]
      exact_mod_cast hk.2.le
    _ = (Fintype.card K : ℝ) * S := by simp

namespace BooleanCubeKernel

theorem unconditionedCommonSide_site_mem
    {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (S : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (N : X → ℕ)
    (hR : ∀ i, 2 * spatialTrimMargin τ N i < N i)
    (z : trimmedIntegerBox N (spatialTrimMargin τ N) ×
      rectangularWeightIndices 0
        (trimmedSpatialWidths (K := K) ((Fintype.card K : ℝ) * S) τ N) 1)
    (x : K → ℤ) (hx : x ∈ integerBox (fun _ : K => S)) :
    jointIntegerPhysicalSite x (z.1.val, z.2.val) ∈ integerBox N := by
  apply jointIntegerPhysicalSite_mem_box x N (spatialTrimMargin τ N)
    (fun i => (hR i).le)
    (trimmedSpatialWidths (K := K) ((Fintype.card K : ℝ) * S) τ N) _ z
  intro i
  exact spatialTrimMargin_fits (by positivity) hτ x
    (integerBox_commonSide_sum_abs_le S x hx) N i

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.UnconditionedLatePrimeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_unconditioned_prime_sides (n₀ : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ P : Fin n₀ → ℕ, (∀ i, (P i).Prime) ∧ Function.Injective P ∧
      (∀ i j, P i ≤ 2 ^ (n₀ + 1) * P j) ∧
      ∀ i, Real.exp p ≤ (P i : ℝ) ∧ (P i : ℝ) ≤ Real.exp (p + (n₀ : ℝ) + 2) := by
  let t := ⌈Real.exp p⌉₊
  have hceil : Real.exp p ≤ (t : ℝ) := Nat.le_ceil _
  have ht : 0 < t := by exact_mod_cast (Real.exp_pos p).trans_le hceil
  have he1 : (1 : ℝ) ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have htR : (t : ℝ) ≤ Real.exp (p + 1) := by
    calc
      _ ≤ Real.exp p + 1 := (Nat.ceil_lt_add_one (Real.exp_nonneg p)).le
      _ ≤ Real.exp p * 2 := by linarith
      _ ≤ Real.exp p * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg p)
      _ = Real.exp (p + 1) := (Real.exp_add p 1).symm
  have hpow : (2 : ℝ) ^ n₀ ≤ Real.exp (n₀ : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ n₀ := pow_le_pow_left₀ (by norm_num) htwo n₀
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]
  obtain ⟨P, hmono, hP⟩ := exists_distinct_primes_dyadic n₀ t ht
  have hlow (i : Fin n₀) : t < P i :=
    (Nat.le_mul_of_pos_left t (by positivity : 0 < 2 ^ i.val)).trans_lt (hP i).2.1
  have hhigh (i : Fin n₀) : P i ≤ 2 ^ n₀ * t :=
    (hP i).2.2.trans (Nat.mul_le_mul_right t
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt i.isLt)))
  refine ⟨P, fun i => (hP i).1, hmono.injective, ?_, ?_⟩
  · intro i j
    exact (hhigh i).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ n₀)) (hlow j).le)
  · intro i
    refine ⟨hceil.trans (Nat.cast_le.mpr (hlow i).le), ?_⟩
    calc
      (P i : ℝ) ≤ (2 : ℝ) ^ n₀ * (t : ℝ) := by exact_mod_cast hhigh i
      _ ≤ Real.exp (n₀ : ℝ) * Real.exp (p + 1) :=
        mul_le_mul hpow htR (Nat.cast_nonneg t) (Real.exp_nonneg _)
      _ = Real.exp ((n₀ : ℝ) + (p + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (p + (n₀ : ℝ) + 2) := Real.exp_le_exp.mpr (by linarith)

theorem exists_unconditioned_prime_side_budget (n₀ : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ p : ℝ, 2 ≤ p →
      ∃ (P : Fin n₀ → ℕ) (hprime : ∀ i, (P i).Prime),
        Function.Injective P ∧ (∀ i j, P i ≤ 2 ^ (n₀ + 1) * P j) ∧
        (∀ i, Real.exp p ≤ (P i : ℝ) ∧ (P i : ℝ) ≤ Real.exp (p + (n₀ : ℝ) + 2)) ∧
        ∀ d : ℕ, (d : ℝ) ≤ p →
          let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
          unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
            (unconditionedSpatialTrimFraction d (Real.exp (-p)))
            (unconditionedCollisionWidth P (Real.exp (-p))) ≤ Real.exp ((p + 2) ^ E) := by
  obtain ⟨E, hE, hbudget⟩ := exists_unconditionedSpatialWidthCutoff_exp_budget n₀
  refine ⟨E, hE, ?_⟩
  intro p hp
  obtain ⟨P, hprime, hinj, hcompare, hrange⟩ :=
    exists_unconditioned_prime_sides n₀ (by linarith : 0 ≤ p)
  refine ⟨P, hprime, hinj, hcompare, hrange, ?_⟩
  intro d hd
  let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
  exact hbudget p hp d hd P (fun i => (hrange i).2)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem unconditionedSpatialWidthCutoff_antitone_surplus
    {K : Type*} [Fintype K] [DecidableEq K] (P : K → ℕ) [∀ k, NeZero (P k)]
    (d : ℕ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction d σ₂) (unconditionedCollisionWidth P σ₂) ≤
    unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction d σ₁) (unconditionedCollisionWidth P σ₁) := by
  have htrim : unconditionedSpatialTrimFraction d σ₁ ≤ unconditionedSpatialTrimFraction d σ₂ :=
    div_le_div_of_nonneg_right hσ (by positivity)
  have htrimpos : 0 < unconditionedSpatialTrimFraction d σ₁ := by
    unfold unconditionedSpatialTrimFraction
    positivity
  have hcollision : unconditionedCollisionWidth P σ₂ ≤ unconditionedCollisionWidth P σ₁ :=
    div_le_div_of_nonneg_left (by positivity) hσ₁ hσ
  have hsite : 0 ≤ unconditionedResidueSiteBound P :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  unfold unconditionedSpatialWidthCutoff
  apply max_le_max
  · exact div_le_div_of_nonneg_left (by norm_num) htrimpos htrim
  · apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le_max_left _ hcollision) (by positivity))
      (htrimpos.le.trans htrim)).trans
    exact div_le_div_of_nonneg_left (by positivity) htrimpos htrim

theorem exists_unconditioned_late_prime_side_budget (n₀ : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ (p t : ℝ), 2 ≤ p → p ≤ t →
      ∃ (P : Fin n₀ → ℕ) (hprime : ∀ i, (P i).Prime),
        Function.Injective P ∧ (∀ i j, P i ≤ 2 ^ (n₀ + 1) * P j) ∧
        (∀ i, Real.exp t ≤ (P i : ℝ) ∧ (P i : ℝ) ≤ Real.exp (t + (n₀ : ℝ) + 2)) ∧
        (∀ i, Real.exp p ≤ (P i : ℝ)) ∧
        ∀ d : ℕ, (d : ℝ) ≤ p →
          let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
          unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
            (unconditionedSpatialTrimFraction d (Real.exp (-p)))
            (unconditionedCollisionWidth P (Real.exp (-p))) ≤ Real.exp ((t + 2) ^ E) := by
  obtain ⟨E, hE, hbudget⟩ := exists_unconditioned_prime_side_budget n₀
  refine ⟨E, hE, ?_⟩
  intro p t hp hpt
  obtain ⟨P, hprime, hinj, hcompare, hrange, hwidth⟩ := hbudget t (hp.trans hpt)
  refine ⟨P, hprime, hinj, hcompare, hrange,
    fun i => (Real.exp_le_exp.mpr hpt).trans (hrange i).1, ?_⟩
  intro d hd
  let : ∀ i, NeZero (P i) := fun i => ⟨(hprime i).ne_zero⟩
  exact (unconditionedSpatialWidthCutoff_antitone_surplus P d (Real.exp_pos (-t))
    (Real.exp_le_exp.mpr (neg_le_neg hpt))).trans (hwidth d (hd.trans hpt))

end Erdos3

end

end OAI
end

