import Conjectures.Erdos.ProgressionsPort.G0113
import Conjectures.Erdos.ProgressionsPort.G0127

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.AllocatedFullSiteSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedFullMixedSiteValue
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ)) : LayerSamplerAxis I n → ℝ
  | ⟨j, .inl i⟩ => (w j).1 i / R j
  | ⟨j, .inr i⟩ => ((w j).2 i : ℝ) / (basisAxisScale (b j) i : ℝ) / R j

theorem allocatedFullMixedSiteValue_projection
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ)) :
    coordinateZeroProjection (allocatedGridAxis (I := I) U b S.value)
      (allocatedFullMixedSiteValue (R := R) U b w) = allocatedNormalizedMixedSiteValue B U b S w := by
  funext a
  rcases a with ⟨j, i | i⟩ <;> rfl

omit [∀ j, Fintype (I j)] in
theorem allocatedFullMixedSiteValue_continuous :
    Continuous (allocatedFullMixedSiteValue (I := I) (R := R) U b) := by
  apply continuous_pi
  rintro ⟨j, i | i⟩
  · change Continuous (fun w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ) => (w j).1 i / R j)
    fun_prop
  · change Continuous (fun w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ) =>
      ((w j).2 i : ℝ) / (basisAxisScale (b j) i : ℝ) / R j)
    fun_prop

theorem allocatedFullMixedSiteValue_point_bound
    (hR : ∀ j, 0 < R j) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ))
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ a, |allocatedFullMixedSiteValue (R := R) U b w a| ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (j : Fin m) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j))‖ ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * (r * R j)) := by
  have hreal (i : I j) : |(w j).1 i| ≤ r * R j := by
    have h := hw ⟨j, Sum.inl i⟩
    change |(w j).1 i / R j| ≤ r at h
    rw [abs_div, abs_of_pos (hR j)] at h
    exact (div_le_iff₀ (hR j)).mp h
  have hint (i : Fin (n j)) : |((w j).2 i : ℝ) / basisAxisScale (b j) i| ≤ r * R j := by
    have h := hw ⟨j, Sum.inr i⟩
    change |((w j).2 i : ℝ) / basisAxisScale (b j) i / R j| ≤ r at h
    rw [abs_div, abs_of_pos (hR j)] at h
    exact (div_le_iff₀ (hR j)).mp h
  exact mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (mul_nonneg hr (hR j).le) (hchart j) (w j).1
    (fun i => ((w j).2 i : ℝ) / basisAxisScale (b j) i) hreal hint

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "single" => (fun _ : Fin m => Unit)
local notation "quarter" => (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := Q) U o b d quarter

noncomputable def allocatedIdealSiteChartFactor (f : (LayerSamplerAxis I n → ℝ) → ℂ) :
    EuclideanJetLayers U single → ℂ :=
  restrictedComplexChartDensity chart region 1 (fun z =>
    f (allocatedNormalizedMixedSiteValue B U b S
      (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())))

theorem allocatedIdealSiteChartFactor_norm_le
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v, ‖f v‖ ≤ C)
    (y : EuclideanJetLayers U single) : ‖allocatedIdealSiteChartFactor B U b S o hb bW d f y‖ ≤ C := by
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [allocatedIdealSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o b hb bW d quarter
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
      Complex.ofReal_one, one_mul]
    exact hf _
  · rw [allocatedIdealSiteChartFactor, restrictedComplexChartDensity_zero _ _ _ _ hy, norm_zero]
    exact hC

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value

theorem allocatedIdealSiteChartFactor_apply
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (z : MixedCoveredJetSource I jets Q n d)
    (s : Finset α) (hs : mixedCoveredBooleanSiteValue d z s ∈ region) :
    allocatedIdealSiteChartFactor B U b S o hb bW d f
        (coveredBooleanSiteValue U (mixedCoveredJetChart U o b hb bW d z) s) =
      f (allocatedIdealSiteCoordinates B U b S ((coefficientJetAxisSplit jets I n grid z.1).2) s) := by
  rw [← mixedCoveredBooleanSiteValue_chart U o b hb bW d z s]
  rw [allocatedIdealSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hs,
    Complex.ofReal_one, one_mul]
  change f (allocatedNormalizedMixedSiteValue B U b S (mixedBooleanSiteValue z.1 s)) = _
  rw [allocatedIdealSiteCoordinates_mixed_value]

theorem allocatedIdealSiteChartFactor_product
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : MixedCoveredJetSource I jets Q n d)
    (hs : ∀ s, mixedCoveredBooleanSiteValue d z s ∈ region) :
    (∏ s, allocatedIdealSiteChartFactor B U b S o hb bW d (f s)
      (coveredBooleanSiteValue U (mixedCoveredJetChart U o b hb bW d z) s)) =
    ∏ s, f s (allocatedIdealSiteCoordinates B U b S ((coefficientJetAxisSplit jets I n grid z.1).2) s) := by
  exact Finset.prod_congr rfl (fun s _ => allocatedIdealSiteChartFactor_apply B U b S o hb bW d (f s) z s (hs s))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (r : ℝ≥0) (hr : 0 < r) (f : (LayerSamplerAxis I n → ℝ) → ℂ)

noncomputable def allocatedBufferedMixedSiteFactor
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ)) : ℂ :=
  bufferedCoordinateProjection (allocatedGridAxis (I := I) U b S.value) r hr f
    (allocatedFullMixedSiteValue (R := R) U b w)

theorem allocatedBufferedMixedSiteFactor_norm_le (hf : ∀ z, ‖f z‖ ≤ 1)
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ)) :
    ‖allocatedBufferedMixedSiteFactor B U b S r hr f w‖ ≤ 1 :=
  bufferedCoordinateProjection_norm_le _ r hr f hf _

theorem allocatedBufferedMixedSiteFactor_continuous {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ z, ‖f z‖ ≤ 1) :
    Continuous (allocatedBufferedMixedSiteFactor B U b S r hr f) :=
  (bufferedCoordinateProjection_lipschitz _ r hr f hf hf1).continuous.comp
    (allocatedFullMixedSiteValue_continuous (I := I) (R := R) U b)

theorem allocatedBufferedMixedSiteFactor_eq
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ))
    (hw : ∀ a, |allocatedFullMixedSiteValue (R := R) U b w a| ≤ (r : ℝ)) :
    allocatedBufferedMixedSiteFactor B U b S r hr f w =
      f (allocatedNormalizedMixedSiteValue B U b S w) := by
  rw [allocatedBufferedMixedSiteFactor, bufferedCoordinateProjection_eq _ r hr f _ hw,
    allocatedFullMixedSiteValue_projection]

theorem allocatedBufferedMixedSiteFactor_nonzero_point_bound
    (hR : ∀ j, 0 < R j) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (w : ∀ j : Fin m, (I j → ℝ) × (Fin (n j) → ℤ))
    (hw : allocatedBufferedMixedSiteFactor B U b S r hr f w ≠ 0)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (j : Fin m) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j))‖ ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) := by
  exact allocatedFullMixedSiteValue_point_bound U b hR o w
    (mul_nonneg (by norm_num) r.coe_nonneg)
    (bufferedCoordinateProjection_nonzero_box _ r hr f _ hw) C hC hchart j

theorem allocatedBufferedMixedSiteFactor_nonzero_mem_quarter
    (hR : ∀ j, 0 < R j) (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} (d : ℕ)
    (z : MixedCoveredJetSource I (fun _ => Unit) Q n d)
    (hz : allocatedBufferedMixedSiteFactor B U b S r hr f
      (fun j => mixedArrayRegroup _ _ _ (z.1 j) ()) ≠ 0)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4) :
    z ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  cases t
  have h := (allocatedBufferedMixedSiteFactor_nonzero_point_bound B U b S r hr f
    hR o (fun j => mixedArrayRegroup _ _ _ (z.1 j) ()) hz C hC hchart j).trans (hbudget j)
  exact (PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
    (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z.1 j) ()))) i).trans h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

noncomputable def allocatedFullAmbientSiteCoordinates (z : ambient → ℝ) : LayerSamplerAxis I n → ℝ :=
  fun a =>
    let w := mixedRealCoordinates (euclideanSubspace (U a.1)) (b a.1) (o a.1)
      ((EuclideanSpace.equiv (J a.1) ℝ).symm (fun k => z ⟨a.1, (), k⟩))
    Sum.elim w.1 w.2 a.2 / R a.1

theorem allocatedFullAmbientSiteCoordinates_point
    (z : ∀ j, (I j → Unit → ℝ) × (Fin (n j) → Unit → ℤ)) :
    allocatedFullAmbientSiteCoordinates (R := R) U b o (mixedJetAmbientPoint U b o z) =
      allocatedFullMixedSiteValue (R := R) U b (fun j => mixedArrayRegroup _ _ _ (z j) ()) := by
  have hp (j : Fin m) : (EuclideanSpace.equiv (J j) ℝ).symm
      (fun k => mixedJetAmbientPoint U b o z ⟨j, (), k⟩) =
      normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z j) ())) := by
    have hv : (fun k => mixedJetAmbientPoint U b o z ⟨j, (), k⟩) =
        (EuclideanSpace.equiv (J j) ℝ) (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z j) ()))) := by
      funext k
      rfl
    rw [hv, ContinuousLinearEquiv.symm_apply_apply]
  funext a
  rcases a with ⟨j, i | i⟩ <;>
    dsimp only [allocatedFullAmbientSiteCoordinates, allocatedFullMixedSiteValue] <;>
    rw [hp, mixedRealCoordinates_integer] <;> rfl

theorem allocatedFullAmbientSiteCoordinates_lipschitz (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith (K * ∑ j, C j * Fintype.card (J j))
      (allocatedFullAmbientSiteCoordinates (R := R) U b o) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro a
  let pz := mixedRealCoordinates (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    ((EuclideanSpace.equiv (J a.1) ℝ).symm (fun k => z ⟨a.1, (), k⟩))
  let pw := mixedRealCoordinates (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    ((EuclideanSpace.equiv (J a.1) ℝ).symm (fun k => w ⟨a.1, (), k⟩))
  have hout : dist (Sum.elim pz.1 pz.2 a.2) (Sum.elim pw.1 pw.2 a.2) ≤ dist pz pw := by
    rcases a.2 with i | i
    · exact (dist_le_pi_dist pz.1 pw.1 i).trans (le_max_left _ _)
    · exact (dist_le_pi_dist pz.2 pw.2 i).trans (le_max_right _ _)
  have hrow := ((mixedRealCoordinates_lipschitz (euclideanSubspace (U a.1)) (b a.1) (o a.1) (hC a.1)).comp
    (euclideanFromCoordinates_lipschitz (D := J a.1))).dist_le_mul
      (fun k => z ⟨a.1, (), k⟩) (fun k => w ⟨a.1, (), k⟩)
  have hin : dist (fun k => z ⟨a.1, (), k⟩) (fun k => w ⟨a.1, (), k⟩) ≤ dist z w :=
    (dist_pi_le_iff dist_nonneg).mpr (fun k => dist_le_pi_dist z w ⟨a.1, (), k⟩)
  have hc : C a.1 * Fintype.card (J a.1) ≤ ∑ j, C j * Fintype.card (J j) :=
    Finset.single_le_sum (f := fun j => C j * Fintype.card (J j))
      (fun _ _ => by positivity) (Finset.mem_univ a.1)
  have hd : dist (Sum.elim pz.1 pz.2 a.2) (Sum.elim pw.1 pw.2 a.2) ≤
      ((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w :=
    (hout.trans hrow).trans ((mul_le_mul_of_nonneg_left hin (NNReal.coe_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) dist_nonneg))
  change |Sum.elim pz.1 pz.2 a.2 / R a.1 - Sum.elim pw.1 pw.2 a.2 / R a.1| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (hR a.1)]
  calc
    _ ≤ (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) / R a.1 :=
      div_le_div_of_nonneg_right hd (hR a.1).le
    _ = (R a.1)⁻¹ * (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) := by ring
    _ ≤ (K : ℝ) * (((∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ) * dist z w) :=
      mul_le_mul_of_nonneg_right (hK a.1) (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d] (r : ℝ≥0) (hr : 0 < r)

local notation "single" => (fun _ : Fin m => Unit)
local notation "quarter" => (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := Q) U o b d quarter

noncomputable def allocatedBufferedSiteChartFactor (f : (LayerSamplerAxis I n → ℝ) → ℂ) :
    EuclideanJetLayers U single → ℂ :=
  restrictedComplexChartDensity chart region 1 (fun z =>
    allocatedBufferedMixedSiteFactor B U b S r hr f (fun j => mixedArrayRegroup _ _ _ (z.1 j) ()))

theorem allocatedBufferedSiteChartFactor_norm_le
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (hf : ∀ v, ‖f v‖ ≤ 1)
    (y : EuclideanJetLayers U single) : ‖allocatedBufferedSiteChartFactor B U b S o hb bW d r hr f y‖ ≤ 1 :=
  restrictedComplexChartDensity_norm_le chart region
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) _ zero_le_one
    (fun _ => allocatedBufferedMixedSiteFactor_norm_le B U b S r hr f hf _) y

theorem allocatedBufferedSiteChartFactor_measurable
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (hf1 : ∀ v, ‖f v‖ ≤ 1) :
    Measurable (allocatedBufferedSiteChartFactor B U b S o hb bW d r hr f) := by
  apply mixedCoveredJet_restrictedComplexDensity_measurable U o b hb bW d quarter
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
  let : ∀ j, BorelSpace ((I j → ℝ) × (Fin (n j) → ℤ)) := fun _ => inferInstance
  let : BorelSpace (∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) := Pi.borelSpace
  apply (allocatedBufferedMixedSiteFactor_continuous B U b S r hr f hf hf1).measurable.comp
  change Measurable (fun z : MixedCoveredJetSource I single Q n d =>
    fun j => ((fun i => (z.1 j).1 i ()), (fun i => (z.1 j).2 i ())))
  fun_prop

theorem allocatedBufferedSiteChartFactor_enlarge
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (Ω : ∀ j, Unit → Set (EuclideanSpace ℝ (J j)))
    (hquarter : ∀ j t, standardLatticeClosedQuarterBox (J j) ⊆ Ω j t)
    (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j)) :
    allocatedBufferedSiteChartFactor B U b S o hb bW d r hr f =
      restrictedComplexChartDensity chart (mixedCoveredJetRegion U o b d Ω) 1 (fun z =>
        allocatedBufferedMixedSiteFactor B U b S r hr f (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())) := by
  apply restrictedComplexChartDensity_enlarge chart region _
    (mixedCoveredJetRegion_mono U o b d hquarter) (mixedCoveredJetChart_injOn U o b hb bW d Ω hΩ)
  intro z hz
  exact allocatedBufferedMixedSiteFactor_nonzero_mem_quarter B U b S r hr f hR o d z hz C hC hchart hbudget

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "grid" => allocatedGridAxis (I := I) U b S.value

theorem allocatedBufferedSiteChartFactor_apply
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (z : MixedCoveredJetSource I jets Q n d)
    (s : Finset α) (hs : mixedCoveredBooleanSiteValue d z s ∈ region)
    (hbox : ∀ a, |allocatedFullMixedSiteValue (R := R) U b (mixedBooleanSiteValue z.1 s) a| ≤ (r : ℝ)) :
    allocatedBufferedSiteChartFactor B U b S o hb bW d r hr f
        (coveredBooleanSiteValue U (mixedCoveredJetChart U o b hb bW d z) s) =
      f (allocatedIdealSiteCoordinates B U b S ((coefficientJetAxisSplit jets I n grid z.1).2) s) := by
  rw [← mixedCoveredBooleanSiteValue_chart U o b hb bW d z s]
  rw [allocatedBufferedSiteChartFactor, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hs,
    Complex.ofReal_one, one_mul]
  change allocatedBufferedMixedSiteFactor B U b S r hr f (mixedBooleanSiteValue z.1 s) = _
  rw [allocatedBufferedMixedSiteFactor_eq B U b S r hr f _ hbox,
    allocatedIdealSiteCoordinates_mixed_value]

theorem allocatedBufferedSiteChartFactor_product
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ) (z : MixedCoveredJetSource I jets Q n d)
    (hs : ∀ s, mixedCoveredBooleanSiteValue d z s ∈ region)
    (hbox : ∀ s a, |allocatedFullMixedSiteValue (R := R) U b (mixedBooleanSiteValue z.1 s) a| ≤ (r : ℝ)) :
    (∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f s)
      (coveredBooleanSiteValue U (mixedCoveredJetChart U o b hb bW d z) s)) =
      ∏ s, f s (allocatedIdealSiteCoordinates B U b S ((coefficientJetAxisSplit jets I n grid z.1).2) s) := by
  exact Finset.prod_congr rfl (fun s _ => allocatedBufferedSiteChartFactor_apply B U b S o hb bW d r hr
    (f s) z s (hs s) (hbox s))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped NNReal

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

def singleSiteFromLayered (v : (Σ j, J j) → ℝ) :
    JetAmbientIndex (fun _ : Fin m => Unit) J → ℝ := fun a => v ⟨a.1, a.2.2⟩

theorem singleSiteFromLayered_lipschitz : LipschitzWith 1 (singleSiteFromLayered (J := J)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  exact dist_le_pi_dist v w ⟨a.1, a.2.2⟩

variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

theorem allocatedFullAmbientSiteCoordinates_layered_point
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    allocatedFullAmbientSiteCoordinates (R := R) U b o
      (singleSiteFromLayered (fun a : Σ j, J j =>
        normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1) (orthonormalMixedChart (o a.1) (w a.1)) a.2)) =
      allocatedFullMixedSiteValue (R := R) U b w := by
  let z := fun j => ((fun i (_ : Unit) => (w j).1 i), (fun i (_ : Unit) => (w j).2 i))
  change allocatedFullAmbientSiteCoordinates (R := R) U b o (mixedJetAmbientPoint U b o z) = _
  rw [allocatedFullAmbientSiteCoordinates_point]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S))

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "rows" => (fun j : Fin m => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit jets I n grid

theorem allocatedSiteBox_full_site_bound (hσ1 : ∀ j, σ j ≤ 1)
    (z : ∀ j, (I j → jets j → ℝ) × (Fin (n j) → jets j → ℤ))
    (hz : allocatedGridJetDensity B U b hR hσ S x u v rows
      (fun a => coefficientJetAxisEquiv jets I n z a.val) ≠ 0)
    (hsites : ∀ s a, |allocatedIdealSiteCoordinates B U b S (split z).2 s a| ≤ 2 * idealSiteBoxRadius α m) :
    ∀ s a, |allocatedFullMixedSiteValue (R := R) U b (mixedBooleanSiteValue z s) a| ≤
      allocatedFullSiteRadius (G := G) B α := by
  intro s a
  rcases a with ⟨j, i | i⟩
  · apply le_trans _ (allocatedFullSiteRadius_dominates (G := G) B α j)
    change |(mixedBooleanSiteValue z s j).1 i / R j| ≤ _
    rw [mixedBooleanSiteValue_real, ← realBoundedSiteReconstruction_div]
    apply realBoundedSiteReconstruction_bound _ _ (allocatedSiteJetSize_nonneg B α j)
    intro t
    rw [abs_div, abs_of_pos (hR j)]
    exact (div_le_iff₀ (hR j)).mpr
      ((allocatedSiteBox_mixed_coordinate_bounds B U b hR hσ S x u v hσ1 z hz hsites j t).1 i)
  · apply le_trans _ (allocatedFullSiteRadius_dominates (G := G) B α j)
    change |((mixedBooleanSiteValue z s j).2 i : ℝ) / basisAxisScale (b j) i / R j| ≤ _
    rw [mixedBooleanSiteValue_integer, ← realBoundedSiteReconstruction_div,
      ← realBoundedSiteReconstruction_div]
    apply realBoundedSiteReconstruction_bound _ _ (allocatedSiteJetSize_nonneg B α j)
    intro t
    rw [abs_div, abs_of_pos (hR j)]
    exact (div_le_iff₀ (hR j)).mpr
      ((allocatedSiteBox_mixed_coordinate_bounds B U b hR hσ S x u v hσ1 z hz hsites j t).2 i)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalSingleSiteCommonCover
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem coefficientLayerArray_affineSample {I K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (x : Option K → I → ℝ) (j : Fin m) :
    coefficientLayerArray U j (affineSampleCoefficientArray U p hm x) =
      fun d => coefficients (substitute (affineParameterSubstitution x)
        (restrictCoefficients (U j) (p j) (hm j))) d.val := rfl

theorem coefficientSiteTorusMap_coverSample {I K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j) (x : Option K → I → ℝ) :
    coefficientSiteTorusMap U (fun s k => affineSite root difference s (some k))
      (affineCoefficientCoverSample U p hm D x) = affineCoveredSiteSample U root difference D p hm x := by
  funext j
  rw [affineCoefficientCoverSample, coefficientSiteTorusMap_mk]
  let v : VectorPolynomial K ℝ (U j) :=
    substitute (affineParameterSubstitution x) (restrictCoefficients (U j) (p j) (hm j))
  have hv : DegreeLE (1 : K → ℕ) (j.val + 1) v :=
    degreeLE_substitute_affine (affineParameterSubstitution x) (affineParameterSubstitution_degree x)
    (restrictCoefficients (U j) (p j) (hm j))
    (degreeLE_restrictCoefficients (U j) (p j) (hm j) (hp j))
  have he := siteEvaluation_bounded_coefficients
    (fun s k => affineSite root difference s (some k)) v hv
  rw [map_smul, coefficientLayerArray_affineSample, map_smul]
  exact congrArg (fun y : Finset (Fin q) → U j =>
    QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j)) ((D : ℝ)⁻¹ • y)) he.symm

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem root_coe_sum {A : Type*} [Fintype A] (a : A → ℝ) :
    ((∑ t, a t : ℝ) : UnitAddCircle) = ∑ t, (a t : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) a Finset.univ

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def coefficientAmbientRoot (root : K → ℤ)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) : (Σ j, J j) → UnitAddCircle :=
  fun a => ∑ e : BoundedCoefficientExponent K (a.1.val + 1),
    boundedSiteMatrix (a.1.val + 1) (fun _ : Unit => root) () e • z ⟨⟨a.1,e⟩,a.2⟩

noncomputable def coefficientAmbientRootLip (m : ℕ) (root : K → ℤ) : ℝ≥0 :=
  ∑ j : Fin m, ∑ e : BoundedCoefficientExponent K (j.val + 1),
    ‖boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e‖₊

theorem coefficientAmbientRoot_lipschitz (root : K → ℤ) :
    LipschitzWith (coefficientAmbientRootLip m root) (coefficientAmbientRoot (J := J) root) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, i⟩
  change dist (∑ e, boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e • z ⟨⟨j,e⟩,i⟩)
    (∑ e, boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e • w ⟨⟨j,e⟩,i⟩) ≤ _
  calc
    _ ≤ ∑ e, dist
        (boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e • z ⟨⟨j,e⟩,i⟩)
        (boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e • w ⟨⟨j,e⟩,i⟩) :=
      dist_sum_sum_le _ _ _
    _ ≤ ∑ e, ‖boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e‖ * dist z w := by
      apply Finset.sum_le_sum
      intro e _
      rw [dist_eq_norm, ← smul_sub]
      exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using dist_le_pi_dist z w ⟨⟨j,e⟩,i⟩) (norm_nonneg _))
    _ = (∑ e, ‖boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e‖) * dist z w :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      simpa only [coefficientAmbientRootLip, NNReal.coe_sum, coe_nnnorm] using
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin m => ∑ e : BoundedCoefficientExponent K (j.val + 1),
            ‖boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ j))

omit [∀ j, Fintype (J j)] in
theorem coefficientAmbientRoot_mk (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (y : CoefficientArray (K := K) U) (a : Σ j, J j) :
    coefficientAmbientRoot root
      (coefficientAmbientTorus U (QuotientAddGroup.mk' (coefficientIntegerLattice U) y)) a =
      ((∑ e : BoundedCoefficientExponent K (a.1.val + 1),
        (boundedSiteMatrix (a.1.val + 1) (fun _ : Unit => root) () e : ℝ) *
          (y ⟨a.1,e⟩).val a.2 : ℝ) : UnitAddCircle) := by
  simp only [coefficientAmbientRoot, coefficientAmbientTorus_mk]
  rw [root_coe_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

omit [∀ j, Fintype (J j)] in
theorem coefficientAmbientRoot_sample {X : Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j) (z : Option K × X → ℤ) :
    coefficientAmbientRoot root (coefficientAmbientTorus U
      (affineCoefficientCoverSample U poly hm d (fun k x => (z (k,x) : ℝ)))) =
      physicalGridFactorInput d poly (physicalAffineSite root z) := by
  let b : Option K → X → ℝ := fun k x => (z (k,x) : ℝ)
  have hpoint : (fun x => MvPolynomial.aeval (fun k => (root k : ℝ))
      (affineParameterSubstitution b x)) = physicalAffineSite root z := by
    funext x
    rw [affineParameterSubstitution_eval]
    simp [physicalAffineSite, integerSiteValue, Fintype.sum_option, Finset.sum_apply,
      zsmul_eq_mul, mul_comm, b]
  funext a
  rcases a with ⟨j, i⟩
  have hv := degreeLE_substitute_affine (affineParameterSubstitution b)
    (affineParameterSubstitution_degree b) (poly j) (hp j)
  have he := congrFun (congrFun (siteEvaluation_bounded_coefficients
    (fun _ : Unit => root) (substitute (affineParameterSubstitution b) (poly j)) hv) ()) i
  change eval (fun k => (root k : ℝ))
      (substitute (affineParameterSubstitution b) (poly j)) i =
    (∑ e : BoundedCoefficientExponent K (j.val + 1),
      (boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e : ℝ) •
        coefficients (substitute (affineParameterSubstitution b) (poly j)) e.val) i at he
  rw [eval_substitute, hpoint] at he
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [affineCoefficientCoverSample, coefficientAmbientRoot_mk]
  change ((∑ e : BoundedCoefficientExponent K (j.val + 1),
    (boundedSiteMatrix (j.val + 1) (fun _ : Unit => root) () e : ℝ) *
      ((d : ℝ)⁻¹ * (affineSampleCoefficientArray U poly hm b ⟨j,e⟩).val i) : ℝ) : UnitAddCircle) =
    ((eval (physicalAffineSite root z) (poly j) i / d : ℝ) : UnitAddCircle)
  simp only [affineSampleCoefficientArray_val]
  congr 1
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem boundedCoefficientJetMatrix_empty {α K : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ)
    (e : VectorPolynomial.BoundedCoefficientExponent K h) :
    boundedCoefficientJetMatrix root D h (fun _ : Unit => ∅) () e =
      VectorPolynomial.boundedSiteMatrix h (fun _ : Unit => root) () e := by
  simp [boundedCoefficientJetMatrix, boundedDegreeIntegerJetMatrix,
    boundedCoefficientIntegerExponentEquiv, integerJetMatrix, booleanCoefficient,
    integerAffineCube, VectorPolynomial.boundedSiteMatrix, MvPolynomial.eval_monomial]

namespace VectorPolynomial

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem coefficientAmbientRoot_eq_emptyJet {α : Type*} [Fintype α] [DecidableEq α]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (t : CoefficientTorus (K := K) U) :
    coefficientAmbientRoot root (coefficientAmbientTorus U t) =
      fun a => coveredJetAmbientTorus U 1
        (euclideanCoefficientJetMap U root D (fun _ (_ : Unit) => ∅) t)
        ⟨a.1, (), a.2⟩ := by
  funext a
  simp only [coefficientAmbientRoot, coveredJetAmbientTorus_coefficient,
    Nat.cast_one, one_mul, boundedCoefficientJetMatrix_empty]

theorem coefficientAmbientRoot_eq_oneSiteJet
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ)
    (t : CoefficientTorus (K := K) U) :
    coefficientAmbientRoot root (coefficientAmbientTorus U t) =
      fun a => coveredJetAmbientTorus U 1
        (euclideanCoefficientJetMap U root (0 : Matrix Empty K ℤ)
          (fun _ (_ : Unit) => ∅) t) ⟨a.1, (), a.2⟩ :=
  coefficientAmbientRoot_eq_emptyJet U root (0 : Matrix Empty K ℤ) t

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S))

noncomputable def allocatedOriginalSamplePhysicalMixedValue
    (j : Fin m) : (I j → ℝ) × (Fin (n j) → ℤ) :=
  mixedArrayRegroup (I j) (Fin (n j)) Unit
    (canonicalCoefficientJetArrays
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (fun (_ : Fin m) (_ : Unit) => (∅ : Finset Empty)) sample j) ()

theorem allocatedOriginalSamplePhysicalMixedValue_real (j : Fin m) (i : I j) :
    (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y j).1 i =
      MvPolynomial.eval (fun v =>
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y v : ℝ))
        (monomialArrayPolynomial Subtype.val ((sample j).1 i)) := by
  rw [monomialArrayPolynomial_eval]
  change (∑ d, (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (j.val + 1) (fun _ : Unit => ∅) () d : ℝ) * (sample j).1 i d) = _
  apply Finset.sum_congr rfl
  intro d _
  rw [boundedCoefficientJetMatrix_empty]
  simp only [boundedSiteMatrix, Finsupp.prod, Int.cast_prod, Int.cast_pow]
  exact mul_comm _ _

theorem allocatedOriginalSamplePhysicalMixedValue_integer (j : Fin m) (i : Fin (n j)) :
    (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y j).2 i =
      MvPolynomial.eval (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (∑ d, MvPolynomial.monomial d.val ((sample j).2 i d)) := by
  simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  change (∑ d, boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y)
      (j.val + 1) (fun _ : Unit => ∅) () d * (sample j).2 i d) = _
  apply Finset.sum_congr rfl
  intro d _
  rw [boundedCoefficientJetMatrix_empty]
  exact mul_comm _ _

theorem allocatedOriginalSamplePhysicalMixedValue_integer_cast
    (j : Fin m) (i : Fin (n j)) :
    ((allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y j).2 i : ℝ) =
      MvPolynomial.eval (fun v =>
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y v : ℝ))
        (monomialArrayPolynomial Subtype.val (fun d => ((sample j).2 i d : ℝ))) := by
  rw [allocatedOriginalSamplePhysicalMixedValue_integer]
  simp only [monomialArrayPolynomial, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X K : Type*} [Fintype X] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def frozenAmbientRootObservable
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (root : K → ℤ)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) : ℂ :=
  W.frozenTorus residue center (coefficientAmbientRoot root z)

theorem norm_frozenAmbientRootObservable_le
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (root : K → ℤ)
    (z : CoefficientAmbientIndex K J → UnitAddCircle) :
    ‖W.frozenAmbientRootObservable residue center root z‖ ≤ 1 :=
  W.norm_frozenTorus_le _ _ _

theorem frozenAmbientRootObservable_lipschitz
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (root : K → ℤ) :
    LipschitzWith (L * coefficientAmbientRootLip m root)
      (W.frozenAmbientRootObservable residue center root) :=
  (W.frozenTorus_lipschitz residue center).comp (coefficientAmbientRoot_lipschitz root)

theorem frozenAmbientRootObservable_sample
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (root : K → ℤ)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j) (z : Option K × X → ℤ) :
    W.frozenAmbientRootObservable residue center root (coefficientAmbientTorus U
      (affineCoefficientCoverSample U poly hm W.cover (fun k x => (z (k,x) : ℝ)))) =
      W.frozenTorus residue center (physicalGridFactorInput W.cover poly (physicalAffineSite root z)) := by
  unfold frozenAmbientRootObservable
  rw [coefficientAmbientRoot_sample U root W.cover poly hp hm]

noncomputable def rootResidue (modulus : ℕ) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => modulus)) : X → ZMod modulus :=
  fun x => r (none,x) + ∑ k, (root k : ZMod modulus) * r (some k,x)

omit [Fintype X] in
theorem integerPhysicalSite_residue (modulus : ℕ) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => modulus)) (z : Option K × X → ℤ)
    (hz : columnResiduePattern (fun _ : X => modulus) z = r) :
    (fun x => (integerPhysicalSite root z x : ZMod modulus)) = rootResidue modulus root r := by
  funext x
  simp only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul, rootResidue]
  congr 1
  · exact congrFun hz (none,x)
  · apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun t => (root k : ZMod modulus) * t) (congrFun hz (some k,x))

theorem frozenSpatialEval_integerPhysicalSite_of_residue
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => W.modulus)) (z : Option K × X → ℤ)
    (hz : columnResiduePattern (fun _ : X => W.modulus) z = r) :
    W.frozenSpatialEval center poly (integerPhysicalSite root z) =
      W.frozenTorus (rootResidue W.modulus root r) center
        (physicalGridFactorInput W.cover poly (physicalAffineSite root z)) := by
  simp only [frozenSpatialEval, integerPhysicalSite_cast_apply,
    integerPhysicalSite_residue W.modulus root r z hz]

theorem selected_weighted_frozenSpatialEval_root_eq
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => W.modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => W.modulus) {r} V z)
    (weight : (Option K × X → ℤ) → ℂ) :
    (∑' z : Option K × X → ℤ,
      ((selectedResidueSmoothPMF (fun _ => W.modulus) {r} V hV hZ z).toReal : ℂ) *
        (weight z * W.frozenSpatialEval center poly (integerPhysicalSite root z))) =
      ∑' z : Option K × X → ℤ,
        ((selectedResidueSmoothPMF (fun _ => W.modulus) {r} V hV hZ z).toReal : ℂ) *
          (weight z * W.frozenTorus (rootResidue W.modulus root r) center
            (physicalGridFactorInput W.cover poly (physicalAffineSite root z))) := by
  apply tsum_congr
  intro z
  by_cases hz : columnResiduePattern (fun _ : X => W.modulus) z = r
  · rw [W.frozenSpatialEval_integerPhysicalSite_of_residue center poly root r z hz]
  · have hweight : (selectedResidueSmoothPMF (fun _ => W.modulus) {r} V hV hZ z).toReal = 0 := by
      rw [selectedResidueSmoothPMF_toReal]
      simp only [selectedResidueSmoothWeight, Finset.mem_singleton, hz, ite_false, zero_div]
    simp only [hweight, Complex.ofReal_zero, zero_mul]

theorem selected_frozenSpatialEval_root_eq
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => W.modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => W.modulus) {r} V z) :
    (∑' z : Option K × X → ℤ,
      ((selectedResidueSmoothPMF (fun _ => W.modulus) {r} V hV hZ z).toReal : ℂ) *
        W.frozenSpatialEval center poly (integerPhysicalSite root z)) =
      ∑' z : Option K × X → ℤ,
        ((selectedResidueSmoothPMF (fun _ => W.modulus) {r} V hV hZ z).toReal : ℂ) *
          W.frozenTorus (rootResidue W.modulus root r) center
            (physicalGridFactorInput W.cover poly (physicalAffineSite root z)) := by
  simpa only [one_mul] using
    W.selected_weighted_frozenSpatialEval_root_eq center poly root r V hV hZ (fun _ => 1)

theorem selected_density_frozenSpatialEval_root_eq
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => W.modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => W.modulus) {r} V z)
    (D : (Option K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass (fun _ => W.modulus) {r} V D) :
    (∑' z : Option K × X → ℤ,
      ((selectedResidueDensityPMF (fun _ => W.modulus) {r} V hV hZ D hD0 hD z).toReal : ℂ) *
        W.frozenSpatialEval center poly (integerPhysicalSite root z)) =
      ∑' z : Option K × X → ℤ,
        ((selectedResidueDensityPMF (fun _ => W.modulus) {r} V hV hZ D hD0 hD z).toReal : ℂ) *
          W.frozenTorus (rootResidue W.modulus root r) center
            (physicalGridFactorInput W.cover poly (physicalAffineSite root z)) := by
  rw [selectedResidueDensityPMF_complexMean, selectedResidueDensityPMF_complexMean,
    W.selected_weighted_frozenSpatialEval_root_eq center poly root r V hV hZ (fun z => (D z : ℂ))]

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem monomialArrayPolynomial_eval_normalized_input
    {C K : Type*} [Fintype C] (e : C → K →₀ ℕ) (a : C → ℝ)
    (scale x : K → ℝ) (hscale : ∀ k, scale k ≠ 0) :
    MvPolynomial.eval (fun k => x k / scale k)
      (monomialArrayPolynomial e (fun c => a c * monomialScale scale (e c))) =
    MvPolynomial.eval x (monomialArrayPolynomial e a) := by
  have hm (c : C) : monomialScale scale (e c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (hscale k))
  have h := monomialArrayPolynomial_rescale e
    (fun c => a c * monomialScale scale (e c)) scale (fun k => x k / scale k)
    1 one_ne_zero hscale
  simpa only [one_mul, div_one, mul_div_cancel_right₀ _ (hm _),
    mul_div_cancel₀ _ (hscale _)] using h.symm

theorem monomialArrayPolynomial_eval_div_coefficients
    {C K : Type*} [Fintype C] (e : C → K →₀ ℕ) (a : C → ℝ) (x : K → ℝ) (H : ℝ) :
    MvPolynomial.eval x (monomialArrayPolynomial e (fun c => a c / H)) =
      MvPolynomial.eval x (monomialArrayPolynomial e a) / H := by
  simp only [monomialArrayPolynomial_eval, Finset.sum_div, div_mul_eq_mul_div]

namespace VectorPolynomial
open Module
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "vars" => LayerSamplerVariables G I n B
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "sides" => allocatedPrincipalSides B U basis S

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S))

local notation "root" => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "physical" => allocatedOriginalSamplePhysicalMixedValue B U basis S sample x y

theorem allocatedSampleNormalizedCoefficients_eval_physical (a : LayerSamplerAxis I n) :
    MvPolynomial.eval (fun k => (root k : ℝ) / layerSamplerBox B U basis S k)
      (monomialArrayPolynomial Subtype.val
        (allocatedSampleNormalizedCoefficients B U basis S sample a)) / R a.1 =
      allocatedFullMixedSiteValue (R := R) U basis physical a := by
  have hscale (k : vars) : layerSamplerBox B U basis S k ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k)).ne'
  rcases a with ⟨j, i | i⟩
  · have hc : allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inl i⟩ =
        fun d => (sample j).1 i d * monomialScale (layerSamplerBox B U basis S) d.val :=
      funext (allocatedSampleNormalizedCoefficients_continuous B U basis S sample j i)
    rw [hc]
    dsimp only [layerSamplerDegree]
    erw [monomialArrayPolynomial_eval_normalized_input _ _ _ _ hscale]
    change _ = (physical j).1 i / R j
    rw [allocatedOriginalSamplePhysicalMixedValue_real]
    rfl
  · have hc : allocatedSampleNormalizedCoefficients B U basis S sample ⟨j, .inr i⟩ =
        fun d => ((sample j).2 i d : ℝ) * monomialScale (layerSamplerBox B U basis S) d.val /
          (basisAxisScale (basis j) i : ℝ) :=
      funext (allocatedSampleNormalizedCoefficients_integer B U basis S sample j i)
    rw [hc]
    dsimp only [layerSamplerDegree]
    erw [monomialArrayPolynomial_eval_div_coefficients,
      monomialArrayPolynomial_eval_normalized_input _ _ _ _ hscale]
    change _ = ((physical j).2 i : ℝ) / basisAxisScale (basis j) i / R j
    rw [allocatedOriginalSamplePhysicalMixedValue_integer_cast]
    rfl

theorem allocatedPrincipalSides_not_short (a : Active)
    (p : B a.val × Fin (layerSamplerDegree I n a.val)) :
    sides ⟨a.val,p⟩ = S.value := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · rfl
  · exact allocatedPrincipalSides_active B U basis S j i (Nat.lt_of_not_ge ha) p.1 p.2

theorem allocatedOriginalSampleSliceInput_physical :
    allocatedOriginalSampleSliceInput B U basis S x (principalAxisRestrict short y)
      (fun _ _ => 0) (fun _ _ => 1)
      (fun j : Input => (y ⟨j.1.val,j.2⟩ none : ℝ) / S.value) =
      fun k => (root k : ℝ) / layerSamplerBox B U basis S k := by
  funext k
  rcases k with g | ⟨a,b,i⟩
  · simp [allocatedOriginalSampleSliceInput, allocatedPhysicalCubeRoot, layerSamplerBox,
      layerSamplerSides, heterogeneousSamplerSides]
  · by_cases ha : short a
    · simp only [allocatedOriginalSampleSliceInput, ha, ↓reduceDIte,
        principalAxisRestrict, allocatedPhysicalCubeRoot, zero_add, Sum.elim_inr]
      rfl
    · simp only [allocatedOriginalSampleSliceInput, ha, ↓reduceDIte,
        zero_add, one_mul, allocatedPhysicalCubeRoot, Sum.elim_inr]
      change _ / (S.value : ℝ) = _ / (sides ⟨a,b,i⟩ : ℝ)
      exact congrArg (fun l : ℕ => (y ⟨a,b,i⟩ none : ℝ) / (l : ℝ))
        (allocatedPrincipalSides_not_short B U basis S ⟨a,ha⟩ (b,i)).symm

theorem allocatedOriginalSampleFullSliceMap_physical :
    allocatedOriginalSampleFullSliceMap B U basis S x (principalAxisRestrict short y)
      (fun _ _ => 0) (fun _ _ => 1) sample
      (fun j : Input => (y ⟨j.1.val,j.2⟩ none : ℝ) / S.value) =
      fun o : Output => allocatedFullMixedSiteValue (R := R) U basis physical o.1.val := by
  funext o
  rw [allocatedOriginalSampleFullSliceMap_eq_eval, allocatedOriginalSampleSliceInput_physical]
  exact allocatedSampleNormalizedCoefficients_eval_physical B U basis S sample x y o.1.val

omit y in
theorem allocatedOriginalSampleFullSliceMap_physical_join
    (u : PrincipalAxisTuples (α := Empty) short sides)
    (v : PrincipalAxisTuples (α := Empty) (fun a => ¬short a) sides) :
    allocatedOriginalSampleFullSliceMap B U basis S x u
      (fun _ _ => 0) (fun _ _ => 1) sample
      (fun j : Input => (v j none : ℝ) / S.value) =
      fun o : Output => allocatedFullMixedSiteValue (R := R) U basis
        (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x
          (principalAxisJoin short u v)) o.1.val := by
  have h := allocatedOriginalSampleFullSliceMap_physical B U basis S sample x
    (principalAxisJoin short u v)
  rw [principalAxisRestrict_join_left] at h
  have hv : (fun j : Input =>
      (principalAxisJoin short u v ⟨j.1.val,j.2⟩ none : ℝ) / S.value) =
      (fun j : Input => (v j none : ℝ) / S.value) := by
    funext j
    simp only [principalAxisJoin, j.1.property, ↓reduceDIte]
  rw [hv] at h
  exact h

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {K : Type*} [Fintype K] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)]
variable [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))

theorem coefficientOneSiteJet_measurePreserving (root : K → ℤ) :
    MeasurePreserving (euclideanCoefficientJetMap U root (0 : Matrix Empty K ℤ)
      (fun _ (_ : Unit) => ∅)) μ haar := by
  apply euclideanCoefficientJetMap_measurePreserving U root (0 : Matrix Empty K ℤ)
    1 one_ne_zero ?_ (fun _ (_ : Unit) => ∅) ?_ ?_ μ ν
  · intro v hv
    refine ⟨0, ?_⟩
    exact Subsingleton.elim _ _
  · intro j a b hab
    exact Subsingleton.elim _ _
  · intro j a
    simp

theorem coefficientAmbientRoot_haar_integral (root : K → ℤ)
    (f : ((Σ j, J j) → UnitAddCircle) → ℂ) (hf : Measurable f) :
    (∫ x, f (coefficientAmbientRoot root (coefficientAmbientTorus U x)) ∂μ) =
      ∫ y, f (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩) ∂haar := by
  let jet := euclideanCoefficientJetMap U root (0 : Matrix Empty K ℤ)
    (fun _ (_ : Unit) => ∅)
  have hp := coefficientOneSiteJet_measurePreserving U μ ν root
  have hm : Measurable (fun y : EuclideanJetLayers U (fun _ => Unit) =>
      f (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩)) := by
    apply hf.comp
    apply Measurable.of_eval
    intro a
    exact ((continuous_apply (⟨a.1, (), a.2⟩ : JetAmbientIndex (fun _ : Fin m => Unit) J)).comp
      (coveredJetAmbientTorus_continuous (O := fun _ : Fin m => Unit) U 1)).measurable
  have hm' : AEStronglyMeasurable (fun y : EuclideanJetLayers U (fun _ => Unit) =>
      f (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩))
      (Measure.map jet μ) := by
    rw [hp.map_eq]
    exact hm.aestronglyMeasurable
  have he := (integral_map hp.measurable.aemeasurable hm').symm
  rw [hp.map_eq] at he
  simpa only [Function.comp_def, jet, ← coefficientAmbientRoot_eq_oneSiteJet U root] using he

namespace NormalizedPolynomialTwist

variable {X : Type*} [Fintype X] {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def frozenSingleSiteHaarReference
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) : ℂ :=
  ∫ y, W.frozenTorus residue center
    (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩) ∂haar

omit [∀ j, (ν j).IsAddLeftInvariant] in
theorem frozenSingleSiteHaarReference_integrable
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) :
    Integrable (fun y : EuclideanJetLayers U (fun _ => Unit) =>
      W.frozenTorus residue center
        (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩)) haar := by
  have : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure haar := Measure.pi.instIsProbabilityMeasure _
  apply Integrable.of_bound _ 1 (ae_of_all _ (fun _ => W.norm_frozenTorus_le _ _ _))
  apply Continuous.aestronglyMeasurable
  apply (W.frozenTorus_lipschitz residue center).continuous.comp
  apply continuous_pi
  intro a
  exact (continuous_apply (⟨a.1, (), a.2⟩ : JetAmbientIndex (fun _ : Fin m => Unit) J)).comp
    (coveredJetAmbientTorus_continuous (O := fun _ : Fin m => Unit) U 1)

omit [∀ j, (ν j).IsAddLeftInvariant] in
theorem norm_frozenSingleSiteHaarReference_le
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) :
    ‖W.frozenSingleSiteHaarReference U ν residue center‖ ≤ 1 := by
  have : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure haar := Measure.pi.instIsProbabilityMeasure _
  exact (norm_integral_le_of_norm_le_const (ae_of_all haar
    (fun _ => W.norm_frozenTorus_le residue center _))).trans_eq (by simp)

omit [∀ j, (ν j).IsAddLeftInvariant] in
theorem frozenSingleSiteHaarReference_lipschitz
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) :
    LipschitzWith L (W.frozenSingleSiteHaarReference U ν residue) := by
  have : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure haar := Measure.pi.instIsProbabilityMeasure _
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  exact probability_integral_approximation haar _ _
    (W.frozenSingleSiteHaarReference_integrable U ν residue x)
    (W.frozenSingleSiteHaarReference_integrable U ν residue y)
    (fun z => W.frozenTorus_spatial_error residue x y _)

theorem frozenAmbientRootObservable_integral
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (root : K → ℤ) :
    (∫ x, W.frozenAmbientRootObservable residue center root
      (coefficientAmbientTorus U x) ∂μ) =
      W.frozenSingleSiteHaarReference U ν residue center :=
  coefficientAmbientRoot_haar_integral U μ ν root _
    (W.frozenTorus_lipschitz residue center).continuous.measurable

end NormalizedPolynomialTwist

theorem exists_normalizedTwist_singleSite_haar_sampling (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X K : Type*}
    [Fintype X] [DecidableEq X] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] {P : ℝ},
    0 ≤ P → (Fintype.card X : ℝ) ≤ P →
    (Fintype.card (Option K × X) : ℝ) ≤ P →
    ∀ (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
    (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
    ∀ (_hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L),
    (W.cover : ℝ) ≤ Real.exp P → (W.modulus : ℝ) ≤ Real.exp P →
    ∀ {Rrank ρ ε : ℝ}, 0 < ρ → 0 < ε → 1 / ρ ≤ Real.exp P → 1 / ε ≤ Real.exp P →
    ∀ (H : X → ℝ), (∀ k, Real.exp ((P + A) ^ A) ≤ H k) →
    (∀ j, HasLayerSamplingRank (j.val + 1) H Rrank (U j) (poly j)) →
    Real.exp ((P + A) ^ A) ≤ Rrank →
    ∀ (width : Option K × X → ℝ) (hwidth : ∀ z, 0 < width z),
    (∀ z, ρ * H z.2 ≤ width z) →
    ∀ (root : K → ℤ)
    (r : ColumnResiduePattern (Option K) X (fun _ => W.modulus))
    (center : X → ℝ) {η Q : ℝ},
    0 < η → 0 ≤ Q → (Fintype.card (CoefficientAmbientIndex K J) : ℝ) ≤ Q →
    ((L * coefficientAmbientRootLip m root : ℝ≥0) : ℝ) ≤ Real.exp Q →
    η⁻¹ ≤ Real.exp Q → Real.exp ((2 * Q + 2) ^ 4) ≤ Real.exp P →
    Real.exp (2 * Q * (2 * Q + 2) ^ 4) ≤ Real.exp P →
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ => W.modulus) {r} width z,
      ‖(∑' z : Option K × X → ℤ,
        ((selectedResidueSmoothPMF (fun _ => W.modulus) {r} width hwidth hZ z).toReal : ℂ) *
          W.frozenSpatialEval center poly (integerPhysicalSite root z)) -
        W.frozenSingleSiteHaarReference U ν
          (NormalizedPolynomialTwist.rootResidue W.modulus root r) center‖ ≤ 2 * η + ε := by
  obtain ⟨A, hA, hs⟩ := exists_coefficient_ambient_cover_sampling m
  refine ⟨A, hA, ?_⟩
  intro X K _ _ _ J _ P hP hX hframe U _ _ _ μ _ _ ν _ _ poly hp hm
    periodCap coverCap L W hcover hmodulus Rrank ρ ε hρ hε hρP hεP
    H hsize hrank hR width hwidth hwide root r center η Q hη hQ hdim hLQ hηQ hfreq hmass
  let residue := NormalizedPolynomialTwist.rootResidue W.modulus root r
  obtain ⟨hZ, hcomp⟩ := hs hP hX hframe U μ poly hp hm W.cover W.cover_pos hcover
    (fun _ => W.modulus) (fun _ => W.modulus_pos) (Nat.cast_nonneg W.modulus) hmodulus
    hρ hε hρP hεP (fun _ => le_rfl) H hsize hrank hR {r} (Finset.singleton_nonempty r)
    width hwidth hwide (W.frozenAmbientRootObservable residue center root)
    (L * coefficientAmbientRootLip m root) 1
    (W.frozenAmbientRootObservable_lipschitz residue center root)
    (W.norm_frozenAmbientRootObservable_le residue center root)
    hη hQ hdim hLQ hηQ hfreq (by simpa only [NNReal.coe_one, mul_one] using hmass)
  refine ⟨hZ, ?_⟩
  rw [W.frozenAmbientRootObservable_integral U μ ν residue center root] at hcomp
  simp_rw [W.frozenAmbientRootObservable_sample residue center root U poly hp hm] at hcomp
  rw [W.selected_frozenSpatialEval_root_eq center poly root r width hwidth hZ]
  exact hcomp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped Classical NNReal

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

noncomputable def singleSiteIntegerCover (d : ℕ) :
    EuclideanJetLayers U (fun _ => Unit) →+ EuclideanJetLayers U (fun _ => Unit) where
  toFun y j t := quotientIntegerCover _ d (y j t)
  map_zero' := by ext j t; exact map_zero _
  map_add' x y := by ext j t; exact map_add _ _ _

theorem singleSiteIntegerCover_continuous (d : ℕ) :
    Continuous (singleSiteIntegerCover U d) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro t
  exact (quotientIntegerCover_continuous _ d).comp
    ((continuous_apply t).comp (continuous_apply j))

theorem singleSiteIntegerCover_surjective (d : ℕ) (hd : 0 < d) :
    Function.Surjective (singleSiteIntegerCover U d) := by
  intro y
  choose x hx using fun j t => quotientIntegerCover_surjective
    (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j))).toAddSubgroup d hd (y j t)
  exact ⟨x, funext fun j => funext fun t => hx j t⟩

theorem coveredJetAmbientTorus_singleSiteIntegerCover (d : ℕ)
    (y : EuclideanJetLayers U (fun _ => Unit)) :
    coveredJetAmbientTorus U 1 (singleSiteIntegerCover U d y) =
      coveredJetAmbientTorus U d y := by
  ext a
  simp only [coveredJetAmbientTorus, singleSiteIntegerCover, AddMonoidHom.coe_mk,
    quotientIntegerCover, nsmulAddMonoidHom_apply, one_nsmul]
  rfl

theorem physicalSingleSiteValue_product_projection
    {X : Type*} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (a d : ℕ) (ha : 0 < a) (u : X → ℝ) :
    singleSiteIntegerCover U a (physicalSingleSiteValue U (a * d) poly hm u) =
      physicalSingleSiteValue U d poly hm u := by
  have ha0 : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  ext j t
  cases t
  change quotientIntegerCover _ a (physicalSingleSiteValue U (a * d) poly hm u j ()) = _
  rw [physicalSingleSiteValue_eq_mk, physicalSingleSiteValue_eq_mk]
  change quotientIntegerCover _ a (QuotientAddGroup.mk' _ _) = QuotientAddGroup.mk' _ _
  rw [quotientIntegerCover_mk, smul_smul, Nat.cast_mul, mul_inv_rev]
  congr 1
  congr 1
  calc
    (a : ℝ) * ((d : ℝ)⁻¹ * (a : ℝ)⁻¹) =
        (d : ℝ)⁻¹ * ((a : ℝ) * (a : ℝ)⁻¹) := by ring
    _ = (d : ℝ)⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_one]

theorem physicalSingleSiteValue_divisor_projection
    {X : Type*} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (Q d : ℕ) (hQ : 0 < Q) (hd : d ∣ Q) (u : X → ℝ) :
    singleSiteIntegerCover U (Q / d) (physicalSingleSiteValue U Q poly hm u) =
      physicalSingleSiteValue U d poly hm u := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hQ
  have ha : 0 < Q / d := Nat.div_pos (Nat.le_of_dvd hQ hd) hdpos
  simpa only [Nat.div_mul_cancel hd] using
    physicalSingleSiteValue_product_projection U poly hm (Q / d) d ha u

theorem physicalSingleSiteValue_gridFactorInput
    {X : Type*} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (d : ℕ) (u : X → ℝ) :
    (fun a : Σ j, J j => coveredJetAmbientTorus U 1
      (physicalSingleSiteValue U d poly hm u) ⟨a.1, (), a.2⟩) =
      physicalGridFactorInput d poly u := by
  funext a
  change subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
    (1 • (euclideanSubspaceTorusEquiv (U a.1)).symm
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U a.1))
        (fun _ => (d : ℝ)⁻¹ • eval u
          (restrictCoefficients (U a.1) (poly a.1) (hm a.1)))))) a.2 = _
  rw [one_nsmul, AddEquiv.apply_symm_apply, subspaceAmbientTorus_mk]
  simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, eval_restrictCoefficients,
    physicalGridFactorInput, div_eq_mul_inv, mul_comm]

theorem physicalSingleSiteValue_commonCover_gridFactorInput
    {X : Type*} (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (Q d : ℕ) (hQ : 0 < Q) (hd : d ∣ Q) (u : X → ℝ) :
    (fun a : Σ j, J j => coveredJetAmbientTorus U (Q / d)
      (physicalSingleSiteValue U Q poly hm u) ⟨a.1, (), a.2⟩) =
      physicalGridFactorInput d poly u := by
  rw [← coveredJetAmbientTorus_singleSiteIntegerCover,
    physicalSingleSiteValue_divisor_projection U poly hm Q d hQ hd]
  exact physicalSingleSiteValue_gridFactorInput U poly hm d u

theorem singleSite_compactSpace_of_coefficientTorus {K : Type*} [Fintype K]
    [CompactSpace (CoefficientTorus (K := K) U)] :
    CompactSpace (EuclideanJetLayers U (fun _ => Unit)) := by
  let root : K → ℤ := 0
  let rows : ∀ _ : Fin m, Unit → Finset Empty := fun _ _ => ∅
  have hc := euclideanCoefficientJetMap_continuous U root (0 : Matrix Empty K ℤ) rows
  have hs : Function.Surjective (euclideanCoefficientJetMap U root (0 : Matrix Empty K ℤ) rows) := by
    apply euclideanCoefficientJetMap_surjective U root (0 : Matrix Empty K ℤ)
      1 one_ne_zero ?_ rows ?_ ?_
    · intro v hv
      exact ⟨0, Subsingleton.elim _ _⟩
    · intro j a b hab
      exact Subsingleton.elim _ _
    · intro j a
      simp [rows]
  have h := isCompact_univ.image hc
  rw [Set.image_univ, Set.range_eq_univ.mpr hs] at h
  exact ⟨h⟩

variable [CompactSpace (EuclideanJetLayers U (fun _ => Unit))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))

theorem singleSiteIntegerCover_measurePreserving (d : ℕ) (hd : 0 < d) :
    MeasurePreserving (singleSiteIntegerCover U d) haar haar := by
  let : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  let : IsProbabilityMeasure haar := Measure.pi.instIsProbabilityMeasure _
  let : ∀ j, (Measure.pi (fun _ : Unit => ν j)).IsAddLeftInvariant :=
    fun _ => Measure.pi.isAddLeftInvariant _
  let : Measure.IsAddLeftInvariant haar := Measure.pi.isAddLeftInvariant _
  let : Measure.IsAddHaarMeasure haar :=
    { toIsFiniteMeasureOnCompacts := ⟨fun s _ =>
        (measure_mono (Set.subset_univ s)).trans_lt (by simp)⟩
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := haar) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving (singleSiteIntegerCover_continuous U d)
    (singleSiteIntegerCover_surjective U d hd) rfl

theorem singleSiteIntegerCover_integral (d : ℕ) (hd : 0 < d)
    (f : EuclideanJetLayers U (fun _ => Unit) → ℂ)
    (hf : AEStronglyMeasurable f haar) :
    (∫ y, f (singleSiteIntegerCover U d y) ∂haar) = ∫ y, f y ∂haar := by
  have hp := singleSiteIntegerCover_measurePreserving U ν d hd
  have hf' : AEStronglyMeasurable f (Measure.map (singleSiteIntegerCover U d) haar) := by
    rwa [hp.map_eq]
  simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable hf').symm

namespace NormalizedPolynomialTwist

variable {X : Type*} [Fintype X] {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem frozenSingleSiteHaarReference_commonCover
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ)
    (Q : ℕ) (hQ : 0 < Q) (hcover : W.cover ∣ Q) :
    (∫ y, W.frozenTorus residue center
      (fun a => coveredJetAmbientTorus U (Q / W.cover) y ⟨a.1, (), a.2⟩) ∂haar) =
      W.frozenSingleSiteHaarReference U ν residue center := by
  have hd : 0 < Q / W.cover := Nat.div_pos (Nat.le_of_dvd hQ hcover) W.cover_pos
  have h := singleSiteIntegerCover_integral U ν (Q / W.cover) hd
    (fun y => W.frozenTorus residue center
      (fun a => coveredJetAmbientTorus U 1 y ⟨a.1, (), a.2⟩))
    (W.frozenSingleSiteHaarReference_integrable U ν residue center).aestronglyMeasurable
  simpa only [coveredJetAmbientTorus_singleSiteIntegerCover, frozenSingleSiteHaarReference]
    using h

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ConstantPolynomialSingleSiteRealization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped Classical NNReal

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem exists_constantPolynomial_singleSiteValue
    (Q : ℕ) (hQ : 0 < Q) (y : EuclideanJetLayers U (fun _ => Unit)) :
    ∃ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j),
      (∀ j, DegreeLE (1 : X → ℕ) 0 (poly j)) ∧
      ∀ u : X → ℝ, physicalSingleSiteValue U Q poly hm u = y := by
  have hQ0 : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ).ne'
  choose x hx using fun j => QuotientAddGroup.mk'_surjective
    (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j))).toAddSubgroup (y j ())
  let c : ∀ j, U j := fun j => (Q : ℝ) • euclideanSubspaceArrayEquiv (U j) (x j) ()
  let poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ) := fun j => monomial 0 (c j).val
  have hm : ∀ j e, coefficients (poly j) e ∈ U j := by
    intro j e
    by_cases he : e = 0
    · subst e
      simp [poly]
    · simp [poly, Ne.symm he]
  refine ⟨poly, hm, ?_, ?_⟩
  · intro j e he
    have he0 : e ≠ 0 := by
      intro h
      simp [h] at he
    simp [poly, Ne.symm he0]
  · intro u
    funext j t
    cases t
    rw [physicalSingleSiteValue_eq_mk]
    have hpoint : physicalEuclideanSitePoint U poly hm u j = (Q : ℝ) • x j := by
      apply Subtype.ext
      ext i
      rw [physicalEuclideanSitePoint_apply]
      simp [poly, c, euclideanSubspaceArrayEquiv_apply]
    rw [hpoint, smul_smul, inv_mul_cancel₀ hQ0, one_smul]
    exact hx j

namespace NormalizedPolynomialTwist

variable [Fintype X] {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem eval_commonCover
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (Q : ℕ) (hQ : 0 < Q) (hcover : W.cover ∣ Q) (u : X → ℤ) :
    W.eval N poly u = W.frozenTorus (fun i => (u i : ZMod W.modulus))
      (fun i => (u i : ℝ) / N i)
      (fun a => coveredJetAmbientTorus U (Q / W.cover)
        (physicalSingleSiteValue U Q poly hm (fun i => (u i : ℝ))) ⟨a.1, (), a.2⟩) := by
  rw [physicalSingleSiteValue_commonCover_gridFactorInput U poly hm Q W.cover hQ hcover]
  rfl

theorem frozenSpatialEval_commonCover
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (Q : ℕ) (hQ : 0 < Q) (hcover : W.cover ∣ Q) (u : X → ℤ) :
    W.frozenSpatialEval center poly u = W.frozenTorus (fun i => (u i : ZMod W.modulus)) center
      (fun a => coveredJetAmbientTorus U (Q / W.cover)
        (physicalSingleSiteValue U Q poly hm (fun i => (u i : ℝ))) ⟨a.1, (), a.2⟩) := by
  rw [physicalSingleSiteValue_commonCover_gridFactorInput U poly hm Q W.cover hQ hcover]
  rfl

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativePhysicalHaarExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset (Fin q))

noncomputable def coefficientAmbientRowsJet
    (z : CoefficientAmbientIndex (Fin q) J → UnitAddCircle) : JetAmbientIndex O J → UnitAddCircle :=
  fun t => ∑ e : BoundedCoefficientExponent (Fin q) (t.1.val + 1),
    (if rows t.1 t.2.1 = e.val.support then (1 : ℤ) else 0) • z ⟨⟨t.1, e⟩, t.2.2⟩

omit [∀ j, Fintype (O j)] in
theorem coefficientAmbientRowsJet_eq (U : ∀ j, Submodule ℝ (J j → ℝ))
    (z : CoefficientTorus (K := Fin q) U) :
    coefficientAmbientRowsJet rows (coefficientAmbientTorus U z) =
      coveredJetAmbientTorus U 1 (euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ) rows z) := by
  funext t
  rcases t with ⟨j, t, i⟩
  simp only [coefficientAmbientRowsJet,
    coveredJetAmbientTorus_coefficient, Nat.cast_one, one_mul, boundedCoefficientJetMatrix_standard]

theorem coefficientAmbientRowsJet_lipschitz :
    LipschitzWith (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0))
      (coefficientAmbientRowsJet (q := q) (J := J) rows) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, t, i⟩
  have hterm (e : BoundedCoefficientExponent (Fin q) (j.val + 1)) :
      dist ((if rows j t = e.val.support then (1 : ℤ) else 0) • z ⟨⟨j,e⟩,i⟩)
        ((if rows j t = e.val.support then (1 : ℤ) else 0) • w ⟨⟨j,e⟩,i⟩) ≤ dist z w := by
    split_ifs
    · simpa only [one_zsmul] using dist_le_pi_dist z w ⟨⟨j,e⟩,i⟩
    · simp only [zero_zsmul, dist_self]
      exact dist_nonneg
  have hc : (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0) ≤
      ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0) :=
    Finset.single_le_sum (f := fun j : Fin m => (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0)) (fun _ _ => zero_le) (Finset.mem_univ j)
  calc
    _ ≤ ∑ _e : BoundedCoefficientExponent (Fin q) (j.val + 1), dist z w :=
      (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum (fun e _ => hterm e))
    _ = (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ) * dist z w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) dist_nonneg

noncomputable def coefficientAmbientRowsSite
    (rowSets : Fin m → Finset (Finset (Fin q))) (s : Finset (Fin q))
    (z : CoefficientAmbientIndex (Fin q) J → UnitAddCircle) :
    JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle :=
  rowSiteAmbientTorus rowSets s (coefficientAmbientRowsJet (fun _ => Subtype.val) z)

theorem coefficientAmbientRowsSite_lipschitz
    (rowSets : Fin m → Finset (Finset (Fin q))) (s : Finset (Fin q)) :
    LipschitzWith ((∑ j, ((rowSets j).card : ℝ≥0)) *
      (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0)))
      (coefficientAmbientRowsSite (J := J) rowSets s) :=
  (rowSiteAmbientTorus_lipschitz rowSets s).comp (coefficientAmbientRowsJet_lipschitz (fun _ => Subtype.val))

theorem coefficientAmbientRowsSite_eq
    (rowSets : Fin m → Finset (Finset (Fin q))) (s : Finset (Fin q))
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (z : CoefficientTorus (K := Fin q) U) :
    coefficientAmbientRowsSite rowSets s (coefficientAmbientTorus U z) =
      coveredJetAmbientTorus U 1 (coveredRowsSiteValue rowSets U
        (euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
          (fun j => (Subtype.val : rowSets j → Finset (Fin q))) z) s) := by
  unfold coefficientAmbientRowsSite
  rw [coefficientAmbientRowsJet_eq, coveredRowsSiteValue_ambient]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3
open scoped NNReal

theorem torus_nsmul_reindex_lipschitz {A B : Type*} [Fintype A] [Fintype B]
    (r : B → A) (n : ℕ) : LipschitzWith (n : ℝ≥0)
      (fun z : A → UnitAddCircle => fun i : B => n • z (r i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  calc
    _ = ‖n • (x (r i) - y (r i))‖ := by rw [dist_eq_norm, nsmul_sub]
    _ ≤ n * ‖x (r i) - y (r i)‖ := norm_nsmul_le
    _ ≤ (n : ℝ≥0) * dist x y := by
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (r i)) (Nat.cast_nonneg _)

namespace VectorPolynomial
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def physicalFactorCoverMap (period gridPeriod : ℕ)
    (z : (Σ j, J j) → UnitAddCircle) :
    (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) ×
      ((Σ j, J j) → UnitAddCircle)) :=
  ((fun a => (period * gridPeriod) • z ⟨a.1, a.2.2⟩, fun a => gridPeriod • z a),
    fun a => period • z a)

theorem physicalFactorCoverMap_lipschitz (period gridPeriod : ℕ) :
    LipschitzWith (max (max ((period * gridPeriod : ℕ) : ℝ≥0) gridPeriod) period)
      (physicalFactorCoverMap (J := J) period gridPeriod) :=
  ((torus_nsmul_reindex_lipschitz (fun a : JetAmbientIndex (fun _ : Fin m => Unit) J =>
    (⟨a.1, a.2.2⟩ : Σ j, J j)) (period * gridPeriod)).prodMk
      (torus_nsmul_reindex_lipschitz id gridPeriod)).prodMk
        (torus_nsmul_reindex_lipschitz id period)

theorem physicalFactorCoverMap_lipschitz_mul (period gridPeriod : ℕ)
    [NeZero period] [NeZero gridPeriod] :
    LipschitzWith ((period * gridPeriod : ℕ) : ℝ≥0) (physicalFactorCoverMap (J := J) period gridPeriod) := by
  have hp : (period : ℝ≥0) ≤ ((period * gridPeriod : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_mul_of_pos_right period (Nat.pos_of_neZero gridPeriod)
  have hg : (gridPeriod : ℝ≥0) ≤ ((period * gridPeriod : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_mul_of_pos_left gridPeriod (Nat.pos_of_neZero period)
  exact (physicalFactorCoverMap_lipschitz period gridPeriod).weaken (max_le (max_le le_rfl hg) hp)

omit [∀ j, Fintype (J j)] in
theorem physicalFactorCoverMap_input {X : Type*} (period gridPeriod : ℕ)
    [NeZero period] [NeZero gridPeriod]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ) :
    physicalFactorCoverMap period gridPeriod (physicalGridFactorInput (period * gridPeriod) p t) =
      (physicalMaskedFactorInput period p t, physicalGridFactorInput gridPeriod p t) := by
  have hp : (period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne period)
  have hg : (gridPeriod : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne gridPeriod)
  apply Prod.ext
  · apply Prod.ext
    · funext a
      simp only [physicalFactorCoverMap, physicalGridFactorInput, physicalMaskedFactorInput,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
      congr 1
      field_simp
    · funext a
      simp only [physicalFactorCoverMap, physicalGridFactorInput, physicalMaskedFactorInput,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
      congr 1
      field_simp
  · funext a
    simp only [physicalFactorCoverMap, physicalGridFactorInput,
      ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    field_simp

theorem physical_factor_on_common_cover {X : Type*} (period gridPeriod : ℕ)
    [NeZero period] [NeZero gridPeriod]
    (g : (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) × ((Σ j, J j) → UnitAddCircle)) ×
      ((Σ j, J j) → UnitAddCircle)) → ℂ) {L : ℝ≥0}
    (hg : LipschitzWith L g) (hb : ∀ z, ‖g z‖ ≤ 1) :
    ∃ f : ((Σ j, J j) → UnitAddCircle) → ℂ,
      LipschitzWith (L * ((period * gridPeriod : ℕ) : ℝ≥0)) f ∧
      (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ),
        f (physicalGridFactorInput (period * gridPeriod) p t) =
          g (physicalMaskedFactorInput period p t, physicalGridFactorInput gridPeriod p t) := by
  refine ⟨g ∘ physicalFactorCoverMap period gridPeriod,
    hg.comp (physicalFactorCoverMap_lipschitz_mul period gridPeriod), fun z => hb _, ?_⟩
  intro p t
  exact congrArg g (physicalFactorCoverMap_input period gridPeriod p t)

noncomputable def physicalCoverPolynomial {X D : Type*} (q : ℕ)
    (p : VectorPolynomial X ℝ (D → ℝ)) : VectorPolynomial X ℝ (D → ℝ) :=
  map ((q : ℝ)⁻¹ • LinearMap.id) p

theorem physicalCoverPolynomial_eval {X D : Type*} (q : ℕ)
    (p : VectorPolynomial X ℝ (D → ℝ)) (t : X → ℝ) :
    eval t (physicalCoverPolynomial q p) = fun i => eval t p i / q := by
  rw [physicalCoverPolynomial, eval_map]
  funext i
  change (q : ℝ)⁻¹ * eval t p i = eval t p i / q
  ring

theorem physicalCoverPolynomial_degree {X D : Type*} (q : ℕ)
    (p : VectorPolynomial X ℝ (D → ℝ)) {w : X → ℕ} {d : ℕ} (hp : DegreeLE w d p) :
    DegreeLE w d (physicalCoverPolynomial q p) := hp.map _

omit [∀ j, Fintype (J j)] in
theorem physicalGridFactorInput_coverPolynomial {X : Type*} (q : ℕ)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (t : X → ℝ) :
    physicalGridFactorInput q p t = fun a => (eval t (physicalCoverPolynomial q (p a.1)) a.2 : UnitAddCircle) := by
  funext a
  rw [physicalCoverPolynomial_eval]
  rfl

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped BigOperators Classical NNReal

variable {X : Type*} {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (d : ℕ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

include hp in
theorem coefficientCoverSample_physicalRows {O : Fin m → Type*} [∀ j, Fintype (O j)]
    (rows : ∀ j, O j → Finset (Fin q)) (v : X → (Unit ⊕ Fin q) → ℤ) :
    euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ) rows
      (affineCoefficientCoverSample U p hm d (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ))) =
      physicalCubeRowSample U d rows p hm v := by
  let D : Fin q → Fin q → ℤ := fun i j => if i = j then 1 else 0
  have hD : Matrix.of D = (1 : Matrix (Fin q) (Fin q) ℤ) := by
    ext i j
    simp [D, Matrix.one_apply]
  have h := coefficientCoverSample_sites U (fun _ : Fin q => 0) D d p hp hm
    (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ))
  rw [affineCoveredSiteSample_zero_base_physical, hD,
    physicalCubeRootDifferences_standard, standardPhysicalCubeOutput_frame] at h
  have hjet := congrArg (fun t : SiteTorus (Finset (Fin q)) U =>
    euclideanJetEquiv U (siteBooleanJetTorusMap U rows t)) h
  change euclideanCoefficientJetMap U (fun _ : Fin q => 0) (Matrix.of D) rows
    (affineCoefficientCoverSample U p hm d (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ))) =
      physicalCubeRowSample U d rows p hm v at hjet
  simpa only [hD] using hjet

theorem physicalSingleSiteValue_ambient_one (w : X → ℝ) :
    coveredJetAmbientTorus U 1 (physicalSingleSiteValue U d p hm w) =
      fun a : JetAmbientIndex (fun _ : Fin m => Unit) J =>
        ((eval w (p a.1) a.2.2 / d : ℝ) : UnitAddCircle) := by
  funext a
  rcases a with ⟨j, t, i⟩
  cases t
  change subspaceAmbientTorus (U j) (euclideanSubspaceTorusEquiv (U j)
    (1 • (euclideanSubspaceTorusEquiv (U j)).symm
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
        (fun _ => (d : ℝ)⁻¹ • eval w (restrictCoefficients (U j) (p j) (hm j)))))) i = _
  rw [one_nsmul, AddEquiv.apply_symm_apply, subspaceAmbientTorus_mk]
  simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul,
    eval_restrictCoefficients, div_eq_mul_inv, mul_comm]

noncomputable def coefficientAmbientVertex
    (s : Finset (Fin q)) (z : CoefficientAmbientIndex (Fin q) J → UnitAddCircle) :
    (Σ j, J j) → UnitAddCircle :=
  fun a => coefficientAmbientRowsSite
    (fun j : Fin m => boundedBooleanJetRows (Fin q) (j.val + 1)) s z ⟨a.1, (), a.2⟩

theorem coefficientAmbientVertex_lipschitz (s : Finset (Fin q)) :
    LipschitzWith ((∑ j : Fin m, ((boundedBooleanJetRows (Fin q) (j.val + 1)).card : ℝ≥0)) *
      (∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0)))
      (coefficientAmbientVertex (J := J) s) := by
  have h := (torus_nsmul_reindex_lipschitz
    (fun a : Σ j, J j => (⟨a.1, (), a.2⟩ : JetAmbientIndex (fun _ : Fin m => Unit) J)) 1).comp
    (coefficientAmbientRowsSite_lipschitz (J := J)
      (fun j : Fin m => boundedBooleanJetRows (Fin q) (j.val + 1)) s)
  simp only [Nat.cast_one, one_mul, one_nsmul, Function.comp_def] at h
  convert h using 1
  congr! (transparency := .reducible)

include hp in
theorem coefficientAmbientVertex_sample (s : Finset (Fin q))
    (v : X → (Unit ⊕ Fin q) → ℤ) :
    coefficientAmbientVertex s (coefficientAmbientTorus U
      (affineCoefficientCoverSample U p hm d (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ)))) =
      physicalGridFactorInput d p (fun x => (physicalCubeVertexValue v s x : ℝ)) := by
  unfold coefficientAmbientVertex
  rw [coefficientAmbientRowsSite_eq, coefficientCoverSample_physicalRows U d p hp hm,
    coveredRowsSiteValue_physical U d p hm hp, physicalSingleSiteValue_ambient_one]
  rfl

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped BigOperators Classical NNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {pw cw pv cv : ℝ} {Lw Lv : ℝ≥0}

private theorem complex_dist_product (a b c d : ℂ) :
    dist (a * b) (c * d) ≤ ‖a‖ * dist b d + dist a c * ‖d‖ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  calc
    _ = ‖a * (b - d) + (a - c) * d‖ := by congr 1; ring
    _ ≤ ‖a * (b - d)‖ + ‖(a - c) * d‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul, norm_mul]

noncomputable def product
    (W : NormalizedPolynomialTwist X Y pw cw Lw)
    (V : NormalizedPolynomialTwist X Y pv cv Lv) :
    NormalizedPolynomialTwist X Y (pw * pv) (cw * cv)
      (Lw * max 1 (V.cover : ℝ≥0) + Lv * max 1 (W.cover : ℝ≥0)) where
  modulus := W.modulus * V.modulus
  modulus_pos := Nat.mul_pos W.modulus_pos V.modulus_pos
  modulus_bound := by
    rw [Nat.cast_mul]
    exact mul_le_mul W.modulus_bound V.modulus_bound (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans W.modulus_bound)
  cover := W.cover * V.cover
  cover_pos := Nat.mul_pos W.cover_pos V.cover_pos
  cover_bound := by
    rw [Nat.cast_mul]
    exact mul_le_mul W.cover_bound V.cover_bound (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans W.cover_bound)
  mask := fun r => W.mask (fun x => ZMod.castHom (dvd_mul_right W.modulus V.modulus)
      (ZMod W.modulus) (r x)) *
    V.mask (fun x => ZMod.castHom (dvd_mul_left V.modulus W.modulus) (ZMod V.modulus) (r x))
  mask_bound := by
    intro r
    rw [norm_mul]
    exact (mul_le_mul (W.mask_bound _) (V.mask_bound _) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  smooth := fun z => W.smooth (z.1, fun y => V.cover • z.2 y) *
    V.smooth (z.1, fun y => W.cover • z.2 y)
  smooth_bound := by
    intro z
    rw [norm_mul]
    exact (mul_le_mul (W.smooth_bound _) (V.smooth_bound _) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  smooth_lipschitz := by
    have hmap (n : ℕ) : LipschitzWith (max 1 (n : ℝ≥0))
        (fun z : (X → ℝ) × (Y → UnitAddCircle) => (z.1, fun y => n • z.2 y)) := by
      have hn : LipschitzWith (n : ℝ≥0)
          (fun z : (X → ℝ) × (Y → UnitAddCircle) => fun y => n • z.2 y) := by
        simpa only [mul_one, Function.comp_def] using
          (torus_nsmul_reindex_lipschitz (fun y : Y => y) n).comp
            (LipschitzWith.prod_snd (α := X → ℝ))
      exact LipschitzWith.prod_fst.prodMk hn
    have hf := W.smooth_lipschitz.comp (hmap V.cover)
    have hg := V.smooth_lipschitz.comp (hmap W.cover)
    apply LipschitzWith.of_dist_le_mul
    intro z w
    calc
      _ ≤ ‖W.smooth (z.1, fun y => V.cover • z.2 y)‖ *
          dist (V.smooth (z.1, fun y => W.cover • z.2 y))
            (V.smooth (w.1, fun y => W.cover • w.2 y)) +
        dist (W.smooth (z.1, fun y => V.cover • z.2 y))
          (W.smooth (w.1, fun y => V.cover • w.2 y)) *
          ‖V.smooth (w.1, fun y => W.cover • w.2 y)‖ := complex_dist_product _ _ _ _
      _ ≤ 1 * (((Lv * max 1 (W.cover : ℝ≥0) : ℝ≥0) : ℝ) * dist z w) +
        (((Lw * max 1 (V.cover : ℝ≥0) : ℝ≥0) : ℝ) * dist z w) * 1 := by
        exact add_le_add
          (mul_le_mul (W.smooth_bound _) (hg.dist_le_mul z w) dist_nonneg zero_le_one)
          (mul_le_mul (hf.dist_le_mul z w) (V.smooth_bound _) (norm_nonneg _)
            (by positivity))
      _ = _ := by push_cast; ring

@[simp] theorem product_eval {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (V : NormalizedPolynomialTwist X (Σ j, J j) pv cv Lv)
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.product V).eval N p u = W.eval N p u * V.eval N p u := by
  have hw : (W.cover : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr W.cover_pos.ne'
  have hv : (V.cover : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr V.cover_pos.ne'
  have hfirst : (fun a => V.cover • physicalGridFactorInput (W.cover * V.cover) p
      (fun x => (u x : ℝ)) a) = physicalGridFactorInput W.cover p (fun x => (u x : ℝ)) := by
    funext a
    simp only [physicalGridFactorInput, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    field_simp
  have hsecond : (fun a => W.cover • physicalGridFactorInput (W.cover * V.cover) p
      (fun x => (u x : ℝ)) a) = physicalGridFactorInput V.cover p (fun x => (u x : ℝ)) := by
    funext a
    simp only [physicalGridFactorInput, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    field_simp
  have hmaskfirst : (fun x => ZMod.castHom (dvd_mul_right W.modulus V.modulus)
      (ZMod W.modulus) ((u x : ℤ) : ZMod (W.modulus * V.modulus))) =
      (fun x => (u x : ZMod W.modulus)) := by
    funext x
    exact map_intCast (ZMod.castHom (dvd_mul_right W.modulus V.modulus) (ZMod W.modulus)) (u x)
  have hmasksecond : (fun x => ZMod.castHom (dvd_mul_left V.modulus W.modulus)
      (ZMod V.modulus) ((u x : ℤ) : ZMod (W.modulus * V.modulus))) =
      (fun x => (u x : ZMod V.modulus)) := by
    funext x
    exact map_intCast (ZMod.castHom (dvd_mul_left V.modulus W.modulus) (ZMod V.modulus)) (u x)
  change (W.mask (fun x => ZMod.castHom (dvd_mul_right W.modulus V.modulus)
      (ZMod W.modulus) ((u x : ℤ) : ZMod (W.modulus * V.modulus))) *
    V.mask (fun x => ZMod.castHom (dvd_mul_left V.modulus W.modulus)
      (ZMod V.modulus) ((u x : ℤ) : ZMod (W.modulus * V.modulus)))) *
    (W.smooth ((fun x => (u x : ℝ) / N x), fun a => V.cover •
      physicalGridFactorInput (W.cover * V.cover) p (fun x => (u x : ℝ)) a) *
    V.smooth ((fun x => (u x : ℝ) / N x), fun a => W.cover •
      physicalGridFactorInput (W.cover * V.cover) p (fun x => (u x : ℝ)) a)) = _
  rw [hmaskfirst, hmasksecond, hfirst, hsecond]
  unfold eval
  ring

theorem product_lipschitz_le
    (W : NormalizedPolynomialTwist X Y pw cw Lw)
    (V : NormalizedPolynomialTwist X Y pv cv Lv) :
    Lw * max 1 (V.cover : ℝ≥0) + Lv * max 1 (W.cover : ℝ≥0) ≤
      Lw * max 1 (Real.toNNReal cv) + Lv * max 1 (Real.toNNReal cw) := by
  have hw : (W.cover : ℝ≥0) ≤ Real.toNNReal cw := by
    exact (NNReal.coe_le_coe).mp (W.cover_bound.trans (Real.le_coe_toNNReal cw))
  have hv : (V.cover : ℝ≥0) ≤ Real.toNNReal cv := by
    exact (NNReal.coe_le_coe).mp (V.cover_bound.trans (Real.le_coe_toNNReal cv))
  exact add_le_add (mul_le_mul_of_nonneg_left (max_le_max_left 1 hv) (show 0 ≤ Lw from zero_le))
    (mul_le_mul_of_nonneg_left (max_le_max_left 1 hw) (show 0 ≤ Lv from zero_le))

noncomputable def productUniform
    (W : NormalizedPolynomialTwist X Y pw cw Lw)
    (V : NormalizedPolynomialTwist X Y pv cv Lv) :
    NormalizedPolynomialTwist X Y (pw * pv) (cw * cv)
      (Lw * max 1 (Real.toNNReal cv) + Lv * max 1 (Real.toNNReal cw)) :=
  (W.product V).mono le_rfl le_rfl (W.product_lipschitz_le V)

@[simp] theorem productUniform_eval {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (V : NormalizedPolynomialTwist X (Σ j, J j) pv cv Lv)
    (N : X → ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    (W.productUniform V).eval N p u = W.eval N p u * V.eval N p u := by
  exact W.product_eval V N p u

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.BooleanCubeKernel
open VectorPolynomial
open scoped BigOperators Classical NNReal

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
local notation "Input" => (((JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) ×
  ((Σ j, J j) → UnitAddCircle)) × ((Σ j, J j) → UnitAddCircle))

noncomputable def coefficientAmbientModelTerm (period gridPeriod : ℕ)
    (g : Finset (Fin q) → Input → ℂ)
    (z : CoefficientAmbientIndex (Fin q) J → UnitAddCircle) : ℂ :=
  ∏ s, g s (physicalFactorCoverMap period gridPeriod (coefficientAmbientVertex s z))

theorem coefficientAmbientModelTerm_bounds (period gridPeriod : ℕ)
    [NeZero period] [NeZero gridPeriod]
    (g : Finset (Fin q) → Input → ℂ) {L : ℝ≥0}
    (hg : ∀ s, LipschitzWith L (g s)) (hgb : ∀ s z, ‖g s z‖ ≤ 1) :
    (∀ z, ‖coefficientAmbientModelTerm period gridPeriod g z‖ ≤ 1) ∧
    LipschitzWith (Fintype.card (Finset (Fin q)) * (L * (period * gridPeriod) *
      ((∑ j : Fin m, ((boundedBooleanJetRows (Fin q) (j.val + 1)).card : ℝ≥0)) *
        ∑ j : Fin m, (Fintype.card (BoundedCoefficientExponent (Fin q) (j.val + 1)) : ℝ≥0))))
      (coefficientAmbientModelTerm period gridPeriod g) := by
  have h := bounded_lipschitz_fintype_prod
    (fun s z => g s (physicalFactorCoverMap period gridPeriod (coefficientAmbientVertex s z)))
    (B := 1) le_rfl
    (fun s => ((hg s).comp (physicalFactorCoverMap_lipschitz_mul period gridPeriod)).comp
      (coefficientAmbientVertex_lipschitz s))
    (fun s z => hgb s _)
  simp only [Nat.cast_mul, one_pow, mul_one, NNReal.coe_one] at h
  unfold coefficientAmbientModelTerm
  convert h using 1

theorem coefficientAmbientModelTerm_sample {X : Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (period gridPeriod : ℕ)
    [NeZero period] [NeZero gridPeriod]
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (g : Finset (Fin q) → Input → ℂ) (v : X → (Unit ⊕ Fin q) → ℤ) :
    coefficientAmbientModelTerm period gridPeriod g (coefficientAmbientTorus U
      (affineCoefficientCoverSample U p hm (period * gridPeriod)
        (fun k x => (standardPhysicalCubeFrame v (k,x) : ℝ)))) =
      ∏ s, g s (physicalMaskedFactorInput period p (fun x => (physicalCubeVertexValue v s x : ℝ)),
        physicalGridFactorInput gridPeriod p (fun x => (physicalCubeVertexValue v s x : ℝ))) := by
  unfold coefficientAmbientModelTerm
  apply Finset.prod_congr rfl
  intro s _
  rw [coefficientAmbientVertex_sample U (period * gridPeriod) p hp hm,
    physicalFactorCoverMap_input]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped Classical NNReal

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [CompactSpace (CoefficientTorus (K := Fin q) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
variable [BorelSpace (CoefficientTorus (K := Fin q) U)]
variable (μ : Measure (CoefficientTorus (K := Fin q) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "Row" => (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (Fin.val j + 1)})
noncomputable local instance physicalRowsFintype (j : Fin m) : Fintype (Row j) :=
  Finset.Subtype.fintype (boundedBooleanJetRows (Fin q) (j.val + 1))
local notation "rows" => (fun j => (Subtype.val : Row j → Finset (Fin q)))
local notation "jet" => euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ) rows
local notation "ξ" => Measure.pi (fun j => Measure.pi (fun _ : Row j => ν j))

theorem physicalRowsCoefficient_measurePreserving (a : ℕ) (ha : 0 < a) :
    MeasurePreserving (fun z => jet (quotientIntegerCover (coefficientIntegerLattice U) a z)) μ ξ := by
  have hperiod : integerScalarLattice (Fin q) (1 : ℤ) ≤
      (1 : Matrix (Fin q) (Fin q) ℤ).mulVecLin.range := by
    intro v _
    exact ⟨v, by simp⟩
  exact (euclideanCoefficientJetMap_measurePreserving U (fun _ => 0)
    (1 : Matrix (Fin q) (Fin q) ℤ) 1 one_ne_zero hperiod rows
    (fun _ => Subtype.val_injective)
    (fun j s => (mem_boundedBooleanJetRows (j.val + 1) s.val).mp s.property) μ ν).comp
      (coefficientCover_measurePreserving U μ a ha)

theorem physicalRowsCoefficient_square_integral
    (a : ℕ) (ha : 0 < a) (f g : EuclideanJetLayers U Row → ℂ)
    (hf : Measurable f) (hg : Measurable g) :
    (∫ z, ‖f (jet (quotientIntegerCover (coefficientIntegerLattice U) a z)) -
      g (jet (quotientIntegerCover (coefficientIntegerLattice U) a z))‖ ^ 2 ∂μ) =
      ∫ y, ‖f y - g y‖ ^ 2 ∂ξ := by
  have hp := physicalRowsCoefficient_measurePreserving U μ ν a ha
  have hm : AEStronglyMeasurable (fun y => ‖f y - g y‖ ^ 2)
      (Measure.map (fun z => jet (quotientIntegerCover (coefficientIntegerLattice U) a z)) μ) := by
    rw [hp.map_eq]
    exact ((hf.sub hg).norm.pow_const 2).aestronglyMeasurable
  have he := (integral_map hp.measurable.aemeasurable hm).symm
  rw [hp.map_eq] at he
  convert he using 1
  congr! (transparency := .reducible)

theorem physicalRowsCoefficient_square_le_of_l1
    (a : ℕ) (ha : 0 < a) (f g : EuclideanJetLayers U Row → ℂ)
    (hf : Measurable f) (hg : Measurable g) (Cf Cg : ℝ≥0)
    (hfb : ∀ y, ‖f y‖ ≤ Cf) (hgb : ∀ y, ‖g y‖ ≤ Cg) {E : ℝ}
    (hE : (∫ y, ‖f y - g y‖ ∂ξ) ≤ E) :
    (∫ z, ‖f (jet (quotientIntegerCover (coefficientIntegerLattice U) a z)) -
      g (jet (quotientIntegerCover (coefficientIntegerLattice U) a z))‖ ^ 2 ∂μ) ≤
      (Cf + Cg : ℝ≥0) * E := by
  rw [physicalRowsCoefficient_square_integral U μ ν a ha f g hf hg]
  let : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Row j => ν j)) := by
    intro j
    have ht := Measure.pi.instIsProbabilityMeasure (fun _ : Row j => ν j)
    convert ht using 1
  let : IsProbabilityMeasure ξ := Measure.pi.instIsProbabilityMeasure _
  exact complex_model_l2_le_of_l1 ξ f g hf hg Cf Cg hfb hgb hE

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {X : Type*} [Fintype X] {pw cw : ℝ} {Lw : ℝ≥0}

noncomputable def nativeSingleSiteCoverObservable
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (physicalN : X → ℕ) (u : X → ℤ) (Q : ℕ)
    (y : EuclideanJetLayers U (fun _ => Unit)) : ℂ :=
  W.frozenTorus (fun i => (u i : ZMod W.modulus)) (fun i => (u i : ℝ) / physicalN i)
    (fun a => coveredJetAmbientTorus U (Q / W.cover) y ⟨a.1, (), a.2⟩)

theorem nativeSingleSiteCoverObservable_continuous
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (physicalN : X → ℕ) (u : X → ℤ) (Q : ℕ) :
    Continuous (nativeSingleSiteCoverObservable U W physicalN u Q) := by
  apply (W.frozenTorus_lipschitz _ _).continuous.comp
  apply continuous_pi
  intro a
  exact (continuous_apply (⟨a.1, (), a.2⟩ : JetAmbientIndex (fun _ => Unit) J)).comp
    (coveredJetAmbientTorus_continuous U (Q / W.cover))

theorem norm_nativeSingleSiteCoverObservable_le
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (physicalN : X → ℕ) (u : X → ℤ) (Q : ℕ)
    (y : EuclideanJetLayers U (fun _ => Unit)) :
    ‖nativeSingleSiteCoverObservable U W physicalN u Q y‖ ≤ 1 :=
  W.norm_frozenTorus_le _ _ _

theorem nativeSingleSiteCoverObservable_physical
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (physicalN : X → ℕ) (u : X → ℤ) (Q : ℕ) (hQ : 0 < Q) (hd : W.cover ∣ Q)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j) :
    nativeSingleSiteCoverObservable U W physicalN u Q
      (physicalSingleSiteValue U Q poly hm (fun i => (u i : ℝ))) = W.eval physicalN poly u :=
  (W.eval_commonCover U physicalN poly hm Q hQ hd u).symm

theorem nativeSingleSiteCoverObservable_projection
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (physicalN : X → ℕ) (u : X → ℤ) (N Q : ℕ) (hN : 0 < N) (hQ : 0 < Q)
    (hNQ : N ∣ Q) (hWN : W.cover ∣ N)
    (y : EuclideanJetLayers U (fun _ => Unit)) :
    nativeSingleSiteCoverObservable U W physicalN u N (singleSiteIntegerCover U (Q / N) y) =
      nativeSingleSiteCoverObservable U W physicalN u Q y := by
  obtain ⟨poly, hm, _, hy⟩ := exists_constantPolynomial_singleSiteValue (X := X) U Q hQ y
  rw [← hy (fun i => (u i : ℝ)), physicalSingleSiteValue_divisor_projection U poly hm Q N hQ hNQ,
    nativeSingleSiteCoverObservable_physical U W physicalN u N hN hWN,
    nativeSingleSiteCoverObservable_physical U W physicalN u Q hQ (hWN.trans hNQ)]

theorem nativeSingleSiteCoverObservable_product
    {pf cf : ℝ} {Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (physicalN : X → ℕ) (u : X → ℤ) (Q : ℕ) (hQ : 0 < Q)
    (hd : (W.product F).cover ∣ Q)
    (y : EuclideanJetLayers U (fun _ => Unit)) :
    nativeSingleSiteCoverObservable U (W.product F) physicalN u Q y =
      nativeSingleSiteCoverObservable U W physicalN u Q y *
        nativeSingleSiteCoverObservable U F physicalN u Q y := by
  have hW : W.cover ∣ Q := (dvd_mul_right W.cover F.cover).trans hd
  have hF : F.cover ∣ Q := (dvd_mul_left F.cover W.cover).trans hd
  obtain ⟨poly, hm, _, hy⟩ := exists_constantPolynomial_singleSiteValue (X := X) U Q hQ y
  rw [← hy (fun i => (u i : ℝ)),
    nativeSingleSiteCoverObservable_physical U (W.product F) physicalN u Q hQ hd,
    nativeSingleSiteCoverObservable_physical U W physicalN u Q hQ hW,
    nativeSingleSiteCoverObservable_physical U F physicalN u Q hQ hF,
    NormalizedPolynomialTwist.product_eval]

variable [CompactSpace (EuclideanJetLayers U (fun _ => Unit))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))

set_option maxHeartbeats 550000 in
theorem nativePhysicalHaarExpansion
    {T : Type*} [Fintype T] {pf cf : ℝ} {Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : T → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : T → ℂ) (κ : ℂ) (δ : ℝ)
    (physicalN : X → ℕ) (u : X → ℤ) (N : ℕ) (hN : 0 < N) (hWN : W.cover ∣ N)
    (f : EuclideanJetLayers U (fun _ => Unit) → ℂ) (hf : Measurable f)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j),
      ‖κ * f (physicalSingleSiteValue U N poly hm (fun i => (u i : ℝ))) -
        ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ) :
    ‖(∫ y, κ * f y * nativeSingleSiteCoverObservable U W physicalN u N y ∂haar) -
      ∑ i, c i * (W.product (F i)).frozenSingleSiteHaarReference U ν
        (fun j => (u j : ZMod (W.product (F i)).modulus))
        (fun j => (u j : ℝ) / physicalN j)‖ ≤ δ := by
  have : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : Unit => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure haar := Measure.pi.instIsProbabilityMeasure _
  let Q := N * ∏ i, (W.product (F i)).cover
  have hQ : 0 < Q := Nat.mul_pos hN (Finset.prod_pos fun i _ => (W.product (F i)).cover_pos)
  have hNQ : N ∣ Q := dvd_mul_right _ _
  have hprod (i : T) : (W.product (F i)).cover ∣ Q :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) N
  have hF (i : T) : (F i).cover ∣ Q :=
    (dvd_mul_left (F i).cover W.cover).trans (hprod i)
  let projection := singleSiteIntegerCover U (Q / N)
  let left := fun y => κ * f (projection y) * nativeSingleSiteCoverObservable U W physicalN u Q y
  let right := fun y => ∑ i, c i * nativeSingleSiteCoverObservable U (W.product (F i)) physicalN u Q y
  have herr (y) : ‖left y - right y‖ ≤ δ := by
    obtain ⟨poly, hm, _, hy⟩ := exists_constantPolynomial_singleSiteValue (X := X) U Q hQ y
    have ha := happrox poly hm
    have hw := W.norm_eval_le physicalN poly u
    have hfactor : left y - right y = W.eval physicalN poly u *
        (κ * f (physicalSingleSiteValue U N poly hm (fun i => (u i : ℝ))) -
          ∑ i, c i * (F i).eval physicalN poly u) := by
      dsimp [left, right, projection]
      rw [← hy (fun i => (u i : ℝ)),
        physicalSingleSiteValue_divisor_projection U poly hm Q N hQ hNQ,
        nativeSingleSiteCoverObservable_physical U W physicalN u Q hQ (hWN.trans hNQ)]
      simp_rw [nativeSingleSiteCoverObservable_physical U (W.product _) physicalN u Q hQ (hprod _),
        NormalizedPolynomialTwist.product_eval]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    rw [hfactor, norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (by simpa using ha)
  have hrightInt : Integrable right haar := by
    apply integrable_finsetSum
    intro i _
    apply Integrable.const_mul
    apply Integrable.of_bound
      (nativeSingleSiteCoverObservable_continuous U (W.product (F i)) physicalN u Q).aestronglyMeasurable 1
    exact ae_of_all _ fun y => norm_nativeSingleSiteCoverObservable_le U _ physicalN u Q y
  have hrightBound (y) : ‖right y‖ ≤ ∑ i, ‖c i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_nativeSingleSiteCoverObservable_le U _ physicalN u Q y)
      (norm_nonneg _)).trans_eq (mul_one _)
  have hleftMeas : Measurable left :=
    (measurable_const.mul (hf.comp (singleSiteIntegerCover_continuous U (Q / N)).measurable)).mul
      (nativeSingleSiteCoverObservable_continuous U W physicalN u Q).measurable
  have hleftInt : Integrable left haar := by
    apply Integrable.of_bound hleftMeas.aestronglyMeasurable (δ + ∑ i, ‖c i‖)
    apply ae_of_all
    intro y
    calc
      ‖left y‖ ≤ ‖left y - right y‖ + ‖right y‖ := norm_le_norm_sub_add _ _
      _ ≤ δ + ∑ i, ‖c i‖ := add_le_add (herr y) (hrightBound y)
  have hcomparison := probability_integral_approximation haar left right hleftInt hrightInt herr
  have hleft : (∫ y, left y ∂haar) =
      ∫ y, κ * f y * nativeSingleSiteCoverObservable U W physicalN u N y ∂haar := by
    have he (y) : left y =
        (fun z => κ * f z * nativeSingleSiteCoverObservable U W physicalN u N z) (projection y) := by
      dsimp [left, projection]
      rw [nativeSingleSiteCoverObservable_projection U W physicalN u N Q hN hQ hNQ hWN]
    simp_rw [he]
    exact singleSiteIntegerCover_integral U ν (Q / N) (Nat.div_pos (Nat.le_of_dvd hQ hNQ) hN)
      (fun z => κ * f z * nativeSingleSiteCoverObservable U W physicalN u N z)
      ((measurable_const.mul hf).mul
        (nativeSingleSiteCoverObservable_continuous U W physicalN u N).measurable).aestronglyMeasurable
  have hright : (∫ y, right y ∂haar) =
      ∑ i, c i * (W.product (F i)).frozenSingleSiteHaarReference U ν
        (fun j => (u j : ZMod (W.product (F i)).modulus))
        (fun j => (u j : ℝ) / physicalN j) := by
    rw [show (∫ y, right y ∂haar) = ∑ i, ∫ y,
      c i * nativeSingleSiteCoverObservable U (W.product (F i)) physicalN u Q y ∂haar from
      integral_finsetSum _ (fun i _ => by
        apply Integrable.const_mul
        apply Integrable.of_bound
          (nativeSingleSiteCoverObservable_continuous U (W.product (F i)) physicalN u Q).aestronglyMeasurable 1
        exact ae_of_all _ fun y => norm_nativeSingleSiteCoverObservable_le U _ physicalN u Q y)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    congr 1
    exact (W.product (F i)).frozenSingleSiteHaarReference_commonCover U ν _ _ Q hQ (hprod i)
  rwa [hleft, hright] at hcomparison

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalRowsStandardCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped Classical

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
local notation "Row" => (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (Fin.val j + 1)})

noncomputable def physicalRowsToStandard
    (z : EuclideanJetLayers U Row) :
    EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) :=
  fun j s => z j ((boundedBooleanJetRowsEquiv (Fin q) (j.val + 1)).symm s)

theorem physicalRowsToStandard_continuous :
    Continuous (physicalRowsToStandard (q := q) U) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro s
  exact (continuous_apply _).comp (continuous_apply j)

theorem physicalRowsToStandard_coefficient {K : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (z : CoefficientTorus (K := K) U) :
    physicalRowsToStandard U
      (euclideanCoefficientJetMap U root D (fun j => (Subtype.val : Row j → Finset (Fin q))) z) =
    euclideanCoefficientJetMap U root D
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))) z := by
  funext j s
  unfold physicalRowsToStandard
  simp only [euclideanCoefficientJetMap_apply]
  rfl

theorem physicalRowsToStandard_sample {X : Type*}
    (d : ℕ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : X → (Unit ⊕ Fin q) → ℤ) :
    physicalRowsToStandard U (physicalCubeRowSample U d (fun j => (Subtype.val : Row j → Finset (Fin q))) p hm v) =
      physicalCubeEuclideanSample U d p hm v := by
  rw [← coefficientCoverSample_physicalRows U d p hp hm, physicalRowsToStandard_coefficient]
  exact (physicalCubeEuclideanSample_frame U d p hp hm v).symm

variable [CompactSpace (CoefficientTorus (K := Fin q) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
variable [BorelSpace (CoefficientTorus (K := Fin q) U)]
variable (μ : Measure (CoefficientTorus (K := Fin q) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include μ in
theorem physicalRowsToStandard_measurePreserving :
    MeasurePreserving (physicalRowsToStandard (q := q) U)
      (Measure.pi (fun j => Measure.pi (fun _ : Row j => ν j)))
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))) := by
  have hr := physicalRowsCoefficient_measurePreserving U μ ν 1 zero_lt_one
  have hs := standardPhysicalJetMap_measurePreserving U μ ν
  have hc := (physicalRowsToStandard_continuous (q := q) U).measurable
  refine ⟨hc, ?_⟩
  rw [← hr.map_eq, Measure.map_map hc hr.measurable]
  have he : (physicalRowsToStandard U ∘ (fun z =>
      euclideanCoefficientJetMap U (fun _ => 0) (1 : Matrix (Fin q) (Fin q) ℤ)
        (fun j => (Subtype.val : Row j → Finset (Fin q)))
        (quotientIntegerCover (coefficientIntegerLattice U) 1 z))) = standardPhysicalJetMap U := by
    funext z
    simp only [Function.comp_apply, physicalRowsToStandard_coefficient]
    congr 1
    change (1 : ℕ) • z = z
    exact one_nsmul z
  rw [he]
  exact hs.map_eq

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PhysicalRowsDensityTransport
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped Classical

variable {m q : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
local notation "Row" => (fun j : Fin m => {s : Finset (Fin q) // s ∈ boundedBooleanJetRows (Fin q) (Fin.val j + 1)})
local notation "Std" => (fun j : Fin m => BoundedBooleanJet (Fin q) (Fin.val j + 1))

noncomputable def physicalRowsStandardEquiv : EuclideanJetLayers U Row ≃ᵐ EuclideanJetLayers U Std where
  toFun := physicalRowsToStandard U
  invFun z j s := z j (boundedBooleanJetRowsEquiv (Fin q) (j.val + 1) s)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (physicalRowsToStandard_continuous U).measurable
  measurable_invFun := by
    apply Continuous.measurable
    apply continuous_pi
    intro j
    apply continuous_pi
    intro s
    exact (continuous_apply (boundedBooleanJetRowsEquiv (Fin q) (j.val + 1) s)).comp (continuous_apply j)

variable [CompactSpace (CoefficientTorus (K := Fin q) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin q) U)]
variable [BorelSpace (CoefficientTorus (K := Fin q) U)]
variable (μ : Measure (CoefficientTorus (K := Fin q) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include μ in
theorem physicalRows_projected_density_law {K : Type*} [Fintype K]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (ρ : Measure (CoefficientTorus (K := K) U))
    (root : K → ℤ) (D : Matrix (Fin q) K ℤ) (g : EuclideanJetLayers U Std → ℝ)
    (hlaw : ρ.map (euclideanCoefficientJetMap U root D
      (fun j => (Subtype.val : Std j → Finset (Fin q)))) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : Std j => ν j))) g) :
    ρ.map (euclideanCoefficientJetMap U root D (fun j => (Subtype.val : Row j → Finset (Fin q)))) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : Row j => ν j)))
        (fun z => g (physicalRowsToStandard U z)) := by
  let e := physicalRowsStandardEquiv (q := q) U
  have hp : MeasurePreserving e
      (Measure.pi (fun j => Measure.pi (fun _ : Row j => ν j)))
      (Measure.pi (fun j => Measure.pi (fun _ : Std j => ν j))) :=
    physicalRowsToStandard_measurePreserving U μ ν
  have hi := MeasurePreserving.symm e hp
  have hh := congrArg (Measure.map e.symm) hlaw
  rw [Measure.map_map e.symm.measurable
    (euclideanCoefficientJetMap_continuous U root D _).measurable,
    realDensityMeasure_map_equiv, hi.map_eq] at hh
  have he : e.symm ∘ euclideanCoefficientJetMap U root D
      (fun j => (Subtype.val : Std j → Finset (Fin q))) =
      euclideanCoefficientJetMap U root D (fun j => (Subtype.val : Row j → Finset (Fin q))) := by
    funext z
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    exact (physicalRowsToStandard_coefficient U root D z).symm
  rw [he] at hh
  convert hh using 1
  congr! (transparency := .reducible)

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFullAmbientSiteFactor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D : Type*} [Fintype D]

noncomputable def fullSitePlateauFactor (H : ℝ) (f : (D → ℝ) → ℂ) (x : D → ℝ) : ℂ :=
  (normalizedSupportPlateau H x : ℂ) * f x

theorem fullSitePlateauFactor_norm_le (H : ℝ) (f : (D → ℝ) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : D → ℝ) : ‖fullSitePlateauFactor H f x‖ ≤ 1 := by
  have hc := normalizedSupportPlateau_range H x
  rw [fullSitePlateauFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_mul hc.2 (hf x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem fullSitePlateauFactor_lipschitz (H : ℝ) (f : (D → ℝ) → ℂ) {L : ℝ≥0}
    (hL : LipschitzWith L f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    LipschitzWith (L + 4) (fullSitePlateauFactor H f) := by
  have hc : LipschitzWith 4 (fun x : D → ℝ => (normalizedSupportPlateau H x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact (normalizedSupportPlateau_lipschitz H).dist_le_mul x y
  have hcb (x : D → ℝ) : ‖(normalizedSupportPlateau H x : ℂ)‖ ≤ (1 : ℝ≥0) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normalizedSupportPlateau_range H x).1]
    exact (normalizedSupportPlateau_range H x).2
  have h := lipschitz_mul_of_bounds _ _ hc hL (Bf := 1) (Bg := 1) hcb hf
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [fullSitePlateauFactor, one_mul] using h.dist_le_mul x y

theorem fullSitePlateauFactor_eq {H : ℝ} (hH : 0 ≤ H) (f : (D → ℝ) → ℂ)
    (x : D → ℝ) (hx : ∀ a, |x a| ≤ H) : fullSitePlateauFactor H f x = f x := by
  rw [fullSitePlateauFactor, normalizedSupportPlateau_one hH x hx, Complex.ofReal_one, one_mul]

theorem fullSitePlateauFactor_nonzero_box (H : ℝ) (f : (D → ℝ) → ℂ)
    (x : D → ℝ) (hx : fullSitePlateauFactor H f x ≠ 0) : ∀ a, |x a| < H + 1 / 4 := by
  apply normalizedSupportPlateau_support x
  intro h
  apply hx
  rw [fullSitePlateauFactor, h, Complex.ofReal_zero, zero_mul]

namespace VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

theorem exists_allocated_full_ambient_site_factor (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (L : ℝ≥0)
    (hL : LipschitzWith L f) (hf : ∀ v, ‖f v‖ ≤ 1) :
    ∃ g : (ambient → UnitAddCircle) → ℂ,
      LipschitzWith (2 * (L * (K * ∑ j, C j * Fintype.card (J j)))) g ∧
      (∀ z, ‖g z‖ ≤ 2) ∧
      ∀ v : ambient → ℝ, (∀ i, |v i| ≤ 1 / 4) →
        g (fun i => (v i : UnitAddCircle)) = f (allocatedFullAmbientSiteCoordinates (R := R) U b o v) := by
  obtain ⟨g, hg, hgb, hgv⟩ := exists_quarter_torus_extension
    (fun v => f (allocatedFullAmbientSiteCoordinates (R := R) U b o v))
    (L * (K * ∑ j, C j * Fintype.card (J j))) 1
    (hL.comp (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR C hC K hK)) (fun v => hf _)
  exact ⟨g, hg, by simpa only [NNReal.coe_one, mul_one] using hgb, hgv⟩

theorem exists_allocated_full_buffered_ambient_site_factor (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (H : ℝ) (f : (LayerSamplerAxis I n → ℝ) → ℂ) (L : ℝ≥0)
    (hL : LipschitzWith L f) (hf : ∀ v, ‖f v‖ ≤ 1) :
    ∃ g : (ambient → UnitAddCircle) → ℂ,
      LipschitzWith (2 * ((L + 4) * (K * ∑ j, C j * Fintype.card (J j)))) g ∧
      (∀ z, ‖g z‖ ≤ 2) ∧
      ∀ v : ambient → ℝ, (∀ i, |v i| ≤ 1 / 4) →
        g (fun i => (v i : UnitAddCircle)) =
          fullSitePlateauFactor H f (allocatedFullAmbientSiteCoordinates (R := R) U b o v) :=
  exists_allocated_full_ambient_site_factor U b o hR C hC K hK (fullSitePlateauFactor H f) (L + 4)
    (fullSitePlateauFactor_lipschitz H f hL hf) (fullSitePlateauFactor_norm_le H f hf)

theorem allocatedFullAmbientSiteFactor_chart
    (f : (LayerSamplerAxis I n → ℝ) → ℂ) (g : (ambient → UnitAddCircle) → ℂ)
    (hvalue : ∀ v : ambient → ℝ, (∀ i, |v i| ≤ 1 / 4) →
      g (fun i => (v i : UnitAddCircle)) = f (allocatedFullAmbientSiteCoordinates (R := R) U b o v))
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (z : MixedCoveredJetSource I single Q n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) :
    g (coveredJetAmbientTorus U d (mixedCoveredJetChart U o b hb bW d z)) =
      f (allocatedFullMixedSiteValue (R := R) U b (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())) := by
  rw [coveredJetAmbientTorus_chart U b hb o bW d z]
  have hsmall : ∀ a, |mixedJetAmbientPoint U b o z.1 a| ≤ 1 / 4 := by
    rintro ⟨j, t, i⟩
    exact (hz j (Set.mem_univ j) t (Set.mem_univ t)).1 i
  rw [hvalue _ hsmall, allocatedFullAmbientSiteCoordinates_point]

theorem allocatedFullSitePlateau_point_bound (hR : ∀ j, 0 < R j)
    {H : ℝ} (hH : 0 ≤ H) (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))
    (hw : fullSitePlateauFactor H f (allocatedFullMixedSiteValue (R := R) U b w) ≠ 0)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (j : Fin m) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) (w j))‖ ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * ((H + 1 / 4) * R j)) :=
  allocatedFullMixedSiteValue_point_bound U b hR o w (by positivity)
    (fun a => (fullSitePlateauFactor_nonzero_box H f _ hw a).le) C hC hchart j

theorem allocatedFullSitePlateau_nonzero_mem_quarter (hR : ∀ j, 0 < R j)
    {H : ℝ} (hH : 0 ≤ H) (f : (LayerSamplerAxis I n → ℝ) → ℂ)
    {Q : Fin m → Type*} (d : ℕ) (z : MixedCoveredJetSource I single Q n d)
    (hz : fullSitePlateauFactor H f (allocatedFullMixedSiteValue (R := R) U b
      (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())) ≠ 0)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * ((H + 1 / 4) * R j)) ≤ 1 / 4) :
    z ∈ mixedCoveredJetRegion U o b d (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  cases t
  have h := (allocatedFullSitePlateau_point_bound U b o hR hH f
    (fun j => mixedArrayRegroup _ _ _ (z.1 j) ()) hz C hC hchart j).trans (hbudget j)
  exact (PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
    (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _ (z.1 j) ()))) i).trans h

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedNaturalFullSiteScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*}
variable {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) (j : Fin m) (i : Fin (n j))

local notation "slots" => Finset.card (layerIntegerPrincipalSlots (G := G) B j i)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i

noncomputable def allocatedNaturalFullSiteRatio : ℝ :=
  R j * allocatedPrincipalChartRatio (G := G) B U b (R := R) j i

include hR in
theorem allocatedNaturalFullSiteRatio_pos :
    0 < allocatedNaturalFullSiteRatio (G := G) B U b (R := R) j i :=
  mul_pos (hR j) (allocatedPrincipalChartRatio_pos B U b hR j i)

include hR in
theorem allocatedNaturalFullSiteRatio_le :
    allocatedNaturalFullSiteRatio (G := G) B U b (R := R) j i ≤ 8 * ((slots : ℝ) + 1) := by
  have h := mul_le_mul_of_nonneg_left (allocatedPrincipalChartRatio_le (G := G) B U b hR j i) (hR j).le
  calc
    _ ≤ R j * (8 * ((slots : ℝ) + 1) / R j) := h
    _ = _ := by field_simp [(hR j).ne']

include hR in
theorem allocatedNaturalFullSiteRatio_coordinate (z : ℝ) :
    allocatedNaturalFullSiteRatio (G := G) B U b (R := R) j i *
      (z / basisAxisScale (b j) i / R j) = z / scale := by
  rw [allocatedNaturalFullSiteRatio]
  calc
    _ = allocatedPrincipalChartRatio (G := G) B U b (R := R) j i *
        (z / basisAxisScale (b j) i) := by field_simp [(hR j).ne']
    _ = _ := allocatedPrincipalChartRatio_coordinate B U b j i z

variable [Fintype G] [∀ j, Fintype (I j)] {σ : Fin m → ℝ}
variable (S : LayerSamplerScale (G := G) B U b R σ)

include hR in
theorem allocatedNaturalFullSiteRatio_lower
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (b j) i) :
    4 * ((slots : ℝ) + 1) ≤ allocatedNaturalFullSiteRatio (G := G) B U b (R := R) j i := by
  have hN := (allocatedPrincipalGridScale_bounds B U b hR S j i hactive).2
  have hNpos : (0 : ℝ) < scale := Nat.cast_pos.mpr
    (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have hslots : (0 : ℝ) < (slots : ℝ) + 1 := by positivity
  change 4 * ((slots : ℝ) + 1) ≤ R j * ((basisAxisScale (b j) i : ℝ) / scale)
  rw [← mul_div_assoc, le_div_iff₀ hNpos]
  unfold principalProfileSize at hN
  have hc := mul_le_mul_of_nonneg_left hN (show 0 ≤ 4 * ((slots : ℝ) + 1) by positivity)
  convert hc using 1
  field_simp
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFullGridSiteFactors
noncomputable section
namespace OAI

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
variable {R : Fin m → ℝ}
variable {A S : Type*} [Fintype A] (e : A → ScalarSiteExpansion S)
variable (selected : A → Σ j : Fin m, Fin (n j))

local notation "index" => fun a : A => (Sigma.mk (Sigma.fst (selected a)) (Sum.inr (Sigma.snd (selected a))) : LayerSamplerAxis I n)
local notation "ratio" => fun a : A => allocatedNaturalFullSiteRatio (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))
local notation "scale" => fun a : A => allocatedPrincipalGridScale (G := G) B U b (R := R)
  (Sigma.fst (selected a)) (Sigma.snd (selected a))

noncomputable def allocatedFullGridSiteFactor (k : ∀ a, (e a).Term) (s : S)
    (r : ∀ a, ZMod ((e a).period (k a))) (x : LayerSamplerAxis I n → ℝ) : ℂ :=
  scaledSiteFamilyFactor e (index) (ratio) k s r x

theorem allocatedFullGridSiteFactor_bounds (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (k : ∀ a, (e a).Term) (s : S) (r : ∀ a, ZMod ((e a).period (k a))) :
    (∀ x, ‖allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r x‖ ≤ 1) ∧
      LipschitzWith ((Fintype.card A * L) * Q)
        (allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r) := by
  apply scaledSiteFamilyFactor_bounds e (index) (ratio) h Q _ k s r
  intro a
  rw [abs_of_pos (allocatedNaturalFullSiteRatio_pos B U b hR (selected a).1 (selected a).2)]
  exact (allocatedNaturalFullSiteRatio_le B U b hR (selected a).1 (selected a).2).trans (hQ a)

omit [∀ j, Fintype (I j)] in
theorem allocatedFullGridSiteFactor_support (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (k : ∀ a, (e a).Term) (s : S) (r : ∀ a, ZMod ((e a).period (k a)))
    (x : LayerSamplerAxis I n → ℝ)
    (hx : ∃ a, H a / (ratio) a ≤ |x ((index) a)|) :
    allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r x = 0 :=
  scaledSiteFamilyFactor_support e (index) (ratio) h
    (fun a => allocatedNaturalFullSiteRatio_pos B U b hR (selected a).1 (selected a).2) k s r x hx

omit [∀ j, Fintype (I j)] in
theorem allocatedFullGridSiteFactor_point (hR : ∀ j, 0 < R j)
    (k : ∀ a, (e a).Term) (s : S) (r : ∀ a, ZMod ((e a).period (k a)))
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r
        (allocatedFullMixedSiteValue (R := R) U b w) =
      siteFamilyFactor e k s r (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) / (scale) a) := by
  apply congrArg (siteFamilyFactor e k s r)
  funext a
  exact allocatedNaturalFullSiteRatio_coordinate B U b hR (selected a).1 (selected a).2 _

omit [∀ j, Fintype (I j)] in
theorem allocatedFullGridSiteFactor_eval [Fintype S] (hR : ∀ j, 0 < R j)
    (w : S → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    (∑ k, siteFamilyCoefficient e k * ∏ s,
      allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s
        (fun a => ((w s (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
        (allocatedFullMixedSiteValue (R := R) U b (w s))) =
      siteFamilyEval e (fun s a => (w s (selected a).1).2 (selected a).2)
        (fun s a => ((w s (selected a).1).2 (selected a).2 : ℝ) / (scale) a) := by
  unfold siteFamilyEval
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  exact Finset.prod_congr rfl (fun s _ => allocatedFullGridSiteFactor_point B U b e selected hR k s _ (w s))

theorem exists_allocated_full_grid_ambient_factor (hR : ∀ j, 0 < R j)
    {T V C H : A → ℝ} {L : ℝ≥0}
    (h : ∀ a, (e a).Bounds (T a) (V a) (C a) L (H a))
    (Q : ℝ≥0) (hQ : ∀ a, 8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2) : ℝ) + 1) ≤ Q)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (k : ∀ a, (e a).Term) (s : S) (r : ∀ a, ZMod ((e a).period (k a))) :
    ∃ g : (JetAmbientIndex (fun _ : Fin m => Unit) J → UnitAddCircle) → ℂ,
      LipschitzWith (2 * (((Fintype.card A * L) * Q) *
        (K * ∑ j, Cforward j * Fintype.card (J j)))) g ∧
      (∀ z, ‖g z‖ ≤ 2) ∧
      ∀ v : JetAmbientIndex (fun _ : Fin m => Unit) J → ℝ, (∀ i, |v i| ≤ 1 / 4) →
        g (fun i => (v i : UnitAddCircle)) =
          allocatedFullGridSiteFactor (G := G) B U b (R := R) e selected k s r
            (allocatedFullAmbientSiteCoordinates (R := R) U b o v) := by
  have hf := allocatedFullGridSiteFactor_bounds B U b e selected hR h Q hQ k s r
  exact exists_allocated_full_ambient_site_factor U b o hR Cforward hforward K hK _ _ hf.2 hf.1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedBufferedPhysicalFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := jets) U o b hb bW d
local notation "split" => coefficientJetAxisSplit jets I n grid

variable (modulus : ℕ)

noncomputable def allocatedCoveredSitePrefactor
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (z : MixedCoveredJetSource I jets Q n d) : ℂ :=
  (allocatedCoveredFixedFactor B U b hR hσ S x u v jetRows Q d z.1 z.2 : ℂ) *
    ((∏ a, allocatedLongJetMask B U b S x jetRows modulus residue a ((split z.1).2 a) : ℝ) : ℂ) /
      ((volume : ℝ) : ℂ) / ((scale : ℝ) : ℂ)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredSiteTerm_factorization
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : MixedCoveredJetSource I jets Q n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d quarter)
    (hs : ∀ s, mixedCoveredBooleanSiteValue d z s ∈ mixedCoveredJetRegion (E := Q) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v jetRows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) (chart z) =
      allocatedCoveredSitePrefactor B U b hR hσ S x u v d modulus residue z *
        ∏ s, allocatedIdealSiteChartFactor B U b S o hb bW d (f s)
          (coveredBooleanSiteValue U (chart z) s) := by
  rw [allocatedCoveredComplexProfileDensity, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
    Complex.ofReal_one, one_mul, allocatedSiteTermDensity,
    allocatedIdealSiteChartFactor_product B U b S o hb bW d f z hs]
  unfold allocatedCoveredSitePrefactor
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := jets) U o b hb bW d
local notation "split" => coefficientJetAxisSplit jets I n grid

variable (r : ℝ≥0) (hr : 0 < r) (modulus : ℕ)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedBufferedCoveredSiteTerm_factorization
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (z : MixedCoveredJetSource I jets Q n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d quarter)
    (hs : ∀ s, mixedCoveredBooleanSiteValue d z s ∈ mixedCoveredJetRegion (E := Q) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)))
    (hbox : ∀ s a, |allocatedFullMixedSiteValue (R := R) U b (mixedBooleanSiteValue z.1 s) a| ≤ (r : ℝ)) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v jetRows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) (chart z) =
      allocatedCoveredSitePrefactor B U b hR hσ S x u v d modulus residue z *
        ∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f s)
          (coveredBooleanSiteValue U (chart z) s) := by
  rw [allocatedCoveredComplexProfileDensity, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
    Complex.ofReal_one, one_mul, allocatedSiteTermDensity,
    allocatedBufferedSiteChartFactor_product B U b S o hb bW d r hr f z hs hbox]
  unfold allocatedCoveredSitePrefactor
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set VectorPolynomial
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (u : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := jets) U o b hb bW d
local notation "split" => coefficientJetAxisSplit jets I n grid

variable (modulus : ℕ)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedCoveredSiteTerm_physical_factorization
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet (Fin dim) (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cube : X → (Unit ⊕ Fin dim) → ℤ)
    (z : MixedCoveredJetSource I jets Q n d)
    (hsite : chart z = physicalCubeEuclideanSample U d p hm cube)
    (hz : z ∈ mixedCoveredJetRegion U o b d quarter)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcoord : ∀ j r, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j r).1‖ ≤ c j)
    (hbudget : ∀ j, (Fintype.card (jets j) : ℝ) * c j ≤ 1 / 4) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v jetRows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) (physicalCubeEuclideanSample U d p hm cube) =
      allocatedCoveredSitePrefactor B U b hR hσ S x u v d modulus residue z *
        ∏ s, allocatedIdealSiteChartFactor B U b S o hb bW d (f s)
          (physicalSingleSiteValue U d p hm (fun a => (physicalCubeVertexValue cube s a : ℝ))) := by
  have h := allocatedCoveredSiteTerm_factorization B U b hR hσ S x u v hb o bW d modulus residue f z hz
    (mixedCoveredBooleanSiteValue_mem_quarter U o b d z c hc hcoord hbudget)
  rw [hsite] at h
  simpa only [coveredBooleanSiteValue_physical U d p hm hp cube] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory Module Submodule _root_.Set _root_.OAI.Set VectorPolynomial
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (u : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j => (Subtype.val : jets j → Finset (Fin dim)))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "output" => (Σ a : {a // ¬grid a}, jets (Sigma.fst (Subtype.val a)))
local notation "volume" => (∏ q : output, R (Sigma.fst (Subtype.val (Sigma.fst q))))
local notation "scale" => (∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U b S (O := jets) a)
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := jets) U o b hb bW d
local notation "split" => coefficientJetAxisSplit jets I n grid

variable (r : ℝ≥0) (hr : 0 < r) (modulus : ℕ)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] in
theorem allocatedBufferedCoveredSiteTerm_physical_factorization
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet (Fin dim) (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cube : X → (Unit ⊕ Fin dim) → ℤ)
    (z : MixedCoveredJetSource I jets Q n d)
    (hsite : chart z = physicalCubeEuclideanSample U d p hm cube)
    (hz : z ∈ mixedCoveredJetRegion U o b d quarter)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcoord : ∀ j r, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j r).1‖ ≤ c j)
    (hbudget : ∀ j, (Fintype.card (jets j) : ℝ) * c j ≤ 1 / 4)
    (hbox : ∀ s a, |allocatedFullMixedSiteValue (R := R) U b (mixedBooleanSiteValue z.1 s) a| ≤ (r : ℝ)) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v jetRows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) (physicalCubeEuclideanSample U d p hm cube) =
      allocatedCoveredSitePrefactor B U b hR hσ S x u v d modulus residue z *
        ∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d r hr (f s)
          (physicalSingleSiteValue U d p hm (fun a => (physicalCubeVertexValue cube s a : ℝ))) := by
  have h := allocatedBufferedCoveredSiteTerm_factorization B U b hR hσ S x u v hb o bW d r hr modulus residue f z hz
    (mixedCoveredBooleanSiteValue_mem_quarter U o b d z c hc hcoord hbudget) hbox
  rw [hsite] at h
  simpa only [coveredBooleanSiteValue_physical U d p hm hp cube] using h

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedBufferedPhysicalFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

noncomputable def allocatedBufferedPhysicalChartRadius (C : Fin m → ℝ) (j : Fin m) : ℝ :=
  min (allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j)
    (1 / (8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ)))

theorem allocatedBufferedPhysicalChartRadius_pos (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    0 < allocatedBufferedPhysicalChartRadius (G := G) B α C j := by
  have hCj := hC j
  have hr : (0 : ℝ) < allocatedFullSiteRadius (G := G) B α := allocatedFullSiteRadius_pos B α
  exact lt_min (allocatedPhysicalChartRadius_pos B α C hC
    (allocatedSiteRootAllowance_one_le α m) j) (by positivity)

theorem allocatedBufferedPhysicalChartRadius_le_supported (C : Fin m → ℝ) (j : Fin m) :
    allocatedBufferedPhysicalChartRadius (G := G) B α C j ≤
      allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j := min_le_left _ _

theorem allocatedBufferedPhysicalChartRadius_le_original (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    allocatedBufferedPhysicalChartRadius (G := G) B α C j ≤ allocatedPhysicalChartRadius (G := G) B α C 1 j :=
  (allocatedBufferedPhysicalChartRadius_le_supported B α C j).trans (allocatedSiteChartRadius_le_original B α C hC j)

theorem allocatedBufferedPhysicalChartRadius_budget (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    {R : Fin m → ℝ} (hR : ∀ j, 0 ≤ R j)
    (hsmall : ∀ j, R j ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j) (j : Fin m) :
    C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (allocatedFullSiteRadius (G := G) B α : ℝ) * R j)) ≤ 1 / 4 := by
  have hCj := hC j
  have hr : (0 : ℝ) < allocatedFullSiteRadius (G := G) B α := allocatedFullSiteRadius_pos B α
  have hD : 0 < 8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ) := by positivity
  have hs : R j ≤ 1 / (8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ)) :=
    (hsmall j).trans (min_le_right _ _)
  have hDR := (le_div_iff₀ hD).mp hs
  calc
    _ ≤ (C j + 1) * (((Fintype.card (I j) : ℝ) + 1) * (2 * (allocatedFullSiteRadius (G := G) B α : ℝ) * R j)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j)))
    _ = (R j * (8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ))) / 4 := by ring
    _ ≤ 1 / 4 := div_le_div_of_nonneg_right hDR (by norm_num)

theorem allocatedBufferedPhysicalChartRadius_inv_le_exp
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) {P : ℝ} (hP : 0 ≤ P)
    (hm : (m : ℝ) ≤ Real.exp P) (hq : (Fintype.card α : ℝ) ≤ P)
    (hallow : ((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5 ≤ P)
    (hCP : ∀ j, C j ≤ Real.exp P)
    (hNP : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp P)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ Real.exp P) (j : Fin m) :
    (allocatedBufferedPhysicalChartRadius (G := G) B α C j)⁻¹ ≤
      Real.exp (3 * (P + 1) + Fintype.card α + 2 +
        (j.val + 1 : ℕ) * (P + Fintype.card α + 1) + (6 * P + 6)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hunit : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hadd {a : ℝ} (ha : a ≤ Real.exp P) : a + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ 2 * Real.exp P := by linarith
      _ ≤ Real.exp 1 * Real.exp P := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) htwo 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hr := allocatedFullSiteRadius_le_exp B α hP hm hq
    ((allocatedSiteRootAllowance_le_exp α m).trans (Real.exp_le_exp.mpr hallow)) hNP
  have hCj := hC j
  have hCp := hadd (hCP j)
  have hIp := hadd (hIP j)
  have hden : 8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ) ≤
      Real.exp (6 * P + 6) := by
    calc
      _ ≤ Real.exp 3 * Real.exp (P + 1) * Real.exp (P + 1) * Real.exp (4 * P + 1) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hold := allocatedSiteChartRadius_inv_le_exp B α C hC hP hallow hCP hNP hIP j
  unfold allocatedBufferedPhysicalChartRadius
  by_cases h : allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j ≤
      1 / (8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) * (allocatedFullSiteRadius (G := G) B α : ℝ))
  · rw [min_eq_left h]
    exact hold.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  · rw [min_eq_right (le_of_not_ge h), one_div, inv_inv]
    exact hden.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))
local notation "rows" => (fun j => (Subtype.val : jets j → Finset α))
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "split" => coefficientJetAxisSplit jets I n grid
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))
local notation "chart" => mixedCoveredJetChart (O := jets) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := jets) (E := Q) U o b d quarter

theorem allocatedCoveredSiteTerm_supported_buffered_factorization
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j)
    (modulus : ℕ)
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (hsupport : ∀ s w, (∃ a, 2 * idealSiteBoxRadius α m < |w a|) → f s w = 0)
    (y : EuclideanJetLayers U jets) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) y =
      (allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedMaskedSiteEnvelope B U b S x modulus residue) y : ℂ) *
        ∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d (allocatedFullSiteRadius (G := G) B α)
          (allocatedFullSiteRadius_pos B α) (f s) (coveredBooleanSiteValue U y s) := by
  have hsmall' (j : Fin m) : R j ≤ allocatedPhysicalChartRadius (G := G) B α C (allocatedSiteRootAllowance α m) j :=
    (hsmall j).trans (allocatedBufferedPhysicalChartRadius_le_supported B α C j)
  by_cases hy : y ∈ chart '' region
  · obtain ⟨z, hz, rfl⟩ := hy
    have hinj := mixedCoveredJetChart_injOn U o b hb bW d quarter
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    rw [allocatedCoveredComplexProfileDensity, allocatedCoveredProfileDensity,
      restrictedComplexChartDensity_apply _ _ _ _ hinj hz,
      restrictedChartDensity_apply _ _ _ _ hinj hz, Complex.ofReal_one, one_mul, one_mul]
    by_cases hg : allocatedGridJetDensity B U b hR hσ S x u v rows
        (fun a => coefficientJetAxisEquiv jets I n z.1 a.val) = 0
    · simp only [allocatedCoveredFixedFactor, hg, zero_mul, zero_div, Complex.ofReal_zero]
    · by_cases hs : ∀ s a, |allocatedIdealSiteCoordinates B U b S (split z.1).2 s a| ≤ 2 * idealSiteBoxRadius α m
      · have hsites := mixedCoveredBooleanSiteValue_mem_quarter U o b d z
          (fun j => C j * (((Fintype.card (I j) : ℝ) + 1) * (allocatedSiteJetSize (G := G) B α j * R j)))
          (fun j => mul_nonneg (hC j) (mul_nonneg (by positivity)
            (mul_nonneg (allocatedSiteJetSize_nonneg B α j) (hR j).le)))
          (allocatedSiteBox_mixed_point_bound B U b hR hσ S x u v hσ1 o d z hg hs C hC hchart)
          (allocatedSiteChartRadius_budget B α C hC (fun j => (hR j).le) hsmall')
        have hbox := allocatedSiteBox_full_site_bound B U b hR hσ S x u v hσ1 z.1 hg hs
        rw [allocatedBufferedSiteChartFactor_product B U b S o hb bW d
          (allocatedFullSiteRadius (G := G) B α) (allocatedFullSiteRadius_pos B α) f z hsites hbox]
        simp only [allocatedMaskedSiteEnvelope, allocatedIdealSiteEnvelope, ite_eq_left hs,
          allocatedSiteTermDensity, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv]
        ring
      · obtain ⟨s, a, ha⟩ : ∃ s a, 2 * idealSiteBoxRadius α m <
            |allocatedIdealSiteCoordinates B U b S (split z.1).2 s a| := by
          simpa only [not_forall, not_le] using hs
        have hp : (∏ s, f s (allocatedIdealSiteCoordinates B U b S (split z.1).2 s)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ s) (hsupport s _ ⟨a, ha⟩)
        simp only [allocatedSiteTermDensity, hp, zero_div, mul_zero, allocatedMaskedSiteEnvelope,
          allocatedIdealSiteEnvelope, ite_eq_right hs, Complex.ofReal_zero, zero_mul]
  · rw [allocatedCoveredComplexProfileDensity, allocatedCoveredProfileDensity,
      restrictedComplexChartDensity_zero _ _ _ _ hy, restrictedChartDensity_zero _ _ _ _ hy,
      Complex.ofReal_zero, zero_mul]

theorem allocatedCoveredSiteTerm_supported_buffered_sum
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedBufferedPhysicalChartRadius (G := G) B α C j)
    (modulus : ℕ)
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet α (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    {T : Type*} [Fintype T] (c : T → ℂ)
    (f : T → Finset α → (LayerSamplerAxis I n → ℝ) → ℂ)
    (hsupport : ∀ i s w, (∃ a, 2 * idealSiteBoxRadius α m < |w a|) → f i s w = 0)
    (y : EuclideanJetLayers U jets) :
    (∑ i, c i * allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue (f i)) y) =
      (allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedMaskedSiteEnvelope B U b S x modulus residue) y : ℂ) *
        ∑ i, c i * ∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d
          (allocatedFullSiteRadius (G := G) B α) (allocatedFullSiteRadius_pos B α)
          (f i s) (coveredBooleanSiteValue U y s) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [allocatedCoveredSiteTerm_supported_buffered_factorization B U b hR hσ S x u v hb o bW d
    hσ1 C hC hchart hsmall modulus residue (f i) (hsupport i) y]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule _root_.Set _root_.OAI.Set VectorPolynomial
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (x : G → IntegerScalarCubeBox (Fin dim) S.value)
variable (u : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := Fin dim) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
variable (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "rows" => (fun j => (Subtype.val : jets j → Finset (Fin dim)))
local notation "quarter" => (fun j (_ : jets j) => standardLatticeClosedQuarterBox (J j))

theorem allocatedCoveredSiteTerm_supported_buffered_physical_factorization
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ C j * ‖w‖)
    (hsmall : ∀ j, R j ≤ allocatedBufferedPhysicalChartRadius (G := G) B (Fin dim) C j)
    (modulus : ℕ)
    (residue : ∀ j : Fin m, Matrix (BoundedBooleanJet (Fin dim) (j.val + 1))
      (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (f : Finset (Fin dim) → (LayerSamplerAxis I n → ℝ) → ℂ)
    (hsupport : ∀ s w, (∃ a, 2 * idealSiteBoxRadius (Fin dim) m < |w a|) → f s w = 0)
    {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (cube : X → (Unit ⊕ Fin dim) → ℤ) :
    allocatedCoveredComplexProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedSiteTermDensity B U b S x modulus residue f) (physicalCubeEuclideanSample U d p hm cube) =
      (allocatedCoveredProfileDensity B U b hR hσ S x u v rows hb o bW d quarter
        (allocatedMaskedSiteEnvelope B U b S x modulus residue) (physicalCubeEuclideanSample U d p hm cube) : ℂ) *
        ∏ s, allocatedBufferedSiteChartFactor B U b S o hb bW d (allocatedFullSiteRadius (G := G) B (Fin dim))
          (allocatedFullSiteRadius_pos B (Fin dim)) (f s)
          (physicalSingleSiteValue U d p hm (fun a => (physicalCubeVertexValue cube s a : ℝ))) := by
  have h := allocatedCoveredSiteTerm_supported_buffered_factorization B U b hR hσ S x u v hb o bW d
    hσ1 C hC hchart hsmall modulus residue f hsupport (physicalCubeEuclideanSample U d p hm cube)
  simpa only [coveredBooleanSiteValue_physical U d p hm hp cube] using h

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedUnitSiteEarlyBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (α : Type*) [Fintype α]

theorem allocatedBufferedPhysicalChartRadius_le_one
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) (j : Fin m) :
    allocatedBufferedPhysicalChartRadius (G := G) B α C j ≤ 1 := by
  have hCj := hC j
  have hr := allocatedFullSiteRadius_one_le (G := G) B α
  have hden : 1 ≤ 8 * (C j + 1) * ((Fintype.card (I j) : ℝ) + 1) *
      (allocatedFullSiteRadius (G := G) B α : ℝ) := by
    calc
      (1 : ℝ) ≤ 8 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by
        gcongr
        · linarith
        · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        · exact_mod_cast hr
  unfold allocatedBufferedPhysicalChartRadius
  apply (min_le_right _ _).trans
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hden)).2 hden

theorem allocatedBufferedPhysicalChartRadius_inv_le_exp_uniform
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j) {P : ℝ} (hP : 0 ≤ P)
    (hm : (m : ℝ) ≤ Real.exp P) (hq : (Fintype.card α : ℝ) ≤ P)
    (hallow : ((2 * m : ℕ) + 5) * (Fintype.card α : ℝ) + 5 ≤ P)
    (hCP : ∀ j, C j ≤ Real.exp P)
    (hNP : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ Real.exp P)
    (hIP : ∀ j, (Fintype.card (I j) : ℝ) ≤ Real.exp P) (j : Fin m) :
    (allocatedBufferedPhysicalChartRadius (G := G) B α C j)⁻¹ ≤
      Real.exp (((m : ℝ) + 10) * (P + Fintype.card α + 2)) := by
  apply (allocatedBufferedPhysicalChartRadius_inv_le_exp B α C hC hP hm hq hallow hCP hNP hIP j).trans
  apply Real.exp_le_exp.mpr
  have hj : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hfactor : 0 ≤ P + (Fintype.card α : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hj hfactor
  have hq0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedBufferedAmbientCutoff
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ}

local notation "single" => (fun _ : Fin m => Unit)
local notation "ambient" => JetAmbientIndex single J

theorem allocatedFullAmbientSiteCoordinates_norm_bound
    (hR : ∀ j, 0 < R j) (z : ambient → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hz : ∀ a, |allocatedFullAmbientSiteCoordinates (R := R) U b o z a| ≤ T)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (j : Fin m) :
    ‖(EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, (), k⟩)‖ ≤
      C j * (((Fintype.card (I j) : ℝ) + 1) * (T * R j)) := by
  let v := (EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, (), k⟩)
  let w := mixedRealCoordinates (euclideanSubspace (U j)) (b j) (o j) v
  have hu (i : I j) : |w.1 i| ≤ T * R j := by
    have h := hz ⟨j, .inl i⟩
    change |w.1 i / R j| ≤ T at h
    rw [abs_div, abs_of_pos (hR j)] at h
    exact (div_le_iff₀ (hR j)).mp h
  have hv (i : Fin (n j)) : |w.2 i| ≤ T * R j := by
    have h := hz ⟨j, .inr i⟩
    change |w.2 i / R j| ≤ T at h
    rw [abs_div, abs_of_pos (hR j)] at h
    exact (div_le_iff₀ (hR j)).mp h
  have h := mixedRealPoint_norm_le (euclideanSubspace (U j)) (b j) (o j) (hC j)
    (mul_nonneg hT (hR j).le) (hchart j) w.1 w.2 hu hv
  dsimp only [w] at h
  rw [Prod.mk.eta, mixedRealPoint_coordinates] at h
  exact h

variable (r : ℝ≥0) (hr : 0 < r)

noncomputable def allocatedBufferedAmbientCutoff (z : ambient → ℝ) : ℝ :=
  normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
    (allocatedFullAmbientSiteCoordinates (R := R) U b o z)

theorem allocatedBufferedAmbientCutoff_range (z : ambient → ℝ) :
    0 ≤ allocatedBufferedAmbientCutoff (R := R) U b o r hr z ∧
      allocatedBufferedAmbientCutoff (R := R) U b o r hr z ≤ 1 :=
  (normalizedCoordinateCutoff_spec (LayerSamplerAxis I n) r hr).2.2.1 _

theorem allocatedBufferedAmbientCutoff_lipschitz (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith ((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound / (2 * r)) *
      (K * ∑ j, C j * Fintype.card (J j)))
      (allocatedBufferedAmbientCutoff (R := R) U b o r hr) :=
  (normalizedCoordinateCutoff_spec (LayerSamplerAxis I n) r hr).2.2.2.2.2.comp
    (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR C hC K hK)

theorem allocatedBufferedAmbientCutoff_support (hR : ∀ j, 0 < R j)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (z : ambient → ℝ) (hz : allocatedBufferedAmbientCutoff (R := R) U b o r hr z ≠ 0) :
    ∀ a, |z a| ≤ 1 / 4 := by
  have hcoord := (normalizedCoordinateCutoff_spec (LayerSamplerAxis I n) r hr).2.2.2.2.1
    (allocatedFullAmbientSiteCoordinates (R := R) U b o z) hz
  rintro ⟨j, t, k⟩
  cases t
  have h := (allocatedFullAmbientSiteCoordinates_norm_bound U b o hR z (by positivity)
    hcoord C hC hchart j).trans (hbudget j)
  exact (PiLp.norm_apply_le ((EuclideanSpace.equiv (J j) ℝ).symm (fun k => z ⟨j, (), k⟩)) k).trans h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedReferenceIdealSampling
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]

def AllocatedProfileSamplingData
    (f g : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
      (allocatedPrincipalSides B U b S) →
      ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) → ℝ) → ℝ)
    (A : ℝ≥0) (C V : Fin m → ℝ≥0) (δF Merr L P : ℝ) : Prop :=
  ∃ Cf Cg Kf Kg : ℝ≥0,
    (∀ u, LipschitzWith Kf (f u)) ∧ (∀ u, LipschitzWith Kg (g u)) ∧
    (∀ u z, |f u z| ≤ Cf) ∧ (∀ u z, |g u z| ≤ Cg) ∧
    0 ≤ L ∧ (Fintype.card (JetAmbientIndex O J) : ℝ) ≤ L ∧ δF⁻¹ ≤ Real.exp L ∧
    (allocatedProfileErrorLip B U b S (O := O) A Cf Cg Kf Kg C V : ℝ) ≤ Real.exp L ∧
    Real.exp ((2 * L + 2) ^ 4) ≤ Real.exp P ∧
    Real.exp (2 * L * (2 * L + 2) ^ 4) * allocatedProfileErrorCap B U b S (O := O) A Cf Cg V ≤ Real.exp P ∧
    (∀ u, Integrable (allocatedUnmaskedLongProfileDensity B U b S (fun z => |f u z - g u z|))
      (allocatedLongJetReference B U b S O)) ∧
    (∀ u, (A : ℝ) * (∫ z, allocatedUnmaskedLongProfileDensity B U b S (fun v => |f u v - g u v|) z
      ∂allocatedLongJetReference B U b S O) ≤ Merr)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} {O : Fin m → Type*} [∀ j, Fintype (O j)]

variable (f g : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
    ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) → ℝ) → ℝ)
variable (A : ℝ≥0) (C V : Fin m → ℝ≥0)

theorem allocatedProfileSamplingData_mono {δF Merr Merr' L P P' : ℝ}
    (h : AllocatedProfileSamplingData B U b S f g A C V δF Merr L P)
    (hM : Merr ≤ Merr') (hP : P ≤ P') :
    AllocatedProfileSamplingData B U b S f g A C V δF Merr' L P' := by
  obtain ⟨Cf, Cg, Kf, Kg, hf, hg, hfb, hgb, hL, hamb, hδL,
    hLip, hfreq, hcoeff, hi, hmass⟩ := h
  exact ⟨Cf, Cg, Kf, Kg, hf, hg, hfb, hgb, hL, hamb, hδL, hLip,
    hfreq.trans (Real.exp_le_exp.mpr hP), hcoeff.trans (Real.exp_le_exp.mpr hP),
    hi, fun u => (hmass u).trans hM⟩

theorem allocatedProfileSamplingData_reference_accuracy {δF L P P' Psp E : ℝ}
    (h : AllocatedProfileSamplingData B U b S f g A C V δF (profileReferenceAccuracy Psp E) L P)
    (hPsp : 0 ≤ Psp) (hP : P ≤ P') :
    AllocatedProfileSamplingData B U b S f g A C V δF (Real.exp (-(E + 3))) L P' := by
  apply allocatedProfileSamplingData_mono B U b S f g A C V h _ hP
  apply Real.exp_le_exp.mpr
  have hs := coefficientErrorSpatialLog_nonneg hPsp
  change -(coefficientErrorSpatialLog Psp + E + 4) ≤ -(E + 3)
  linarith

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

theorem exists_allocated_actual_profile_sampling_data
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {D E p₀ w : ℝ} (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hE : 0 ≤ E) (hp₀ : 0 ≤ p₀) (hw : 0 ≤ w) :
    let gainLog := allocatedProfileGainLog m D p₀ w
    let ε := physicalIdealErrorShare E gainLog
    let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => O a.1)
      (α := α) hLayer A T E gainLog
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B)
        (O := fun a : LayerSamplerAxis I n => O a.1) (α := α) hLayer
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      (δ : ℝ)⁻¹ ≤ Real.exp e ∧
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
        {mesh : ℝ} (_hmesh0 : 0 ≤ mesh) (_hmesh1 : mesh ≤ 1)
        (_hmesh : 1 / (S.value : ℝ) ^ (layerTailDegree m + 1) ≤ mesh)
        (_hmeshBudget : mesh ≤ physicalIdealErrorShare E (gainLog + allocatedIdealMeshEnvelope m D P e))
        {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
        (_hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
        (_o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
        (_bW : ∀ j, Module.Basis (Q j) ℤ
          (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
        (period : ℕ) (_hperiodM : period ≤ M ^ (m + 1)) (_hM₀ : (M : ℝ) ≤ Real.exp p₀)
        (Cm : ℝ≥0) (_hCmw : (Cm : ℝ) ≤ Real.exp w)
        {lengthLog δF : ℝ} (_hlengthLog : 0 ≤ lengthLog)
        (_hlength : (S.value : ℝ) ≤ Real.exp lengthLog)
        (C V : Fin m → ℝ≥0)
        (_hC : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hV : ∀ j, (V j : ℝ) ≤ Real.exp P)
        (_hδF : δF⁻¹ ≤ Real.exp P),

      let ideal := physicalActiveProfileIdeal (G := G) (B := B) (G × Option α) hLayer
        (allocatedGridAxis (I := I) U basis S.value) (fun a => rows a.val.1)
        (fun a => R a.1) (fun a => hR a.1) δ
      let proxy := fun u => allocatedContinuousLongJetProxy B U basis S x u rows s hA
      let gain := Real.toNNReal (coefficientDeckPeriodCap O Q period) *
        Cm ^ Fintype.card (LayerSamplerAxis I n)
      let input := allocatedActualProfileInput m D P e gainLog lengthLog
      let L := allocatedProfileFourierInput input
      let Pout := allocatedProfileFourierOutput input
      P ≤ Pout ∧ AllocatedProfileSamplingData B U basis S proxy (fun _ => ideal)
        gain C V δF (Real.exp (-E)) L Pout := by
  dsimp only
  let gainLog := allocatedProfileGainLog m D p₀ w
  have hgainLog : 0 ≤ gainLog := allocatedProfileGainLog_nonneg m hdim.nonneg hp₀ hw
  let e := physicalIdealSmoothingLog (B := B) (O := fun a : LayerSamplerAxis I n => O a.1)
    (α := α) hLayer A T E gainLog
  have he : 0 ≤ e := physicalIdealSmoothingLog_nonneg hLayer A T hE hgainLog
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, hcontrol⟩ := exists_allocated_actual_profile_control
    (G := G) (α := α) (O := O) B ψ hψ hrange hzero hone A T hLip hTransition
    (physicalIdealErrorShare_pos E gainLog)
  have hδe : (δ : ℝ)⁻¹ ≤ Real.exp e := by
    rw [hδeq]
    exact physicalIdeal_smoothing_inverse_le_exp hLayer (fun a => Nat.succ_pos _)
      A T hE hgainLog
  refine ⟨δ, hδ, hδ1, hδeq, hδe, ht, ht1, ?_⟩
  intro J _ U basis R hR σ hσ hσt S x rows hrows hcard block s hA
    M hM hi P hP hMP hRP hRi hσi hcount mesh hmesh0 hmesh1 hmesh hmeshBudget
    Q _ hb o bW period hperiodM hM₀ Cm hCmw lengthLog δF hlengthLog hlength C V hC hV hδF
  let gain := Real.toNNReal (coefficientDeckPeriodCap O Q period) *
    Cm ^ Fintype.card (LayerSamplerAxis I n)
  have hdims := allocatedProfile_dimensions U basis o B hdim hb bW
  have hgain := allocatedProfileGain_le_exp B hdim hdims.2 M period hperiodM Cm hp₀ hw hM₀ hCmw
  have hfourier := allocatedActualProfile_fourier_budget B hdim U basis S
    hP he hgainLog hlengthLog hdims.1 (fun j => (hR j).le) hRi hδe gain hgain hlength C V hC hV hδF
  obtain ⟨hL, hPout, hamb, hδL, hLipOut, hfreq, hcoeff⟩ := hfourier
  have hprofile (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
      (allocatedPrincipalSides B U basis S)) :=
    hcontrol U basis hR hσ hσt S x u rows hrows hcard block s hA
      hM hi hP hMP hRP hRi hσi hcount hmesh0 hmesh1 hmesh
  let bound : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
  let Cp : ℝ≥0 := bound ^ Fintype.card (LayerSamplerAxis I n)
  let Ci : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
    R q.1.val.1)⁻¹‖₊ * δ⁻¹ ^ Fintype.card (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1)
  let Kp : ℝ≥0 := Fintype.card (LayerSamplerAxis I n) * bound * bound ^ Fintype.card (LayerSamplerAxis I n)
  let Ki : ℝ≥0 := ‖(∏ q : (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1),
    R q.1.val.1)⁻¹‖₊ *
    (affineProductProfileLip (Σ a : {a // ¬allocatedGridAxis (I := I) U basis S.value a}, O a.val.1) δ *
      NNReal.mk (Real.exp P) (Real.exp_pos P).le)
  refine ⟨hPout, Cp, Ci, Kp, Ki, (fun u => (hprofile u).1), (fun u => (hprofile u).2.1),
    (fun u => (hprofile u).2.2.1), (fun u => (hprofile u).2.2.2.1), hL, hamb, hδL,
    hLipOut, hfreq, hcoeff, (fun u => (hprofile u).2.2.2.2.1), ?_⟩
  intro u
  have hbudget := allocatedProfileError_mass_budget B hdim
    (allocatedGridAxis (I := I) U basis S.value) (allocatedLongIntegerSelect B U basis S (O := O))
    R (fun j => (hR j).le) hP he gain.coe_nonneg hRi hδe hgain le_rfl hmeshBudget
  exact (mul_le_mul_of_nonneg_left (hprofile u).2.2.2.2.2 gain.coe_nonneg).trans hbudget

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped NNReal Classical

def allocatedProfileAccuracyBudget {R : Type*} [Semiring R] (L P a : R) : R :=
  P + (2 * (L + a) + 2) ^ 4 + 2 * (L + a) * (2 * (L + a) + 2) ^ 4

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} {O : Fin m → Type*} [∀ j, Fintype (O j)]

variable (f g : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
    (allocatedPrincipalSides B U b S) →
    ((Σ a : {a // ¬allocatedGridAxis (I := I) U b S.value a}, O a.val.1) → ℝ) → ℝ)
variable (A : ℝ≥0) (C V : Fin m → ℝ≥0)

theorem allocatedProfileSamplingData_accuracy {δF δF' Merr L P a : ℝ}
    (h : AllocatedProfileSamplingData B U b S f g A C V δF Merr L P)
    (ha : 0 ≤ a) (hδ : δF'⁻¹ ≤ Real.exp a) :
    AllocatedProfileSamplingData B U b S f g A C V δF' Merr (L + a)
      (allocatedProfileAccuracyBudget L P a) := by
  obtain ⟨Cf, Cg, Kf, Kg, hf, hg, hfb, hgb, hL, hamb, _hδL,
    hLip, hfreq, hcoeff, hi, hmass⟩ := h
  have hLL : L ≤ L + a := le_add_of_nonneg_right ha
  have hLa : 0 ≤ L + a := add_nonneg hL ha
  have hfreq0 : 0 ≤ (2 * (L + a) + 2) ^ 4 := by positivity
  have hterm : 0 ≤ 2 * L * (2 * L + 2) ^ 4 := by positivity
  have hterm' : 0 ≤ 2 * (L + a) * (2 * (L + a) + 2) ^ 4 := by positivity
  have hP : 0 ≤ P := (by positivity : 0 ≤ (2 * L + 2) ^ 4).trans (Real.exp_le_exp.mp hfreq)
  have hcap : (allocatedProfileErrorCap B U b S (O := O) A Cf Cg V : ℝ) ≤ Real.exp P := by
    calc
      _ = 1 * (allocatedProfileErrorCap B U b S (O := O) A Cf Cg V : ℝ) := (one_mul _).symm
      _ ≤ Real.exp (2 * L * (2 * L + 2) ^ 4) *
          (allocatedProfileErrorCap B U b S (O := O) A Cf Cg V : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp hterm) (NNReal.coe_nonneg _)
      _ ≤ Real.exp P := hcoeff
  refine ⟨Cf, Cg, Kf, Kg, hf, hg, hfb, hgb, hLa, hamb.trans hLL,
    hδ.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hL)),
    hLip.trans (Real.exp_le_exp.mpr hLL), ?_, ?_, hi, hmass⟩
  · apply Real.exp_le_exp.mpr
    unfold allocatedProfileAccuracyBudget
    linarith only [hP, hterm']
  · calc
      _ ≤ Real.exp (2 * (L + a) * (2 * (L + a) + 2) ^ 4) * Real.exp P :=
        mul_le_mul_of_nonneg_left hcap (Real.exp_pos _).le
      _ = Real.exp (2 * (L + a) * (2 * (L + a) + 2) ^ 4 + P) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        unfold allocatedProfileAccuracyBudget
        linarith only [hfreq0]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable (m dim : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet (Fin dim) ((j : ℕ) + 1))
local notation "jetRows" => (fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin dim) ((j : ℕ) + 1) → Finset (Fin dim)))

theorem exists_allocated_reference_ideal_sampling :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {G : Type*} [Fintype G] [DecidableEq G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ) (x : G → IntegerScalarCubeBox (Fin dim) S.value)
    {Mk : ℕ} (hMk : 0 < Mk) (selection : Fin dim ↪ G)
    (hx : GoodScalarKernelTuple selection (1 / (Mk : ℝ)) Mk x)
    (_hqDim : dim ≤ m + 1)
    (s : ∀ j, jets j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (jetRows j)).submatrix id (s j)).det ≠ 0)
    (δ : ℝ≥0)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (bW : ∀ j, Basis (Q j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (modulus : ℕ) [NeZero modulus]
    (_hperiod : ∀ j, integerScalarLattice (jets j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (jetRows j)).mulVecLin.range)
    (_hperiodSp : integerScalarLattice (Unit ⊕ Fin dim) (modulus : ℤ) ≤
      pivotFullImage
        (selectedSpatialPivot (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns (fun a => (0 : ℤ) + (x a none : ℤ)) (scalarCubeDifferenceMatrix x) selection))
    {X : Type*} [Fintype X] [DecidableEq X]
    (q : X → ℕ) (_hq : ∀ t, 0 < q t)
    [NeZero (residueRefinedPeriod modulus q)]
    (reference : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      PrincipalAxisTuples (α := Fin dim) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (residue : PrincipalAxisTuples (α := Fin dim) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S) →
      (PrincipalTupleIndex (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
        (fun a => layerSamplerDegree I n a.val) → Option (Fin dim) → ZMod (residueRefinedPeriod modulus q)) →
      ∀ j, Matrix (jets j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (N : X → ℕ) (_hN : ∀ t, 0 < N t)
    {W τ ξ ρ : ℝ} (_hW : 0 ≤ W) (_hτ : 0 < τ) (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hρ : 0 < ρ)
    (_hsizeSp : ∀ t, 8 * (1 + W) * (q t : ℝ) * ρ ≤ (ξ * τ) * (N t : ℝ))
    (_hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (_hρshift : 2 * (Fintype.card (Option (LayerSamplerVariables G I n B)) *
      (2 * allocatedPhysicalEntryBudget B U b S (fun _ => 0))) ≤ ρ)
    (_hbudget : allocatedPhysicalRootBudget B U b S (fun _ => 0) ≤ W)
    (base : X → ℤ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X q))
    (_hmass : 0 < ∑' z, selectedResidueSmoothWeight q cells
      (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    {P Rrank ε : ℝ} (_hP : 0 ≤ P) (_hX : (Fintype.card X : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (Fin dim) × X) : ℝ) ≤ P)
    (_hτP : 1 / τ ≤ Real.exp P) (_hstride : ∀ t, (q t : ℝ) ≤ Real.exp P)
    (_hε : 0 < ε) (_hεP : 1 / ε ≤ Real.exp P)
    (_hsize : ∀ t, Real.exp ((P + K) ^ K) ≤ (N t : ℝ))
    (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun t => (N t : ℝ)) Rrank (U j) (p j))
    (_hRank : Real.exp ((P + K) ^ K) ≤ Rrank)
    (spatialMesh : ℝ) (_hspatialMesh : 0 < spatialMesh)
    {δf Merr L Psp E Dsp : ℝ} (_hδf : 0 < δf)
    (_hPsp : 0 ≤ Psp) (_hMPsp : (Mk : ℝ) ≤ Real.exp Psp)
    (_hperiodPsp : (modulus : ℝ) ≤ Real.exp (Psp ^ 2))
    (_hdimPsp : ((dim + 1 : ℕ) : ℝ) ≤ Psp) (_hGPsp : (Fintype.card G : ℝ) ≤ Psp)
    (_hXPsp : (Fintype.card X : ℝ) ≤ Psp)
    (_hDsp : Dsp ≤ Real.exp Psp) (_hWscale : W ≤ Dsp * (S.value : ℝ))
    (_hMerr : Merr ≤ profileReferenceAccuracy Psp E)
    (_hδfBudget : δf ≤ profileReferenceAccuracy Psp E)
    (_hεBudget : ε ≤ profileReferenceAccuracy Psp E),
    let Cm : ℝ≥0 := ⟨(layerKernelIndexBound m Mk : ℝ), Nat.cast_nonneg _⟩
    let gain := Real.toNNReal (coefficientDeckPeriodCap jets Q modulus) *
      Cm ^ Fintype.card (LayerSamplerAxis I n)
    AllocatedProfileSamplingData B U b S
      (fun u => allocatedContinuousLongJetProxy B U b S x u jetRows s hA)
      (fun _ => physicalActiveProfileIdeal (G := G) (B := B) (G × Option (Fin dim))
        (layerSamplerDegree I n) (allocatedGridAxis (I := I) U b S.value)
        (fun a => jetRows a.val.1) (fun a => R a.1) (fun a => hR a.1) δ)
      gain C V δf Merr L P →
    ∀ (test : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ), (∀ w, ‖test w‖ ≤ 1) →
    ∀ Z : ℝ, 1 / 2 ≤ Z →
    ‖allocatedRefinedTupleReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus s hA q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z -
      allocatedRefinedIdealReference (τ := τ) (ξ := ξ)
        B U b hR hσ S x jetRows X hMk selection hx modulus q reference residue hb o bW d
        N _hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm) test Z δ‖ ≤ Real.exp (-E) := by
  obtain ⟨K, hK, hwindow⟩ := exists_allocated_reference_profile_window_bound m dim
  refine ⟨K, hK, ?_⟩
  intro G _ _ I _ n B _ J _ U b R σ hR hσ S x Mk hMk selection hx hqDim s hA δ _ hb o Q _ bW d _ C V hC hV ν _ _
    modulus _ hperiod hperiodSp X _ _ q hq _ reference residue N hN W τ ξ ρ hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm P Rrank ε hP hX hdim hτP hstride hε hεP hsize hrank hRank
    spatialMesh hspatialMesh δf Merr L Psp E Dsp hδf hPsp hMPsp hperiodPsp hdimPsp hGPsp hXPsp
    hDsp hWscale hMerr hδfBudget hεBudget Cm gain hdata test htest Z hZ
  obtain ⟨Cf, Cg, Kf, Kg, hf, hg, hfb, hgb, hL, hamb, hδL, hLip, hfreq, hcoeff, hi, hmassProfile⟩ := hdata
  have hCm : 1 ≤ (Cm : ℝ) := by
    change (1 : ℝ) ≤ (layerKernelIndexBound m Mk : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (pow_pos hMk (m * 2 ^ (m + 1)))
  have hmasks u r j z := allocatedIntegerKernelMask_bound B U b S x jetRows hMk selection hx
    (by simpa only [Fintype.card_fin] using hqDim) (fun _ => Subtype.val_injective)
    (fun _ z => z.property) j modulus (residue u r j) z
  have hwindowBound := hwindow B U b hR hσ S x hMk selection hx hb o bW d C V hC hV ν
    modulus hperiod hperiodSp q hq reference residue N hN hW hτ hξ hξ1 hρ hsizeSp hρ8 hρshift
    hbudget base cells hmass p hp hm hP hX hdim hτP hstride hε hεP hsize hrank hRank
    spatialMesh hspatialMesh Cm hCm hmasks _ _ Cf Cg Kf Kg hf hg hfb hgb
    hδf hL hamb hδL hLip hfreq hcoeff hi Merr hmassProfile test htest
  have hS1 : 1 ≤ (S.value : ℝ) := by exact_mod_cast S.positive
  have hsp := coefficientErrorSpatialFactor_exp_bound dim X selection hPsp hMk hMPsp
    hperiodPsp hdimPsp hGPsp hXPsp hS1 hW hDsp hWscale
  apply allocatedRefinedTupleReference_ideal_exp_error B U b hR hσ S x jetRows X hMk selection hx modulus
    s hA q reference residue hb o bW d N hW spatialMesh base cells (physicalCubeEuclideanSample U d p hm)
    test Z δ hsp.1 hsp.2 hMerr hδfBudget hεBudget hZ
  have hactual : allocatedRefinedReferenceProfile B U b hR hσ S x jetRows X modulus s hA q reference residue hb o bW d =
      fun u r => allocatedCoveredProfileDensity B U b hR hσ S x u (reference u r) jetRows hb o bW d
        (fun j _ => standardLatticeClosedQuarterBox (J j))
        (allocatedLongProfileDensity B U b S x jetRows modulus (residue u r)
          (allocatedContinuousLongJetProxy B U b S x u jetRows s hA)) := by
    funext u r
    exact allocatedRefinedReferenceProfile_as_covered B U b hR hσ S x jetRows X modulus s hA q reference residue hb o bW d u r
  rw [hactual]
  unfold allocatedRefinedIdealProfile
  intro u r
  simpa only [mul_assoc] using hwindowBound u r

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NormalizedTwistProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped NNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {pw cw pv cv P : ℝ} {Lw Lv : ℝ≥0}

 theorem productUniform_exp_bounds
    (W : NormalizedPolynomialTwist X Y pw cw Lw)
    (V : NormalizedPolynomialTwist X Y pv cv Lv)
    (hP : 0 ≤ P) (hLw : (Lw : ℝ) ≤ Real.exp P) (hLv : (Lv : ℝ) ≤ Real.exp P)
    (hpw : pw ≤ Real.exp P) (hcw : cw ≤ Real.exp P)
    (hpv : pv ≤ Real.exp P) (hcv : cv ≤ Real.exp P) :
    ((Lw * max 1 (Real.toNNReal cv) + Lv * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤
        Real.exp (2 * P + 1) ∧
      ((W.productUniform V).cover : ℝ) ≤ Real.exp (2 * P + 1) ∧
      ((W.productUniform V).modulus : ℝ) ≤ Real.exp (2 * P + 1) := by
  have hmax {c : ℝ} (hc : c ≤ Real.exp P) :
      ((max 1 (Real.toNNReal c) : ℝ≥0) : ℝ) ≤ Real.exp P := by
    simp only [NNReal.coe_max, NNReal.coe_one]
    exact max_le (Real.one_le_exp hP) (max_le hc (Real.exp_pos _).le)
  have hsum :
      ((Lw * max 1 (Real.toNNReal cv) + Lv * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤
        2 * Real.exp (2 * P) := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
    have h1 := mul_le_mul hLw (hmax hcv)
      (NNReal.coe_nonneg (max 1 (Real.toNNReal cv))) (Real.exp_pos P).le
    have h2 := mul_le_mul hLv (hmax hcw)
      (NNReal.coe_nonneg (max 1 (Real.toNNReal cw))) (Real.exp_pos P).le
    have he : Real.exp P * Real.exp P = Real.exp (2 * P) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he] at h1 h2
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
  have hshift : 2 * Real.exp (2 * P) ≤ Real.exp (2 * P + 1) := by
    calc
      _ ≤ Real.exp 1 * Real.exp (2 * P) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmul {a b : ℕ} (ha : (a : ℝ) ≤ Real.exp P) (hb : (b : ℝ) ≤ Real.exp P) :
      ((a * b : ℕ) : ℝ) ≤ Real.exp (2 * P + 1) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul ha hb (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hsum.trans hshift,
    hmul (W.cover_bound.trans hcw) (V.cover_bound.trans hcv),
    hmul (W.modulus_bound.trans hpw) (V.modulus_bound.trans hpv)⟩

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualForecastDataNativeProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped NNReal

theorem forecastNormalizedTwist_mem_fixed_native_family
    {X Ω : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0} {budget : ℝ}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (hperiod : periodCap ≤ Real.exp budget) (hcover : coverCap ≤ Real.exp budget)
    (hL : (L : ℝ) ≤ Real.exp budget) (hbudget : 2 ≤ budget)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) :
    (fun t => W.eval N poly (sample t)) ∈ twistedNativeSampleFunctions w degree budget sample
      (fun (V : NormalizedPolynomialTwist X (Σ j, J j) (Real.exp budget) (Real.exp budget)
        ⟨Real.exp budget, Real.exp_nonneg _⟩) t => V.eval N poly (sample t)) := by
  let V := W.mono hperiod hcover (show L ≤ ⟨Real.exp budget, Real.exp_nonneg _⟩ from hL)
  have h := normalizedTwist_eval_mem_twistedNativeSampleFunctions V N poly sample w degree hbudget
  have he : (fun t => V.eval N poly (sample t)) = (fun t => W.eval N poly (sample t)) := rfl
  rw [he] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped NNReal

theorem forecastBufferedTwist_lipschitz_exp_bound {P : ℝ} (hP : 0 ≤ P)
    (q : ℕ) (L Lcoord Lcut : ℝ≥0)
    (hq : (q : ℝ) ≤ Real.exp P) (hL : (L : ℝ) ≤ Real.exp P)
    (hcoord : (Lcoord : ℝ) ≤ Real.exp P) (hcut : (Lcut : ℝ) ≤ Real.exp P) :
    ((Lcut * q + max ((L * max 1 Lcoord) * max 1 (q : ℝ≥0)) (4 * q) : ℝ≥0) : ℝ) ≤
      Real.exp (3 * P + 3) := by
  have hone : (1 : ℝ) ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have he2 : Real.exp P * Real.exp P = Real.exp (2 * P) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he3 : Real.exp (2 * P) * Real.exp P = Real.exp (3 * P) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod : (L : ℝ) * max 1 (Lcoord : ℝ) * max 1 (q : ℝ) ≤ Real.exp (3 * P) := by
    calc
      _ ≤ (Real.exp P * Real.exp P) * Real.exp P :=
        mul_le_mul (mul_le_mul hL (max_le hone hcoord) (by positivity) (Real.exp_pos _).le)
          (max_le hone hq) (by positivity) (by positivity)
      _ = _ := by rw [he2, he3]
  have hfirst : (Lcut : ℝ) * q ≤ Real.exp (2 * P) := by
    exact (mul_le_mul hcut hq (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq he2
  have he23 : Real.exp (2 * P) ≤ Real.exp (3 * P) := Real.exp_le_exp.mpr (by linarith)
  have he13 : Real.exp P ≤ Real.exp (3 * P) := Real.exp_le_exp.mpr (by linarith)
  have hfour : (4 : ℝ) * q ≤ 4 * Real.exp (3 * P) :=
    mul_le_mul_of_nonneg_left (hq.trans he13) (by norm_num)
  have hmax : max ((L : ℝ) * max 1 (Lcoord : ℝ) * max 1 (q : ℝ)) (4 * q) ≤
      4 * Real.exp (3 * P) := max_le (hprod.trans (by nlinarith [Real.exp_pos (3 * P)])) hfour
  have hfive : (5 : ℝ) ≤ Real.exp 3 := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    norm_num at h ⊢
    linarith
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_max, NNReal.coe_one,
    NNReal.coe_ofNat]
  calc
    _ ≤ 5 * Real.exp (3 * P) := by linarith [hfirst.trans he23]
    _ ≤ Real.exp 3 * Real.exp (3 * P) :=
      mul_le_mul_of_nonneg_right hfive (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem forecastBufferedTwist_mem_early_native_family
    {X Ω : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (hP : 0 ≤ P) (q : ℕ) (L Lcoord Lcut : ℝ≥0)
    (hq : (q : ℝ) ≤ Real.exp P) (hL : (L : ℝ) ≤ Real.exp P)
    (hcoord : (Lcoord : ℝ) ≤ Real.exp P) (hcut : (Lcut : ℝ) ≤ Real.exp P)
    (W : NormalizedPolynomialTwist X (Σ j, J j) q q
      (Lcut * q + max ((L * max 1 Lcoord) * max 1 (q : ℝ≥0)) (4 * q)))
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) :
    (fun t => W.eval N poly (sample t)) ∈ twistedNativeSampleFunctions w degree (3 * P + 3) sample
      (fun (V : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * P + 3)) (Real.exp (3 * P + 3))
        ⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩) t => V.eval N poly (sample t)) := by
  have hq' : (q : ℝ) ≤ Real.exp (3 * P + 3) :=
    hq.trans (Real.exp_le_exp.mpr (by linarith))
  exact forecastNormalizedTwist_mem_fixed_native_family W hq' hq'
    (forecastBufferedTwist_lipschitz_exp_bound hP q L Lcoord Lcut hq hL hcoord hcut)
    (by linarith) N poly sample w degree

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

theorem forecastFiniteTwists_common_family
    {X Ω Term : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (localBudget Pnative : ℝ) (hPn : 0 ≤ Pnative)
    (twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) :
    let budget := max localBudget (3 * Pnative + 3)
    (∀ t, (fun ω => (twists t).eval N poly (sample ω)) ∈
      twistedNativeSampleFunctions w degree budget sample
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) ω =>
            W.eval N poly (sample ω))) ∧
    (twistedNativeSampleFunctions w degree localBudget sample
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp localBudget) (Real.exp localBudget)
          ⟨Real.exp localBudget, Real.exp_nonneg _⟩) ω => W.eval N poly (sample ω)) ⊆
      twistedNativeSampleFunctions w degree budget sample
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) ω =>
            W.eval N poly (sample ω))) := by
  intro budget
  have hle : 3 * Pnative + 3 ≤ budget := le_max_right _ _
  have hbudget : 2 ≤ budget := (show 2 ≤ 3 * Pnative + 3 by linarith).trans hle
  refine ⟨?_, normalizedNativeSampleFunctions_mono N poly w degree sample (le_max_left _ _)⟩
  intro t
  exact forecastNormalizedTwist_mem_fixed_native_family (twists t)
    (Real.exp_le_exp.mpr hle) (Real.exp_le_exp.mpr hle) (Real.exp_le_exp.mpr hle)
    hbudget N poly sample w degree

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {X Ω Forecast : Type*} [Fintype X]
variable {Term : Forecast → Type*} {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem centeredForecastTwist_mem_common_family
    {sample : Ω → X → ℤ} {w : X → ℕ} {degree : ℕ}
    (localBudget Pnative : ℝ) (hPn : 0 ≤ Pnative)
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Forecast → ∀ j, J j → ℝ) (f : Forecast) (i : Term f) :
    let budget := max localBudget (3 * Pnative + 3)
    (fun ω => ((twists f i).shiftConstant (c f)).eval N poly (sample ω)) ∈
      twistedNativeSampleFunctions w degree budget sample
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) ω =>
            W.eval N poly (sample ω)) := by
  exact (forecastFiniteTwists_common_family localBudget Pnative hPn
    (fun i => (twists f i).shiftConstant (c f)) N poly sample w degree).1 i

theorem centeredForecastTwist_eval_mem_common_family
    {sample : Ω → X → ℤ} {w : X → ℕ} {degree : ℕ}
    (localBudget Pnative : ℝ) (hPn : 0 ≤ Pnative)
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Forecast → ∀ j, J j → ℝ) (f : Forecast) (i : Term f) :
    let budget := max localBudget (3 * Pnative + 3)
    (fun ω => (twists f i).eval N (fun j => subtractConstant (c f j) (poly j)) (sample ω)) ∈
      twistedNativeSampleFunctions w degree budget sample
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩) ω =>
            W.eval N poly (sample ω)) := by
  intro budget
  have he :
      (fun ω => ((twists f i).shiftConstant (c f)).eval N poly (sample ω)) =
      (fun ω => (twists f i).eval N (fun j => subtractConstant (c f j) (poly j)) (sample ω)) := by
    funext ω
    exact (twists f i).eval_shiftConstant (c f) N poly (sample ω)
  rw [← he]
  exact centeredForecastTwist_mem_common_family localBudget Pnative hPn twists N poly c f i

theorem centeredForecastTwist_sum_eq
    [∀ f, Fintype (Term f)] {periodCap coverCap : ℝ} {L : ℝ≥0}
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (coeff : ∀ f, Term f → ℂ)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Forecast → ∀ j, J j → ℝ) (f : Forecast) (u : X → ℤ) :
    (∑ i, coeff f i * ((twists f i).shiftConstant (c f)).eval N poly u) =
      ∑ i, coeff f i * (twists f i).eval N (fun j => subtractConstant (c f j) (poly j)) u := by
  simp only [NormalizedPolynomialTwist.eval_shiftConstant]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_centered_forecast_twist_model
    {Center Ω T X Forecast : Type*} [MeasurableSpace Center] [Nonempty Forecast] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (localBudget Pnative : ℝ) (hlocalBudget : 0 ≤ localBudget) (hPnative : 0 ≤ Pnative)
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : Measure Center) [IsProbabilityMeasure μ]
    (law : Center → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (forecast : Forecast → integerBox N → ℂ)
    {u p P massLog K C forecastCap εtail : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hmassLog : 0 ≤ massLog)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hforecastCapP : forecastCap ≤ Real.exp p)
    (hP : u + 2 * p +
      max (max localBudget (3 * Pnative + 3)) (2 * u + 4 * p + massLog + 20) + 32 ≤ P)
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp localBudget) (Real.exp localBudget)
          ⟨Real.exp localBudget, Real.exp_nonneg _⟩)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) 0 localBudget
          (fun u : integerBox N => u.val) G) ∧
        Real.exp (-localBudget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ)
    (centerConstant : Forecast → ∀ j, J j → ℝ)
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog)
    (happrox : ∀ f v, ‖forecast f v - ∑ i, coefficient f i *
      (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
        Real.exp (-(2 * u + 4 * p + 12)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy P)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Q := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) 0 commonBudget
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : Center × Ω → ℂ, Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ law) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤ Real.exp (-u) := by
  intro commonBudget Q
  have hlocalCommon : localBudget ≤ commonBudget := le_max_left _ _
  have hcommon : 0 ≤ commonBudget := hlocalBudget.trans hlocalCommon
  obtain ⟨hQ, _, hcommonQ, hthreshold, hgain, _⟩ :=
    forecastAugmented_model_parameters hu hp hmassLog hcommon
  let shifted := fun f i => (twists f i).shiftConstant (centerConstant f)
  let atom := fun f i (v : integerBox N) => (shifted f i).eval N poly v.val
  have hatom (f) (i) : atom f i ∈
      twistedNativeSampleFunctions (1 : X → ℕ) 0 commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) v => W.eval N poly v.val) :=
    centeredForecastTwist_mem_common_family localBudget Pnative hPnative
      twists N poly centerConstant f i
  have happrox' (f) (v : integerBox N) :
      ‖forecast f v - ∑ i, coefficient f i * atom f i v‖ ≤
        forecastAugmentedUnitThreshold u p K C forecastCap / 8 := by
    have he := (happrox f v).trans (forecastAugmented_approximation_precision
      hu hp hK (zero_le_one.trans hC) hKp hCp hforecastCapP)
    change ‖forecast f v - ∑ i, coefficient f i *
      ((twists f i).shiftConstant (centerConstant f)).eval N poly v.val‖ ≤ _
    rw [centeredForecastTwist_sum_eq twists coefficient N poly centerConstant f v.val]
    exact he
  have hdetectCommon (signal : (X → ℤ) → ℂ)
      (hsignal : ∀ v, ‖signal v‖ ≤ 1)
      (hzero : ∀ v, v ∉ integerBox N → signal v = 0)
      (hlarge : forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal) :
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) 0 commonBudget
          (fun v : integerBox N => v.val) G) ∧
        Real.exp (-Q) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun v => signal v.val)
          (fun v => star (W.eval N poly v.val) * G v)‖ := by
    obtain ⟨W, G, hG, hc⟩ := hdetect signal hsignal hzero hlarge
    have he : Real.exp localBudget ≤ Real.exp commonBudget := Real.exp_le_exp.mpr hlocalCommon
    let W' := W.mono he he
      (show (⟨Real.exp localBudget, Real.exp_nonneg _⟩ : ℝ≥0) ≤
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩ from he)
    refine ⟨W', G, hG.map (fun model => model.mono hlocalCommon), ?_⟩
    exact hgain.trans ((Real.exp_le_exp.mpr (neg_le_neg hlocalCommon)).trans hc)
  exact exists_averaged_normalizedTwist_forecast_joint_model N poly μ law hweight
    physical site hphysical slices tests (1 : X → ℕ) 0 commonBudget forecast
    hu hp hQ hmassLog hK hC hforecastCap hKp hCp hforecastCapP hthreshold hP
    hslices hsize htests hforecast hdetectCommon Term coefficient atom hatom
    (Real.exp_nonneg massLog) le_rfl hmass happrox' hexcess htail input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_fixedLaw_centered_forecast_twist_model (s : ℕ)
    {Ω T X Forecast : Type*} [Nonempty Forecast] [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (localBudget Pnative : ℝ) (hlocalBudget : 0 ≤ localBudget) (hPnative : 0 ≤ Pnative)
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (law : FiniteProbabilityWeights Ω)
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (forecast : Forecast → integerBox N → ℂ)
    {u p P massLog K C forecastCap εtail : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hmassLog : 0 ≤ massLog)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hforecastCapP : forecastCap ≤ Real.exp p)
    (hP : u + 2 * p +
      max (max localBudget (3 * Pnative + 3)) (2 * u + 4 * p + massLog + 20) + 32 ≤ P)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm law site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp localBudget) (Real.exp localBudget)
          ⟨Real.exp localBudget, Real.exp_nonneg _⟩)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) s localBudget
          (fun u : integerBox N => u.val) G) ∧
        Real.exp (-localBudget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ)
    (centerConstant : Forecast → ∀ j, J j → ℝ)
    (twists : ∀ f, Term f → NormalizedPolynomialTwist X (Σ j, J j)
      (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩)
    (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog)
    (happrox : ∀ f v, ‖forecast f v - ∑ i, coefficient f i *
      (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
        Real.exp (-(2 * u + 4 * p + 12)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass (law.siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy P)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Q := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) s commonBudget
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm law physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) := by
  intro commonBudget Q
  have hlocalCommon : localBudget ≤ commonBudget := le_max_left _ _
  have hcommon : 0 ≤ commonBudget := hlocalBudget.trans hlocalCommon
  obtain ⟨hQ, _, hcommonQ, hthreshold, hgain, _⟩ :=
    forecastAugmented_model_parameters hu hp hmassLog hcommon
  let shifted := fun f i => (twists f i).shiftConstant (centerConstant f)
  let atom := fun f i (v : integerBox N) => (shifted f i).eval N poly v.val
  have hatom (f) (i) : atom f i ∈
      twistedNativeSampleFunctions (1 : X → ℕ) s commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) v => W.eval N poly v.val) :=
    centeredForecastTwist_mem_common_family localBudget Pnative hPnative
      twists N poly centerConstant f i
  have happrox' (f) (v : integerBox N) :
      ‖forecast f v - ∑ i, coefficient f i * atom f i v‖ ≤
        forecastAugmentedUnitThreshold u p K C forecastCap / 8 := by
    have he := (happrox f v).trans (forecastAugmented_approximation_precision
      hu hp hK (zero_le_one.trans hC) hKp hCp hforecastCapP)
    change ‖forecast f v - ∑ i, coefficient f i *
      ((twists f i).shiftConstant (centerConstant f)).eval N poly v.val‖ ≤ _
    rw [centeredForecastTwist_sum_eq twists coefficient N poly centerConstant f v.val]
    exact he
  have hdetectCommon (signal : (X → ℤ) → ℂ)
      (hsignal : ∀ v, ‖signal v‖ ≤ 1)
      (hzero : ∀ v, v ∉ integerBox N → signal v = 0)
      (hlarge : forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm law site slices tests signal) :
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩) (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) s commonBudget
          (fun v : integerBox N => v.val) G) ∧
        Real.exp (-Q) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun v => signal v.val)
          (fun v => star (W.eval N poly v.val) * G v)‖ := by
    obtain ⟨W, G, hG, hc⟩ := hdetect signal hsignal hzero hlarge
    have he : Real.exp localBudget ≤ Real.exp commonBudget := Real.exp_le_exp.mpr hlocalCommon
    let W' := W.mono he he
      (show (⟨Real.exp localBudget, Real.exp_nonneg _⟩ : ℝ≥0) ≤
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩ from he)
    refine ⟨W', G, hG.map (fun model => model.mono hlocalCommon), ?_⟩
    exact hgain.trans ((Real.exp_le_exp.mpr (neg_le_neg hlocalCommon)).trans hc)
  exact exists_normalizedTwist_forecast_model N poly law
    physical site hphysical slices tests (1 : X → ℕ) s commonBudget forecast
    hu hp hQ hmassLog hK hC hforecastCap hKp hCp hforecastCapP hthreshold hP
    hsize htests hforecast hdetectCommon Term coefficient atom hatom
    (Real.exp_nonneg massLog) le_rfl hmass happrox' hexcess htail input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

structure ActualForecastData (N : X → ℕ)
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (Pnative massLog capLog E : ℝ) where
  target : integerBox N → ℂ
  centerConstant : ∀ j, J j → ℝ
  Term : Type
  [fintypeTerm : Fintype Term]
  coefficient : Term → ℂ
  twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
    (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
    ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩
  cap : ∀ v, ‖target v‖ ≤ Real.exp capLog
  mass : (∑ i, ‖coefficient i‖) ≤ Real.exp massLog
  approximation : ∀ v, ‖target v - ∑ i, coefficient i *
    (twists i).eval N (fun j => subtractConstant (centerConstant j) (originalpoly j)) v.val‖ ≤
      Real.exp (-E)

attribute [instance] ActualForecastData.fintypeTerm

namespace ActualForecastData

variable (N : X → ℕ) (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (Pnative massLog capLog E : ℝ)

noncomputable def zero : ActualForecastData N originalpoly Pnative massLog capLog E where
  target := fun _ => 0
  centerConstant := fun _ _ => 0
  Term := Empty
  coefficient := fun i => nomatch i
  twists := fun i => nomatch i
  cap := fun _ => by simpa only [norm_zero] using Real.exp_nonneg capLog
  mass := by simpa using Real.exp_nonneg massLog
  approximation := fun _ => by simpa using Real.exp_nonneg (-E)

@[simp] theorem zero_target (v : integerBox N) :
    (zero N originalpoly Pnative massLog capLog E).target v = 0 := rfl

@[simp] theorem zero_centerConstant (j : Fin m) (i : J j) :
    (zero N originalpoly Pnative massLog capLog E).centerConstant j i = 0 := rfl

end ActualForecastData

variable {N : X → ℕ} {originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
variable {Pnative massLog capLog E : ℝ} {F : Type*}

noncomputable def actualForecastOptionFamily
    (data : F → ActualForecastData N originalpoly Pnative massLog capLog E) :
    Option F → ActualForecastData N originalpoly Pnative massLog capLog E
  | none => ActualForecastData.zero N originalpoly Pnative massLog capLog E
  | some f => data f

@[simp] theorem actualForecastOptionFamily_some
    (data : F → ActualForecastData N originalpoly Pnative massLog capLog E) (f : F) :
    actualForecastOptionFamily data (some f) = data f := rfl

@[simp] theorem actualForecastOptionFamily_none_target
    (data : F → ActualForecastData N originalpoly Pnative massLog capLog E)
    (v : integerBox N) : (actualForecastOptionFamily data none).target v = 0 := rfl

@[simp] theorem actualForecastOptionFamily_none_centerConstant
    (data : F → ActualForecastData N originalpoly Pnative massLog capLog E)
    (j : Fin m) (i : J j) :
    (actualForecastOptionFamily data none).centerConstant j i = 0 := rfl

theorem actualForecastOptionFamily_bounds
    (data : F → ActualForecastData N originalpoly Pnative massLog capLog E) :
    (∀ f v, ‖(actualForecastOptionFamily data f).target v‖ ≤ Real.exp capLog) ∧
    (∀ f, (∑ i, ‖(actualForecastOptionFamily data f).coefficient i‖) ≤ Real.exp massLog) ∧
    (∀ f v, ‖(actualForecastOptionFamily data f).target v -
      ∑ i, (actualForecastOptionFamily data f).coefficient i *
        ((actualForecastOptionFamily data f).twists i).eval N
          (fun j => subtractConstant ((actualForecastOptionFamily data f).centerConstant j)
            (originalpoly j)) v.val‖ ≤ Real.exp (-E)) :=
  ⟨fun f => (actualForecastOptionFamily data f).cap,
    fun f => (actualForecastOptionFamily data f).mass,
    fun f => (actualForecastOptionFamily data f).approximation⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.ActualForecastData
open scoped BigOperators NNReal

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {N : X → ℕ} {originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
variable {Pnative massLog capLog E : ℝ}
variable (data : ActualForecastData N originalpoly Pnative massLog capLog E)

theorem native_product_lipschitz_bound
    (_data : ActualForecastData N originalpoly Pnative massLog capLog E)
    {pw cw Ptest : ℝ} {Lw : ℝ≥0}
    (_W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (hPtest : 0 ≤ Ptest) (hLw : (Lw : ℝ) ≤ Real.exp Ptest)
    (hcw : cw ≤ Real.exp Ptest) :
    ((Lw * max 1 (Real.toNNReal (Real.exp (3 * Pnative + 3))) +
      ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩ * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤
      Real.exp (2 * max Ptest (3 * Pnative + 3) + 1) := by
  let P := max Ptest (3 * Pnative + 3)
  have hP : 0 ≤ P := hPtest.trans (le_max_left _ _)
  have ht : Real.exp Ptest ≤ Real.exp P := Real.exp_le_exp.mpr (le_max_left _ _)
  have hn : Real.exp (3 * Pnative + 3) ≤ Real.exp P :=
    Real.exp_le_exp.mpr (le_max_right _ _)
  have hmax {c : ℝ} (hc : c ≤ Real.exp P) :
      ((max 1 (Real.toNNReal c) : ℝ≥0) : ℝ) ≤ Real.exp P := by
    simp only [NNReal.coe_max, NNReal.coe_one]
    exact max_le (Real.one_le_exp hP) (max_le hc (Real.exp_pos _).le)
  have h1 := mul_le_mul (hLw.trans ht) (hmax hn)
    (NNReal.coe_nonneg (max 1 (Real.toNNReal (Real.exp (3 * Pnative + 3)))))
    (Real.exp_pos P).le
  have h2 := mul_le_mul hn (hmax (hcw.trans ht))
    (NNReal.coe_nonneg (max 1 (Real.toNNReal cw))) (Real.exp_pos P).le
  have he : Real.exp P * Real.exp P = Real.exp (2 * P) := by
    rw [← Real.exp_add]; congr 1; ring
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
  calc
    _ ≤ 2 * Real.exp (2 * P) := by
      change (Lw : ℝ) * ((max 1 (Real.toNNReal (Real.exp (3 * Pnative + 3))) : ℝ≥0) : ℝ) +
        Real.exp (3 * Pnative + 3) * ((max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ _
      rw [he] at h1 h2
      linarith
    _ ≤ Real.exp 1 * Real.exp (2 * P) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [P]; ring

theorem native_product_bounds
    {pw cw Ptest : ℝ} {Lw : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (hPtest : 0 ≤ Ptest) (hLw : (Lw : ℝ) ≤ Real.exp Ptest)
    (hpw : pw ≤ Real.exp Ptest) (hcw : cw ≤ Real.exp Ptest) :
    let P := max Ptest (3 * Pnative + 3)
    ∀ i : data.Term,
      ((Lw * max 1 (Real.toNNReal (Real.exp (3 * Pnative + 3))) +
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩ * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤
          Real.exp (2 * P + 1) ∧
      ((W.cover * (data.twists i).cover : ℕ) : ℝ) ≤ Real.exp (2 * P + 1) ∧
      ((W.modulus * (data.twists i).modulus : ℕ) : ℝ) ≤ Real.exp (2 * P + 1) := by
  intro P i
  have ht : Real.exp Ptest ≤ Real.exp P := Real.exp_le_exp.mpr (le_max_left _ _)
  have hn : Real.exp (3 * Pnative + 3) ≤ Real.exp P := Real.exp_le_exp.mpr (le_max_right _ _)
  exact W.productUniform_exp_bounds (data.twists i) (hPtest.trans (le_max_left _ _))
    (hLw.trans ht) hn (hpw.trans ht) (hcw.trans ht) hn hn

end Erdos3.VectorPolynomial.ActualForecastData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastNativePullbackBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal BigOperators

variable {X : Type*} [Fintype X]

noncomputable def forecastNormalizedSpatialCoordinates (base : X → ℤ) (N : X → ℕ)
    (τ : ℝ) (x : X → ℝ) : (Σ _ : X, Unit ⊕ Empty) → ℝ :=
  fun a => 8 * (x a.1 - (base a.1 : ℝ) / N a.1) / τ

theorem forecastNormalizedSpatialCoordinates_lipschitz (base : X → ℤ) (N : X → ℕ)
    {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith ⟨8 / τ, by positivity⟩ (forecastNormalizedSpatialCoordinates base N τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (div_nonneg (by norm_num) hτ.le) dist_nonneg)).mpr
  intro a
  change |8 * (x a.1 - (base a.1 : ℝ) / N a.1) / τ -
    8 * (y a.1 - (base a.1 : ℝ) / N a.1) / τ| ≤ (8 / τ) * dist x y
  rw [show 8 * (x a.1 - (base a.1 : ℝ) / N a.1) / τ -
    8 * (y a.1 - (base a.1 : ℝ) / N a.1) / τ = (8 / τ) * (x a.1 - y a.1) by ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / τ)]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y a.1) (by positivity)

omit [Fintype X] in
theorem forecastNormalizedSpatialCoordinates_eval (base u : X → ℤ) (N : X → ℕ)
    (τ : ℝ) (a : Σ _ : X, Unit ⊕ Empty) :
    forecastNormalizedSpatialCoordinates base N τ (fun i => (u i : ℝ) / N i) a =
      ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8) := by
  unfold forecastNormalizedSpatialCoordinates
  ring

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (P : LayerSamplerAxis I n → Prop)
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
variable (R : Fin m → ℝ)

def forecastNormalizedInactiveCoordinates (v : LayerSamplerAxis I n → ℝ) : A → ℝ :=
  fun a => R (selected a).1 * v ⟨(selected a).1, Sum.inr (selected a).2⟩

theorem forecastNormalizedInactiveCoordinates_lipschitz
    (hR : ∀ a, |R (selected a).1| ≤ 1) :
    LipschitzWith 1 (forecastNormalizedInactiveCoordinates (I := I) selected R) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  change |R (selected a).1 * v _ - R (selected a).1 * w _| ≤ dist v w
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hR a) (abs_nonneg _)).trans
    (by simpa only [one_mul, Real.dist_eq] using dist_le_pi_dist v w ⟨(selected a).1, Sum.inr (selected a).2⟩)

def forecastNormalizedActiveCoordinates (v : LayerSamplerAxis I n → ℝ) :
    (Σ _a : {a : LayerSamplerAxis I n // ¬P a}, Unit) → ℝ := fun a => v a.1.val

theorem forecastNormalizedActiveCoordinates_lipschitz :
    LipschitzWith 1 (forecastNormalizedActiveCoordinates P) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).mpr (fun a => dist_le_pi_dist v w a.1.val)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

omit [∀ j, Fintype (I j)] [Fintype A] in
theorem forecastNormalizedInactiveCoordinates_mixed
    (hR : ∀ j, R j ≠ 0) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastNormalizedInactiveCoordinates selected R
      (allocatedFullMixedSiteValue (R := R) U b w) =
      fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
        basisAxisScale (b (selected a).1) (selected a).2 := by
  funext a
  change R (selected a).1 * (_ / _ / R (selected a).1) = _
  rw [mul_div_cancel₀ _ (hR (selected a).1)]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis L a}, Unit)
local notation "ContinuousAxis" => (Σ j : Fin m, I j)
local notation "IntegerAxis" => AllocatedActiveIntegerAxis U basis L

def forecastActiveAxisEquiv : Output ≃ ContinuousAxis ⊕ IntegerAxis where
  toFun a := match a with
    | ⟨⟨⟨j, Sum.inl i⟩, _⟩, _⟩ => Sum.inl ⟨j, i⟩
    | ⟨⟨⟨j, Sum.inr i⟩, h⟩, _⟩ => Sum.inr ⟨⟨j, i⟩, Nat.lt_of_not_ge h⟩
  invFun a := match a with
    | Sum.inl ⟨j, i⟩ => ⟨⟨⟨j, Sum.inl i⟩, not_false⟩, ()⟩
    | Sum.inr a => ⟨⟨⟨a.val.1, Sum.inr a.val.2⟩, Nat.not_le.mpr a.property⟩, ()⟩
  left_inv a := by
    rcases a with ⟨⟨⟨j, i | i⟩, ha⟩, u⟩ <;> cases u <;> rfl
  right_inv a := by
    rcases a with ⟨j, i⟩ | ⟨⟨j, i⟩, ha⟩ <;> rfl

def forecastActiveCoordinateJoin (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) :
    Output → ℝ :=
  fun a => Sum.elim c z (forecastActiveAxisEquiv (I := I) U basis L a)

omit [∀ j, Fintype (I j)] in
theorem forecastActiveCoordinateJoin_continuous
    (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) (a : ContinuousAxis) :
    forecastActiveCoordinateJoin U basis L c z
      ((forecastActiveAxisEquiv U basis L).symm (.inl a)) = c a := by
  simp only [forecastActiveCoordinateJoin, Equiv.apply_symm_apply, Sum.elim_inl]

omit [∀ j, Fintype (I j)] in
theorem forecastActiveCoordinateJoin_integer
    (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) (a : IntegerAxis) :
    forecastActiveCoordinateJoin U basis L c z
      ((forecastActiveAxisEquiv U basis L).symm (.inr a)) = z a := by
  simp only [forecastActiveCoordinateJoin, Equiv.apply_symm_apply, Sum.elim_inr]

theorem forecastActiveCoordinateJoin_lipschitz (c : ContinuousAxis → ℝ) :
    LipschitzWith 1 (forecastActiveCoordinateJoin U basis L c) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  unfold forecastActiveCoordinateJoin
  cases forecastActiveAxisEquiv U basis L a with
  | inl i => simpa only [Sum.elim_inl, dist_self] using (dist_nonneg : 0 ≤ dist z w)
  | inr i => exact dist_le_pi_dist z w i

theorem forecastActiveCoordinateJoin_joint_lipschitz :
    LipschitzWith 1 (fun p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ) =>
      forecastActiveCoordinateJoin U basis L p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  unfold forecastActiveCoordinateJoin
  cases forecastActiveAxisEquiv U basis L a with
  | inl i => exact (dist_le_pi_dist p.1 q.1 i).trans (le_max_left _ _)
  | inr i => exact (dist_le_pi_dist p.2 q.2 i).trans (le_max_right _ _)

theorem forecastActiveCoordinateJoin_joint_continuous :
    Continuous (fun p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ) =>
      forecastActiveCoordinateJoin U basis L p.1 p.2) :=
  (forecastActiveCoordinateJoin_joint_lipschitz U basis L).continuous

theorem forecastActiveCoordinateJoin_norm_le (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) :
    ‖forecastActiveCoordinateJoin U basis L c z‖ ≤ max ‖c‖ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg c).trans (le_max_left _ _))).mpr
  intro a
  unfold forecastActiveCoordinateJoin
  cases forecastActiveAxisEquiv U basis L a with
  | inl i => exact (norm_le_pi_norm c i).trans (le_max_left _ _)
  | inr i => exact (norm_le_pi_norm z i).trans (le_max_right _ _)

theorem forecastActiveCoordinateJoin_continuous_norm_le
    (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) :
    ‖c‖ ≤ ‖forecastActiveCoordinateJoin U basis L c z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  have h := norm_le_pi_norm (forecastActiveCoordinateJoin U basis L c z)
    ((forecastActiveAxisEquiv U basis L).symm (.inl a))
  simpa only [forecastActiveCoordinateJoin_continuous] using h

theorem forecastActiveCoordinateJoin_integer_norm_le
    (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) :
    ‖z‖ ≤ ‖forecastActiveCoordinateJoin U basis L c z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  have h := norm_le_pi_norm (forecastActiveCoordinateJoin U basis L c z)
    ((forecastActiveAxisEquiv U basis L).symm (.inr a))
  simpa only [forecastActiveCoordinateJoin_integer] using h

theorem forecastActiveCoordinateJoin_norm (c : ContinuousAxis → ℝ) (z : IntegerAxis → ℝ) :
    ‖forecastActiveCoordinateJoin U basis L c z‖ = max ‖c‖ ‖z‖ :=
  le_antisymm (forecastActiveCoordinateJoin_norm_le U basis L c z)
    (max_le (forecastActiveCoordinateJoin_continuous_norm_le U basis L c z)
      (forecastActiveCoordinateJoin_integer_norm_le U basis L c z))

omit [∀ j, Fintype (I j)] in
theorem forecastActiveCoordinateJoin_mixed (R : Fin m → ℝ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastNormalizedActiveCoordinates (allocatedShortAxis (I := I) U basis L)
        (allocatedFullMixedSiteValue (R := R) U basis w) =
      forecastActiveCoordinateJoin U basis L
        (fun a => (w a.1).1 a.2 / R a.1)
        (fun a => ((w a.val.1).2 a.val.2 : ℝ) /
          allocatedActiveIntegerGridScale U basis R L a) := by
  funext a
  rcases a with ⟨⟨⟨j, i | i⟩, ha⟩, u⟩
  · rfl
  · change ((w j).2 i : ℝ) / (basisAxisScale (basis j) i : ℝ) / R j =
      ((w j).2 i : ℝ) / (R j * (basisAxisScale (basis j) i : ℝ))
    rw [div_div, mul_comm (R j)]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical NNReal BigOperators

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R : Fin m → ℝ)

noncomputable def forecastNativeMixedRow (j : Fin m) :
    (LayerSamplerAxis I n → ℝ) →ₗ[ℝ] ((I j → ℝ) × (Fin (n j) → ℝ)) :=
  ((R j) • LinearMap.pi (fun i : I j => LinearMap.proj ⟨j, Sum.inl i⟩)).prod
    ((R j) • LinearMap.pi (fun i : Fin (n j) => LinearMap.proj ⟨j, Sum.inr i⟩))

noncomputable def forecastNativeAmbientLinear :
    (LayerSamplerAxis I n → ℝ) →ₗ[ℝ] ((Σ j, J j) → ℝ) :=
  LinearMap.pi (fun a => (LinearMap.proj a.2).comp
    ((EuclideanSpace.equiv (J a.1) ℝ).toLinearMap.comp
      ((mixedRealPoint (euclideanSubspace (U a.1)) (b a.1) (o a.1)).comp
        (forecastNativeMixedRow (I := I) (n := n) R a.1))))

noncomputable def forecastNativeAmbientLip : ℝ≥0 :=
  ‖(forecastNativeAmbientLinear U b o R).toContinuousLinearMap‖₊

theorem forecastNativeAmbientLinear_lipschitz :
    LipschitzWith (forecastNativeAmbientLip U b o R) (forecastNativeAmbientLinear U b o R) :=
  (forecastNativeAmbientLinear U b o R).toContinuousLinearMap.lipschitzWith

theorem forecastNativeAmbientLinear_mixed (hR : ∀ j, R j ≠ 0)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastNativeAmbientLinear U b o R (allocatedFullMixedSiteValue (R := R) U b w) =
      fun a : Σ j, J j => normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
        (orthonormalMixedChart (o a.1) (w a.1)) a.2 := by
  have hrow (j : Fin m) : forecastNativeMixedRow (I := I) (n := n) R j
      (allocatedFullMixedSiteValue (R := R) U b w) =
      ((w j).1, fun i => ((w j).2 i : ℝ) / basisAxisScale (b j) i) := by
    apply Prod.ext <;> funext i
    · change R j * ((w j).1 i / R j) = _
      exact mul_div_cancel₀ _ (hR j)
    · change R j * ((((w j).2 i : ℝ) / basisAxisScale (b j) i) / R j) = _
      exact mul_div_cancel₀ _ (hR j)
  funext a
  change mixedRealPoint _ _ _ (forecastNativeMixedRow R a.1 _) a.2 = _
  rw [hrow, mixedRealPoint_integer]

variable (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
local notation "Active" => {a : LayerSamplerAxis I n // ¬P a}
local notation "Output" => (Σ _a : Active, Unit)

def forecastNativeFillAxes (frozen : {a : LayerSamplerAxis I n // P a} → ℝ)
    (v : Output → ℝ) : LayerSamplerAxis I n → ℝ :=
  fun a => if ha : P a then frozen ⟨a, ha⟩ else v ⟨⟨a, ha⟩, ()⟩

theorem forecastNativeFillAxes_lipschitz (frozen : {a : LayerSamplerAxis I n // P a} → ℝ) :
    LipschitzWith 1 (forecastNativeFillAxes P frozen) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro a
  by_cases ha : P a
  · simp only [forecastNativeFillAxes, ha, ↓reduceDIte, dist_self, dist_nonneg]
  · simpa only [forecastNativeFillAxes, ha, ↓reduceDIte] using dist_le_pi_dist v w ⟨⟨a, ha⟩, ()⟩

omit [∀ j, Fintype (I j)] in
theorem forecastNativeFillAxes_restrict (v : LayerSamplerAxis I n → ℝ) :
    forecastNativeFillAxes P (fun a => v a.val) (fun a => v a.1.val) = v := by
  funext a
  simp only [forecastNativeFillAxes]
  split <;> rfl

variable {X : Type*} [Fintype X]
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))

noncomputable def forecastNativeSpatialInverse (center : X → ℝ) (τ : ℝ) (z : Spatial → ℝ) : X → ℝ :=
  fun x => center x + τ / 8 * z ⟨x, Sum.inl ()⟩

theorem forecastNativeSpatialInverse_lipschitz (center : X → ℝ) (τ : ℝ) :
    LipschitzWith ‖τ / 8‖₊ (forecastNativeSpatialInverse center τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (mul_nonneg (norm_nonneg _) dist_nonneg)).mpr
  intro x
  change dist (center x + τ / 8 * z ⟨x, Sum.inl ()⟩)
    (center x + τ / 8 * w ⟨x, Sum.inl ()⟩) ≤ _
  rw [dist_add_left, dist_eq_norm, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (dist_le_pi_dist z w _) (norm_nonneg _)

omit [Fintype X] in
theorem forecastNativeSpatialInverse_integer (base u : X → ℤ) (N : X → ℕ)
    (hN : ∀ x, 0 < N x) {τ : ℝ} (hτ : τ ≠ 0) :
    forecastNativeSpatialInverse (fun x => (base x : ℝ) / N x) τ
      (fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)) =
      fun x => (u x : ℝ) / N x := by
  funext x
  have hn : (N x : ℝ) ≠ 0 := by exact_mod_cast (hN x).ne'
  dsimp only [forecastNativeSpatialInverse]
  field_simp
  ring

noncomputable def forecastNativeTorusInverse (d : ℕ) [NeZero d]
    (deck : (Σ j, J j) → ZMod d)
    (frozen : {a : LayerSamplerAxis I n // P a} → ℝ) (v : Output → ℝ) :
    (Σ j, J j) → UnitAddCircle :=
  fun a => ((forecastNativeAmbientLinear U b o R (forecastNativeFillAxes P frozen v) a /
    d : ℝ) : UnitAddCircle) + ZMod.toAddCircle (deck a)

theorem forecastNativeTorusInverse_lipschitz (d : ℕ) [NeZero d]
    (deck : (Σ j, J j) → ZMod d)
    (frozen : {a : LayerSamplerAxis I n // P a} → ℝ) :
    LipschitzWith (forecastNativeAmbientLip U b o R)
      (forecastNativeTorusInverse U b o R P d deck frozen) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have h := ((forecastNativeAmbientLinear_lipschitz U b o R).comp
    (forecastNativeFillAxes_lipschitz P frozen)).dist_le_mul v w
  simp only [mul_one] at h
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro a
  rw [forecastNativeTorusInverse, forecastNativeTorusInverse, dist_add_right,
    dist_eq_norm, ← AddCircle.coe_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [← sub_div, norm_div]
  have hd : (1 : ℝ) ≤ ‖(d : ℝ)‖ := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  exact (div_le_self (norm_nonneg _) hd).trans
    ((dist_le_pi_dist _ _ a).trans h)

theorem forecastNativeTorusInverse_mixed (hR : ∀ j, R j ≠ 0)
    (d : ℕ) [NeZero d] (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))
    (β : (Σ j, J j) → ℤ) :
    forecastNativeTorusInverse U b o R P d (fun a => (β a : ZMod d))
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.val)
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      fun a : Σ j, J j => (((normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
        (orthonormalMixedChart (o a.1) (w a.1)) a.2 + β a) / d : ℝ) : UnitAddCircle) := by
  unfold forecastNativeTorusInverse
  rw [forecastNativeFillAxes_restrict, forecastNativeAmbientLinear_mixed U b o R hR w]
  funext a
  rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, ← add_div]

theorem forecastNativeCoveredChart_ambient
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (d : ℕ) [NeZero d] (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))
    (deck : ∀ j, Q j → ℤ) (a : Σ j, J j) :
    subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
      (normalizedCoveredChart (euclideanSubspace (U a.1)) (b a.1) (hb a.1) (bW a.1) d
        (orthonormalMixedChart (o a.1) (w a.1), integerResidueMap (Q a.1) d (deck a.1)))) a.2 =
      (((normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
        (orthonormalMixedChart (o a.1) (w a.1)) a.2 +
        (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (b a.1) (hb a.1)
          (w a.1).2 (deck a.1) a.2 : ℝ)) / d : ℝ) : UnitAddCircle) := by
  rw [normalizedCoveredChart, normalizedCoverLift_add_deck,
    euclideanSubspaceTorusEquiv_mk, subspaceAmbientTorus_mk]
  change (((d : ℝ)⁻¹ * _ : ℝ) : UnitAddCircle) = _
  apply congrArg (fun x : ℝ => (x : UnitAddCircle))
  rw [div_eq_inv_mul]
  congr 1
  exact congrArg (fun v : EuclideanSpace ℝ (J a.1) => v a.2)
    (normalizedDeckPoint_identity (euclideanSubspace (U a.1)) (bW a.1)
      (b a.1) (hb a.1) _ (deck a.1))

omit [Fintype X] in
theorem forecastNative_physical_cover_ambient (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j) (u : X → ℝ) (a : Σ j, J j) :
    subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
      (BooleanCubeKernel.physicalSingleSiteValue U d poly hm u a.1 ())) a.2 =
      ((eval u (poly a.1) a.2 / d : ℝ) : UnitAddCircle) := by
  unfold BooleanCubeKernel.physicalSingleSiteValue
  rw [AddEquiv.apply_symm_apply, subspaceAmbientTorus_mk]
  change (((d : ℝ)⁻¹ * ((eval u (restrictCoefficients (U a.1) (poly a.1) (hm a.1))).val a.2) : ℝ) : UnitAddCircle) = _
  rw [eval_restrictCoefficients, div_eq_inv_mul]

namespace NormalizedPolynomialTwist

variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def forecastPullback
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (deck : (Σ j, J j) → ZMod W.cover)
    (center : X → ℝ) (τ : ℝ) (frozen : {a : LayerSamplerAxis I n // P a} → ℝ)
    (y : Domain) : ℂ := by
  letI : NeZero W.cover := ⟨W.cover_pos.ne'⟩
  exact W.mask residue * W.smooth (forecastNativeSpatialInverse center τ y.1,
    forecastNativeTorusInverse U b o R P W.cover deck frozen y.2)

theorem forecastPullback_norm_le
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (deck : (Σ j, J j) → ZMod W.cover)
    (center : X → ℝ) (τ : ℝ) (frozen : {a : LayerSamplerAxis I n // P a} → ℝ)
    (y : Domain) : ‖W.forecastPullback U b o R P residue deck center τ frozen y‖ ≤ 1 := by
  unfold forecastPullback
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.mask_bound _)).trans (W.smooth_bound _)

theorem forecastPullback_lipschitz
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (deck : (Σ j, J j) → ZMod W.cover)
    (center : X → ℝ) (τ : ℝ) (frozen : {a : LayerSamplerAxis I n // P a} → ℝ) :
    LipschitzWith (L * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R))
      (W.forecastPullback U b o R P residue deck center τ frozen) := by
  let : NeZero W.cover := ⟨W.cover_pos.ne'⟩
  have hin := ((forecastNativeSpatialInverse_lipschitz center τ).comp LipschitzWith.prod_fst).prodMk
    ((forecastNativeTorusInverse_lipschitz U b o R P W.cover deck frozen).comp LipschitzWith.prod_snd)
  simp only [mul_one] at hin
  have h := W.smooth_lipschitz.comp hin
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [dist_eq_norm]
  change ‖W.mask residue * W.smooth _ - W.mask residue * W.smooth _‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.mask_bound _)).trans
    (by simpa only [Function.comp_apply, dist_eq_norm] using h.dist_le_mul y z)

theorem forecastPullback_mixed
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (hR : ∀ j, R j ≠ 0) (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (β : (Σ j, J j) → ℤ) :
    W.forecastPullback U b o R P (fun x => (u x : ZMod W.modulus))
      (fun a => (β a : ZMod W.cover)) (fun x => (base x : ℝ) / N x) τ
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.val)
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      W.mask (fun x => (u x : ZMod W.modulus)) *
        W.smooth (fun x => (u x : ℝ) / N x,
          fun a : Σ j, J j => (((normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
            (orthonormalMixedChart (o a.1) (w a.1)) a.2 + β a) / W.cover : ℝ) : UnitAddCircle)) := by
  unfold forecastPullback
  rw [forecastNativeSpatialInverse_integer base u N hN hτ,
    forecastNativeTorusInverse_mixed U b o R P hR]

theorem forecastPullback_covered_mixed
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (hR : ∀ j, R j ≠ 0) (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0)
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Q j → ℤ) :
    let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
    W.forecastPullback U b o R P (fun x => (u x : ZMod W.modulus))
      (fun a => (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (b a.1) (hb a.1)
        (w a.1).2 (deck a.1) a.2 : ZMod W.cover)) (fun x => (base x : ℝ) / N x) τ
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.val)
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      W.mask (fun x => (u x : ZMod W.modulus)) * W.smooth (fun x => (u x : ℝ) / N x,
        fun a : Σ j, J j => subspaceAmbientTorus (U a.1) (euclideanSubspaceTorusEquiv (U a.1)
          (normalizedCoveredChart (euclideanSubspace (U a.1)) (b a.1) (hb a.1) (bW a.1) W.cover
            (orthonormalMixedChart (o a.1) (w a.1), integerResidueMap (Q a.1) W.cover (deck a.1)))) a.2) := by
  intro
  rw [forecastPullback_mixed U b o R P W hR base u N hN hτ]
  simp only [forecastNativeCoveredChart_ambient U b o]

theorem forecastPullback_eval_of_chart
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (hR : ∀ j, R j ≠ 0) (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0)
    {Q : Fin m → Type*} [∀ j, Fintype (Q j)]
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Q j → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ j, BooleanCubeKernel.physicalSingleSiteValue U W.cover poly hm (fun x => (u x : ℝ)) j () =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) W.cover
          (orthonormalMixedChart (o j) (w j), integerResidueMap (Q j) W.cover (deck j))) :
    W.forecastPullback U b o R P (fun x => (u x : ZMod W.modulus))
      (fun a => (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (b a.1) (hb a.1)
        (w a.1).2 (deck a.1) a.2 : ZMod W.cover)) (fun x => (base x : ℝ) / N x) τ
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.val)
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      W.eval N poly u := by
  let : NeZero W.cover := ⟨W.cover_pos.ne'⟩
  rw [forecastPullback_covered_mixed U b o R P W hR base u N hN hτ hb bW w deck]
  unfold eval physicalGridFactorInput
  congr 1
  apply congrArg W.smooth
  apply Prod.ext
  · rfl
  funext a
  dsimp only
  rw [← hchart a.1]
  exact forecastNative_physical_cover_ambient U W.cover poly hm _ a

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal BigOperators

variable {X : Type*} [Fintype X] {m : ℕ}
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R : Fin m → ℝ) (base : X → ℤ) (N : X → ℕ) (τ : ℝ)

noncomputable def forecastNormalizedAmbientCoordinates
    (p : (X → ℝ) × ((Σ j, J j) → ℝ)) :
    (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (LayerSamplerAxis I n → ℝ)) :=
  (forecastNormalizedSpatialCoordinates base N τ p.1,
    allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered p.2))

theorem forecastNormalizedAmbientCoordinates_lipschitz
    (hR : ∀ j, 0 < R j) (hτ : 0 < τ)
    (C : Fin m → ℝ≥0)
    (hC : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) v‖ ≤ C j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K) :
    LipschitzWith (max ⟨8 / τ, by positivity⟩ (K * ∑ j, C j * Fintype.card (J j)))
      (forecastNormalizedAmbientCoordinates U b o R base N τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change max (dist (forecastNormalizedSpatialCoordinates base N τ x.1)
    (forecastNormalizedSpatialCoordinates base N τ y.1))
    (dist (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered x.2))
      (allocatedFullAmbientSiteCoordinates (R := R) U b o (singleSiteFromLayered y.2))) ≤ _
  apply max_le
  · have h := (forecastNormalizedSpatialCoordinates_lipschitz base N hτ).dist_le_mul x.1 y.1
    change _ ≤ (8 / τ) * dist x.1 y.1 at h
    exact h.trans ((mul_le_mul_of_nonneg_left (le_max_left (dist x.1 y.1) (dist x.2 y.2))
      (by positivity : 0 ≤ 8 / τ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left (8 / τ)
        ((K * ∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ)) (show (0 : ℝ) ≤ dist x y from dist_nonneg)))
  · have h := (allocatedFullAmbientSiteCoordinates_lipschitz U b o hR C hC K hK).dist_le_mul
        (singleSiteFromLayered x.2) (singleSiteFromLayered y.2)
    have hin : dist (singleSiteFromLayered x.2) (singleSiteFromLayered y.2) ≤ dist x y :=
      (singleSiteFromLayered_lipschitz.dist_le_mul x.2 y.2 |>.trans_eq (one_mul _)).trans
        (le_max_right (dist x.1 y.1) (dist x.2 y.2))
    exact h.trans ((mul_le_mul_of_nonneg_left hin (NNReal.coe_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right (8 / τ)
        ((K * ∑ j, C j * Fintype.card (J j) : ℝ≥0) : ℝ)) (show (0 : ℝ) ≤ dist x y from dist_nonneg)))

omit [Fintype X] in
theorem forecastNormalizedAmbientCoordinates_mixed (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) :
    forecastNormalizedAmbientCoordinates U b o R base N τ
      (fun i => (u i : ℝ) / N i,
        fun a => normalizedLatticePoint (euclideanSubspace (U a.1)) (b a.1)
          (orthonormalMixedChart (o a.1) (w a.1)) a.2) =
      (fun a : Σ _ : X, Unit ⊕ Empty =>
        ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8),
        allocatedFullMixedSiteValue (R := R) U b w) := by
  apply Prod.ext
  · funext a
    exact forecastNormalizedSpatialCoordinates_eval base u N τ a
  · exact allocatedFullAmbientSiteCoordinates_layered_point U b o w

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

local notation "density" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width
include hR hσ hδ hw hl in

theorem allocatedOriginalSampleForecastDensity_supported_zero_off_ball
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (y : Domain) (hy : 3 < ‖y‖) : density sample y = 0 := by
  exact allocatedFixedPathForecastDensity_zero_off_ball (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width
    hamin hδ (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample)
    (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
    hroot hwidth y hy

include hR hσ hδ hw hl in

theorem allocatedOriginalSampleForecastDensity_nonzero_active_bounds
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (y : Spatial → ℝ) (v : LayerSamplerAxis I n → ℝ)
    (hnonzero : density sample (y, forecastNormalizedActiveCoordinates short v) ≠ 0) :
    ∀ a : {a : LayerSamplerAxis I n // ¬short a}, |v a.val| ≤ 3 := by
  have hnorm : ‖(y, forecastNormalizedActiveCoordinates short v)‖ ≤ 3 := by
    apply le_of_not_gt
    intro h
    exact hnonzero (allocatedOriginalSampleForecastDensity_supported_zero_off_ball (X := X)
      B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl
      sample hs hroot hwidth _ h)
  change max ‖y‖ ‖forecastNormalizedActiveCoordinates short v‖ ≤ 3 at hnorm
  have hactive : ‖forecastNormalizedActiveCoordinates short v‖ ≤ 3 :=
    (le_max_right _ _).trans hnorm
  intro a
  have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mp hactive ⟨a, ()⟩
  simpa only [forecastNormalizedActiveCoordinates, Real.norm_eq_abs] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R : Fin m → ℝ)

def forecastNativePrimitiveBudget (basisBound radiusBound : Fin m → ℝ≥0) : ℝ≥0 :=
  ∑ j, (1 + (n j : ℝ≥0) * (basisBound j + 1)) *
    (Fintype.card (I j) + 1) * radiusBound j

theorem forecastNativeAmbientLip_le_basis_bound
    (basisBound radiusBound : Fin m → ℝ≥0)
    (hb : ∀ j i, ‖b j i‖ ≤ basisBound j) (hR : ∀ j, ‖R j‖ ≤ radiusBound j) :
    forecastNativeAmbientLip U b o R ≤
      forecastNativePrimitiveBudget (I := I) (n := n) basisBound radiusBound := by
  change ‖(forecastNativeAmbientLinear U b o R).toContinuousLinearMap‖ ≤
    (forecastNativePrimitiveBudget (I := I) (n := n) basisBound radiusBound : ℝ)
  apply (forecastNativeAmbientLinear U b o R).toContinuousLinearMap.opNorm_le_bound
    (NNReal.coe_nonneg _)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mpr
  intro a
  have hcoord (k : LayerSamplerAxis I n) :
      |R a.1 * v k| ≤ (radiusBound a.1 : ℝ) * ‖v‖ := by
    rw [← Real.norm_eq_abs, norm_mul]
    exact mul_le_mul (hR a.1) (norm_le_pi_norm v k) (norm_nonneg _) (NNReal.coe_nonneg _)
  have hrow := mixedRealPoint_norm_le (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    (show (0 : ℝ) ≤ 1 + (n a.1 : ℝ) * ((basisBound a.1 : ℝ) + 1) by positivity)
    (mul_nonneg (NNReal.coe_nonneg (radiusBound a.1)) (norm_nonneg v))
    (normalizedOrthogonalChart_symm_norm_le (euclideanSubspace (U a.1)) (b a.1)
      (NNReal.coe_nonneg _) (hb a.1))
    (fun i => R a.1 * v ⟨a.1, Sum.inl i⟩)
    (fun i => R a.1 * v ⟨a.1, Sum.inr i⟩)
    (fun i => hcoord ⟨a.1, Sum.inl i⟩) (fun i => hcoord ⟨a.1, Sum.inr i⟩)
  have hsum :
      (1 + (n a.1 : ℝ≥0) * (basisBound a.1 + 1)) *
        (Fintype.card (I a.1) + 1) * radiusBound a.1 ≤
      forecastNativePrimitiveBudget (I := I) (n := n) basisBound radiusBound :=
    Finset.single_le_sum
      (f := fun j => (1 + (n j : ℝ≥0) * (basisBound j + 1)) *
        (Fintype.card (I j) + 1) * radiusBound j)
      (fun _ _ => zero_le) (Finset.mem_univ a.1)
  have hpoint := (PiLp.norm_apply_le (mixedRealPoint (euclideanSubspace (U a.1))
    (b a.1) (o a.1) ((fun i => R a.1 * v ⟨a.1, Sum.inl i⟩),
      fun i => R a.1 * v ⟨a.1, Sum.inr i⟩)) a.2).trans hrow
  change ‖mixedRealPoint (euclideanSubspace (U a.1)) (b a.1) (o a.1)
    ((fun i => R a.1 * v ⟨a.1, Sum.inl i⟩),
      fun i => R a.1 * v ⟨a.1, Sum.inr i⟩) a.2‖ ≤ _
  apply hpoint.trans
  convert mul_le_mul_of_nonneg_right (show
    (((1 + (n a.1 : ℝ≥0) * (basisBound a.1 + 1)) *
      (Fintype.card (I a.1) + 1) * radiusBound a.1 : ℝ≥0) : ℝ) ≤
        (forecastNativePrimitiveBudget (I := I) (n := n) basisBound radiusBound : ℝ)
    from hsum) (norm_nonneg v) using 1
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast]
  ring

theorem forecastNativeAmbientLip_le_explicit :
    forecastNativeAmbientLip U b o R ≤
      forecastNativePrimitiveBudget (I := I) (n := n)
        (fun j => ∑ i, ‖b j i‖₊) (fun j => ‖R j‖₊) := by
  apply forecastNativeAmbientLip_le_basis_bound
  · intro j i
    exact_mod_cast (Finset.single_le_sum (f := fun i => ‖b j i‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ i))
  · intro j
    exact le_rfl

theorem forecastNativeAmbientLip_le_polynomial {p : ℝ≥0}
    (hm : (m : ℝ≥0) ≤ p) (hn : ∀ j, (n j : ℝ≥0) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ≥0) ≤ p)
    (hb : ∀ j i, ‖b j i‖ ≤ p) (hR : ∀ j, ‖R j‖ ≤ 1) :
    forecastNativeAmbientLip U b o R ≤ (p + 1) ^ 4 := by
  apply (forecastNativeAmbientLip_le_basis_bound U b o R (fun _ => p) (fun _ => 1) hb hR).trans
  have hfactor : 1 + p * (p + 1) ≤ (p + 1) ^ 2 := by nlinarith
  calc
    forecastNativePrimitiveBudget (I := I) (n := n) (fun _ => p) (fun _ => 1)
        ≤ ∑ _j : Fin m, (p + 1) ^ 3 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [mul_one]
      calc
        (1 + (n j : ℝ≥0) * (p + 1)) * (Fintype.card (I j) + 1)
            ≤ (1 + p * (p + 1)) * (p + 1) := by gcongr <;> first | exact hn j | exact hI j
        _ ≤ (p + 1) ^ 2 * (p + 1) := mul_le_mul' hfactor le_rfl
        _ = (p + 1) ^ 3 := by ring
    _ = (m : ℝ≥0) * (p + 1) ^ 3 := by simp
    _ ≤ (p + 1) * (p + 1) ^ 3 := mul_le_mul' (hm.trans (le_add_of_nonneg_right zero_le_one)) le_rfl
    _ = (p + 1) ^ 4 := by ring

theorem forecastNativeAmbientLip_le_exp {p : ℝ} (hp : 0 ≤ p)
    (hm : (m : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p)
    (hb : ∀ j i, ‖b j i‖ ≤ Real.exp p) (hR : ∀ j, ‖R j‖ ≤ 1) :
    (forecastNativeAmbientLip U b o R : ℝ) ≤ Real.exp (4 * (p + 1)) := by
  have he : p ≤ Real.exp p := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p)
  have hexp : (Real.toNNReal (Real.exp p) : ℝ) = Real.exp p :=
    Real.coe_toNNReal _ (Real.exp_pos p).le
  have hbound := forecastNativeAmbientLip_le_polynomial U b o R
    (p := Real.toNNReal (Real.exp p))
    (by change (m : ℝ) ≤ (Real.toNNReal (Real.exp p) : ℝ); rw [hexp]; exact hm.trans he)
    (fun j => by change (n j : ℝ) ≤ (Real.toNNReal (Real.exp p) : ℝ); rw [hexp]; exact (hn j).trans he)
    (fun j => by change (Fintype.card (I j) : ℝ) ≤ (Real.toNNReal (Real.exp p) : ℝ); rw [hexp]; exact (hI j).trans he)
    (fun j i => by simpa only [hexp] using hb j i) hR
  have hboundR : (forecastNativeAmbientLip U b o R : ℝ) ≤ (Real.exp p + 1) ^ 4 := by
    have hr : (forecastNativeAmbientLip U b o R : ℝ) ≤
        (((Real.toNNReal (Real.exp p) + 1) ^ 4 : ℝ≥0) : ℝ) := hbound
    simpa only [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, hexp] using hr
  have he1 : 2 ≤ Real.exp (1 : ℝ) := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have hp1 : 1 ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  have hplus : Real.exp p + 1 ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith
  calc
    _ ≤ (Real.exp p + 1) ^ 4 := hboundR
    _ ≤ (Real.exp (p + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) hplus _
    _ = Real.exp (4 * (p + 1)) := by rw [← Real.exp_nat_mul]; norm_num

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastActiveGridIntegralComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis L a}, Unit)
local notation "ContinuousAxis" => (Σ j : Fin m, I j)
local notation "IntegerAxis" => AllocatedActiveIntegerAxis U basis L

def forecastActiveCoordinateJoinEquiv :
    ((ContinuousAxis → ℝ) × (IntegerAxis → ℝ)) ≃ᵐ (Output → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : ContinuousAxis ⊕ IntegerAxis => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Output => ℝ)
      (forecastActiveAxisEquiv (I := I) U basis L).symm)

omit [∀ j, Fintype (I j)] in
theorem forecastActiveCoordinateJoinEquiv_apply
    (p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ)) :
    forecastActiveCoordinateJoinEquiv U basis L p =
      forecastActiveCoordinateJoin U basis L p.1 p.2 := by
  funext a
  obtain ⟨i, rfl⟩ := (forecastActiveAxisEquiv (I := I) U basis L).symm.surjective a
  simp only [forecastActiveCoordinateJoinEquiv, MeasurableEquiv.coe_trans,
    Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply,
    forecastActiveCoordinateJoin, Equiv.apply_symm_apply]
  rfl

omit [∀ j, Fintype (I j)] in
theorem forecastActiveCoordinateJoinEquiv_coe :
    (forecastActiveCoordinateJoinEquiv (I := I) U basis L :
      ((ContinuousAxis → ℝ) × (IntegerAxis → ℝ)) → (Output → ℝ)) =
      fun p => forecastActiveCoordinateJoin U basis L p.1 p.2 :=
  funext (forecastActiveCoordinateJoinEquiv_apply U basis L)

theorem forecastActiveCoordinateJoinEquiv_measurePreserving :
    MeasurePreserving (forecastActiveCoordinateJoinEquiv (I := I) U basis L)
      ((volume : Measure (ContinuousAxis → ℝ)).prod
        (volume : Measure (IntegerAxis → ℝ))) volume := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Output => ℝ)
    (forecastActiveAxisEquiv (I := I) U basis L).symm).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : ContinuousAxis ⊕ IntegerAxis => ℝ))

theorem forecastActiveCoordinateJoin_measurePreserving :
    MeasurePreserving (fun p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ) =>
      forecastActiveCoordinateJoin U basis L p.1 p.2)
      ((volume : Measure (ContinuousAxis → ℝ)).prod
        (volume : Measure (IntegerAxis → ℝ))) volume := by
  rw [← forecastActiveCoordinateJoinEquiv_coe]
  exact forecastActiveCoordinateJoinEquiv_measurePreserving U basis L

theorem forecastActiveCoordinateJoin_integrable_iff (F : (Output → ℝ) → ℂ) :
    Integrable (fun p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ) =>
        F (forecastActiveCoordinateJoin U basis L p.1 p.2))
        ((volume : Measure (ContinuousAxis → ℝ)).prod
          (volume : Measure (IntegerAxis → ℝ))) ↔ Integrable F := by
  simpa only [Function.comp_def, forecastActiveCoordinateJoinEquiv_apply] using
    (forecastActiveCoordinateJoinEquiv_measurePreserving (I := I) U basis L).integrable_comp_emb
      (forecastActiveCoordinateJoinEquiv U basis L).measurableEmbedding (g := F)

theorem forecastActiveCoordinateJoin_integral (F : (Output → ℝ) → ℂ) :
    (∫ y, F y) = ∫ p : (ContinuousAxis → ℝ) × (IntegerAxis → ℝ),
      F (forecastActiveCoordinateJoin U basis L p.1 p.2)
        ∂((volume : Measure (ContinuousAxis → ℝ)).prod
          (volume : Measure (IntegerAxis → ℝ))) := by
  simpa only [forecastActiveCoordinateJoinEquiv_apply] using
    ((forecastActiveCoordinateJoinEquiv_measurePreserving U basis L).integral_comp
      (forecastActiveCoordinateJoinEquiv U basis L).measurableEmbedding F).symm

theorem forecastActiveCoordinateJoin_iterated_integral (F : (Output → ℝ) → ℂ)
    (hF : Integrable F) :
    (∫ y, F y) = ∫ c : ContinuousAxis → ℝ, ∫ z : IntegerAxis → ℝ,
      F (forecastActiveCoordinateJoin U basis L c z) := by
  rw [forecastActiveCoordinateJoin_integral U basis L F,
    integral_prod _ ((forecastActiveCoordinateJoin_integrable_iff U basis L F).mpr hF)]

theorem forecastActiveCoordinateJoin_integral_integrable (F : (Output → ℝ) → ℂ)
    (hF : Integrable F) :
    Integrable (fun c : ContinuousAxis → ℝ => ∫ z : IntegerAxis → ℝ,
      F (forecastActiveCoordinateJoin U basis L c z)) :=
  ((forecastActiveCoordinateJoin_integrable_iff U basis L F).mpr hF).integral_prod_left

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "IntActive" => AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a}, Unit)
local notation "scale" => allocatedActiveIntegerGridScale U basis R S.value
local notation "join" => forecastActiveCoordinateJoin (I := I) U basis S.value

theorem forecastActive_density_test_grid_quadrature
    {Spatial : Type*} [Fintype Spatial]
    (hR : ∀ j, 0 < R j) {H radius : ℝ} (hH : 0 ≤ H)
    (q : ℕ) [NeZero q] (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (hradius : 0 ≤ radius) (hmesh : (q : ℝ) * H / S.value ≤ 1)
    (density : ((Spatial → ℝ) × (Output → ℝ)) → ℝ)
    (test : (IntActive → ZMod q) → ((Spatial → ℝ) × (Output → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hdensity : LipschitzWith L density)
    (hcap : ∀ y, |density y| ≤ C) (htest : ∀ r, LipschitzWith K (test r))
    (hbound : ∀ r y, ‖test r y‖ ≤ 1)
    (hsupport : ∀ y, radius < ‖y.2‖ → density y = 0)
    (spatial : Spatial → ℝ) :
    let f := fun (c : Cont → ℝ) (r : IntActive → ZMod q) (z : IntActive → ℝ) =>
      (density (spatial, join c z) : ℂ) * test r (spatial, join c z)
    ‖∫ c, ((∑' k : IntActive → ℤ,
        f c (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
          ((∏ a, scale a : ℝ) : ℂ) - 𝔼 r : IntActive → ZMod q, ∫ z, f c r z)‖ ≤
      (2 * (2 * radius + 2) ^ Fintype.card IntActive * ((L : ℝ) + C * K) *
        ((q : ℝ) * H / S.value)) * (2 * radius) ^ Fintype.card Cont := by
  intro f
  have hmap (c : Cont → ℝ) : LipschitzWith 1
      (fun z : IntActive → ℝ => (spatial, join c z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_prod_same_left]
    exact (forecastActiveCoordinateJoin_lipschitz (I := I) U basis S.value c).dist_le_mul x y
  have hLip (c : Cont → ℝ) (r : IntActive → ZMod q) :
      LipschitzWith (L + C * K) (f c r) := by
    apply density_complex_test_lipschitz _ _ C L K
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (hdensity.dist_le_mul _ _).trans
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      simpa only [NNReal.coe_one, one_mul] using (hmap c).dist_le_mul x y
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      apply ((htest r).dist_le_mul _ _).trans
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      simpa only [NNReal.coe_one, one_mul] using (hmap c).dist_le_mul x y
    · exact fun z => hcap _
    · exact fun z => hbound r _
  have hsi (c : Cont → ℝ) (r : IntActive → ZMod q) (z : IntActive → ℝ)
      (hz : radius < ‖z‖) : f c r z = 0 := by
    have hg := hsupport (spatial, join c z)
      (hz.trans_le (forecastActiveCoordinateJoin_integer_norm_le (I := I) U basis S.value c z))
    simp only [f, hg, Complex.ofReal_zero, zero_mul]
  have hsc (c : Cont → ℝ) (hc : radius < ‖c‖)
      (r : IntActive → ZMod q) (z : IntActive → ℝ) : f c r z = 0 := by
    have hg := hsupport (spatial, join c z)
      (hc.trans_le (forecastActiveCoordinateJoin_continuous_norm_le (I := I) U basis S.value c z))
    simp only [f, hg, Complex.ofReal_zero, zero_mul]
  simpa only [NNReal.coe_add, NNReal.coe_mul] using
    allocatedActiveInteger_partial_periodic_quadrature U basis B S hR hH q hRinv
      hradius hradius hmesh f hLip hsi hsc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical NNReal

variable {X : Type*} [Fintype X]
variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis L a}, Unit)
local notation "Cont" => (Σ j : Fin m, I j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis L

def forecastJointAxisEquiv : Spatial ⊕ Output ≃ Cont ⊕ (X ⊕ IntAxis) where
  toFun a := match a with
    | .inl s => .inr (.inl s.1)
    | .inr a => match forecastActiveAxisEquiv U basis L a with
      | .inl c => .inl c
      | .inr z => .inr (.inr z)
  invFun a := match a with
    | .inl c => .inr ((forecastActiveAxisEquiv U basis L).symm (.inl c))
    | .inr (.inl x) => .inl ⟨x, .inl ()⟩
    | .inr (.inr z) => .inr ((forecastActiveAxisEquiv U basis L).symm (.inr z))
  left_inv a := by
    rcases a with ⟨x, u | e⟩ | a
    · cases u; rfl
    · exact e.elim
    · obtain ⟨c | z, rfl⟩ := (forecastActiveAxisEquiv U basis L).symm.surjective a
      all_goals simp only [Equiv.apply_symm_apply]
  right_inv a := by
    rcases a with c | x | z
    all_goals simp only [Equiv.apply_symm_apply]

def forecastJointCoordinateJoinEquiv :
    ((Cont → ℝ) × ((X ⊕ IntAxis) → ℝ)) ≃ᵐ ((Spatial → ℝ) × (Output → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Cont ⊕ (X ⊕ IntAxis) => ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Spatial ⊕ Output => ℝ)
      (forecastJointAxisEquiv (X := X) (I := I) U basis L).symm).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Spatial ⊕ Output => ℝ)))

def forecastJointCoordinateJoin (c : Cont → ℝ) (z : (X ⊕ IntAxis) → ℝ) :
    (Spatial → ℝ) × (Output → ℝ) :=
  (fun a => z (.inl a.1),
   forecastActiveCoordinateJoin U basis L c (fun a => z (.inr a)))

omit [Fintype X] [∀ j, Fintype (I j)] in
theorem forecastJointCoordinateJoinEquiv_apply
    (p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ)) :
    forecastJointCoordinateJoinEquiv U basis L p =
      forecastJointCoordinateJoin U basis L p.1 p.2 := by
  apply Prod.ext
  · funext a
    simp [forecastJointCoordinateJoinEquiv, MeasurableEquiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      forecastJointCoordinateJoin, forecastJointAxisEquiv]
  · funext a
    cases h : forecastActiveAxisEquiv U basis L a <;>
      simp [forecastJointCoordinateJoinEquiv, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        forecastJointCoordinateJoin, forecastJointAxisEquiv, forecastActiveCoordinateJoin, h]

theorem forecastJointCoordinateJoinEquiv_measurePreserving :
    MeasurePreserving (forecastJointCoordinateJoinEquiv (X := X) (I := I) U basis L)
      volume volume := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Spatial ⊕ Output => ℝ)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Spatial ⊕ Output => ℝ)
        (forecastJointAxisEquiv (X := X) (I := I) U basis L).symm).comp
          (volume_measurePreserving_sumPiEquivProdPi_symm
            (fun _ : Cont ⊕ (X ⊕ IntAxis) => ℝ)))

theorem forecastJointCoordinateJoin_isometry :
    Isometry (fun p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ) =>
      forecastJointCoordinateJoin U basis L p.1 p.2) := by
  let e : ((Cont → ℝ) × ((X ⊕ IntAxis) → ℝ)) ≃ᵢ
      ((Spatial → ℝ) × (Output → ℝ)) :=
    IsometryEquiv.sumArrowIsometryEquivProdArrow.symm.trans
      ((IsometryEquiv.piCongrLeft (Y := fun _ : Spatial ⊕ Output => ℝ)
        (forecastJointAxisEquiv (X := X) (I := I) U basis L).symm).trans
          IsometryEquiv.sumArrowIsometryEquivProdArrow)
  have he : (e : _ → _) = fun p => forecastJointCoordinateJoin U basis L p.1 p.2 := by
    funext p
    exact forecastJointCoordinateJoinEquiv_apply U basis L p
  rw [← he]
  exact e.isometry

theorem forecastJointCoordinateJoin_lipschitz :
    LipschitzWith 1 (fun p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ) =>
      forecastJointCoordinateJoin U basis L p.1 p.2) :=
  (forecastJointCoordinateJoin_isometry (X := X) (I := I) U basis L).lipschitzWith

omit [Fintype X] [∀ j, Fintype (I j)] in
theorem forecastJointCoordinateJoin_zero :
    forecastJointCoordinateJoin (X := X) (I := I) U basis L 0 0 = 0 := by
  apply Prod.ext <;> funext a
  · rfl
  · change Sum.elim (fun _ => (0 : ℝ)) (fun _ => 0)
      (forecastActiveAxisEquiv U basis L a) = 0
    cases forecastActiveAxisEquiv U basis L a <;> rfl

theorem forecastJointCoordinateJoin_norm (c : Cont → ℝ) (z : (X ⊕ IntAxis) → ℝ) :
    ‖forecastJointCoordinateJoin U basis L c z‖ = max ‖c‖ ‖z‖ := by
  have h := (forecastJointCoordinateJoin_isometry (X := X) (I := I) U basis L).dist_eq
    (c, z) (0, 0)
  simpa only [forecastJointCoordinateJoin_zero, Prod.dist_eq, dist_zero_right, Prod.norm_def] using h

theorem forecastJointCoordinateJoin_integrable_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ((Spatial → ℝ) × (Output → ℝ)) → V) :
    Integrable (fun p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ) =>
      F (forecastJointCoordinateJoin U basis L p.1 p.2)) ↔ Integrable F := by
  simpa only [Function.comp_def, forecastJointCoordinateJoinEquiv_apply] using
    (forecastJointCoordinateJoinEquiv_measurePreserving (X := X) (I := I) U basis L).integrable_comp_emb (forecastJointCoordinateJoinEquiv U basis L).measurableEmbedding
        (g := F)

theorem forecastJointCoordinateJoin_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ((Spatial → ℝ) × (Output → ℝ)) → V) :
    (∫ y, F y) = ∫ p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ),
      F (forecastJointCoordinateJoin U basis L p.1 p.2) := by
  simpa only [forecastJointCoordinateJoinEquiv_apply] using
    ((forecastJointCoordinateJoinEquiv_measurePreserving (X := X) (I := I) U basis L).integral_comp (forecastJointCoordinateJoinEquiv U basis L).measurableEmbedding F).symm

theorem forecastJointCoordinateJoin_iterated_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ((Spatial → ℝ) × (Output → ℝ)) → V) (hF : Integrable F) :
    (∫ y, F y) = ∫ c : Cont → ℝ, ∫ z : (X ⊕ IntAxis) → ℝ,
      F (forecastJointCoordinateJoin U basis L c z) := by
  rw [forecastJointCoordinateJoin_integral U basis L F]
  exact integral_prod _ ((forecastJointCoordinateJoin_integrable_iff U basis L F).mpr hF)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal

variable {m : ℕ} {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "IntActive" => AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U basis S.value a}, Unit)
local notation "scale" => allocatedActiveIntegerGridScale U basis R S.value
local notation "join" => forecastActiveCoordinateJoin (I := I) U basis S.value

theorem forecastActive_density_test_integral_comparison
    {Spatial : Type*} [Fintype Spatial]
    (hR : ∀ j, 0 < R j) {H radius : ℝ} (hH : 0 ≤ H)
    (q : ℕ) [NeZero q] (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (hradius : 0 ≤ radius) (hmesh : (q : ℝ) * H / S.value ≤ 1)
    (density : ((Spatial → ℝ) × (Output → ℝ)) → ℝ)
    (test : (IntActive → ZMod q) → ((Spatial → ℝ) × (Output → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hdensity : LipschitzWith L density)
    (hcap : ∀ y, |density y| ≤ C) (htest : ∀ r, LipschitzWith K (test r))
    (hbound : ∀ r y, ‖test r y‖ ≤ 1)
    (hsupport : ∀ y, radius < ‖y.2‖ → density y = 0)
    (spatial : Spatial → ℝ) :
    let f := fun (c : Cont → ℝ) (r : IntActive → ZMod q) (z : IntActive → ℝ) =>
      (density (spatial, join c z) : ℂ) * test r (spatial, join c z)
    ‖(∫ c, (∑' k : IntActive → ℤ,
        f c (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
          ((∏ a, scale a : ℝ) : ℂ)) -
      ∫ c, 𝔼 r : IntActive → ZMod q, ∫ z, f c r z‖ ≤
      (2 * (2 * radius + 2) ^ Fintype.card IntActive * ((L : ℝ) + C * K) *
        ((q : ℝ) * H / S.value)) * (2 * radius) ^ Fintype.card Cont := by
  intro f
  let F := fun (r : IntActive → ZMod q) (p : (Cont → ℝ) × (IntActive → ℝ)) => f p.1 r p.2
  have hcmap : Continuous (fun p : (Cont → ℝ) × (IntActive → ℝ) =>
      (spatial, join p.1 p.2)) :=
    continuous_const.prodMk (forecastActiveCoordinateJoin_joint_continuous (I := I) U basis S.value)
  have hf (r : IntActive → ZMod q) : Continuous (F r) :=
    (Complex.continuous_ofReal.comp (hdensity.continuous.comp hcmap)).mul
      ((htest r).continuous.comp hcmap)
  have hs (r : IntActive → ZMod q) (p : (Cont → ℝ) × (IntActive → ℝ))
      (hp : radius < ‖p‖) : F r p = 0 := by
    have hj : radius < ‖join p.1 p.2‖ := by
      rw [forecastActiveCoordinateJoin_norm]
      exact hp
    have hg := hsupport (spatial, join p.1 p.2) hj
    simp only [F, f, hg, Complex.ofReal_zero, zero_mul]
  have he := integral_partialPeriodicGrid_sub_reference q F hf scale
    (allocatedActiveIntegerGridScale_pos U basis hR S.value) radius hs
  have hmain := forecastActive_density_test_grid_quadrature U basis B S hR hH q hRinv
    hradius hmesh density test C L K hdensity hcap htest hbound hsupport spatial
  change ‖∫ c, ((∑' k : IntActive → ℤ,
    f c (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
      ((∏ a, scale a : ℝ) : ℂ) - 𝔼 r : IntActive → ZMod q, ∫ z, f c r z)‖ ≤ _ at hmain
  rw [he] at hmain
  exact hmain

theorem forecastActive_density_test_reference_comparison
    {Spatial : Type*} [Fintype Spatial]
    (hR : ∀ j, 0 < R j) {H radius : ℝ} (hH : 0 ≤ H)
    (q : ℕ) [NeZero q] (hRinv : ∀ j, (R j)⁻¹ ≤ H)
    (hradius : 0 ≤ radius) (hmesh : (q : ℝ) * H / S.value ≤ 1)
    (density : ((Spatial → ℝ) × (Output → ℝ)) → ℝ)
    (test : (IntActive → ZMod q) → ((Spatial → ℝ) × (Output → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hdensity : LipschitzWith L density)
    (hcap : ∀ y, |density y| ≤ C) (htest : ∀ r, LipschitzWith K (test r))
    (hbound : ∀ r y, ‖test r y‖ ≤ 1)
    (hsupport : ∀ y, radius < ‖y.2‖ → density y = 0)
    (spatial : Spatial → ℝ) :
    let f := fun (c : Cont → ℝ) (r : IntActive → ZMod q) (z : IntActive → ℝ) =>
      (density (spatial, join c z) : ℂ) * test r (spatial, join c z)
    ‖(∫ c, (∑' k : IntActive → ℤ,
        f c (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
          ((∏ a, scale a : ℝ) : ℂ)) -
      𝔼 r : IntActive → ZMod q, ∫ y,
        (density (spatial, y) : ℂ) * test r (spatial, y)‖ ≤
      (2 * (2 * radius + 2) ^ Fintype.card IntActive * ((L : ℝ) + C * K) *
        ((q : ℝ) * H / S.value)) * (2 * radius) ^ Fintype.card Cont := by
  intro f
  let F := fun (r : IntActive → ZMod q) (y : Output → ℝ) =>
    (density (spatial, y) : ℂ) * test r (spatial, y)
  have hcmap : Continuous (fun y : Output → ℝ => (spatial, y)) :=
    continuous_const.prodMk continuous_id
  have hF (r : IntActive → ZMod q) : Integrable (F r) := by
    apply compactBox_complex_integrable _
      ((Complex.continuous_ofReal.comp (hdensity.continuous.comp hcmap)).mul
        ((htest r).continuous.comp hcmap)) radius
    intro y hy
    change (density (spatial, y) : ℂ) * test r (spatial, y) = 0
    rw [hsupport (spatial, y) hy, Complex.ofReal_zero, zero_mul]
  have hjoin (r : IntActive → ZMod q) :
      Integrable (fun c : Cont → ℝ => ∫ z : IntActive → ℝ, F r (join c z)) :=
    ((forecastActiveCoordinateJoin_integrable_iff (I := I) U basis S.value (F r)).mpr
      (hF r)).integral_prod_left
  have he : (∫ c : Cont → ℝ, 𝔼 r : IntActive → ZMod q, ∫ z, f c r z) =
      𝔼 r : IntActive → ZMod q, ∫ y, F r y := by
    change (∫ c : Cont → ℝ, 𝔼 r : IntActive → ZMod q, ∫ z, F r (join c z)) = _
    simp only [Finset.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ (fun r _ => hjoin r)]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    exact (forecastActiveCoordinateJoin_iterated_integral (I := I) U basis S.value (F r) (hF r)).symm
  have hmain := forecastActive_density_test_integral_comparison U basis B S hR hH q hRinv
    hradius hmesh density test C L K hdensity hcap htest hbound hsupport spatial
  change ‖(∫ c, (∑' k : IntActive → ℤ,
    f c (fun a => (k a : ZMod q)) (fun a => (k a : ℝ) / scale a)) /
      ((∏ a, scale a : ℝ) : ℂ)) -
    ∫ c, 𝔼 r : IntActive → ZMod q, ∫ z, f c r z‖ ≤ _ at hmain
  rw [he] at hmain
  exact hmain

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedActiveContainedTupleMap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "sides" => allocatedPrincipalSides B U basis S

noncomputable def allocatedActiveContainedProgression
    (step H : Input → ℕ) (c : Input → ℤ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (v : ∀ j, IntegerScalarCubeBox Empty (H j)) :
    PrincipalAxisTuples (α := Empty) (fun a => ¬short a) sides :=
  fun j i => ⟨(containedProgressionCubeMap Empty S.value (H j) (step j) (c j)
    S.positive (hsubset j) (v j) i : ℤ), by
      simpa only [principalAxisLength, allocatedPrincipalSides_not_short B U basis S j.1 j.2]
        using (containedProgressionCubeMap Empty S.value (H j) (step j) (c j)
          S.positive (hsubset j) (v j) i).property⟩

theorem allocatedActiveContainedProgression_value
    (step H : Input → ℕ) (c : Input → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (v : ∀ j, IntegerScalarCubeBox Empty (H j))
    (hv : (FiniteProbabilityWeights.pi
      (fun j => integerScalarCubeWeights Empty (H j) (hH j))).weight v ≠ 0) (j : Input) :
    (allocatedActiveContainedProgression B U basis S step H c hsubset v j none : ℤ) =
      c j + (step j : ℤ) * (v j none : ℤ) := by
  have hb := integerScalarCubePi_root_bounds H hH v hv j
  have hc : IntegerScalarCube (H j) (fun i => (v j i : ℤ)) := by
    intro t
    have ht : t = ∅ := Subsingleton.elim _ _
    subst t
    simpa only [integerScalarCubeValue, Finset.sum_empty, add_zero] using
      (show 0 ≤ (v j none : ℤ) ∧ (v j none : ℤ) < (H j : ℤ) from ⟨hb.1, by have := hH j; omega⟩)
  simpa only [allocatedActiveContainedProgression, ite_true] using
    containedProgressionCubeMap_value Empty S.value (H j) (step j) (c j)
      S.positive (hsubset j) (v j) hc none

theorem allocatedOriginalSampleFullSliceMap_contained_physical
    (step H : Input → ℕ) (c : Input → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (v : ∀ j, IntegerScalarCubeBox Empty (H j))
    (hv : (FiniteProbabilityWeights.pi
      (fun j => integerScalarCubeWeights Empty (H j) (hH j))).weight v ≠ 0)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (u : PrincipalAxisTuples (α := Empty) short sides) :
    allocatedOriginalSampleFullSliceMap B U basis S x u
      (fun _ _ => 0) (fun _ _ => 1) sample
      (fun j => ((c j : ℝ) + (step j : ℝ) * (v j none : ℝ)) / S.value) =
      fun o : Output => allocatedFullMixedSiteValue (R := R) U basis
        (allocatedOriginalSamplePhysicalMixedValue B U basis S sample x
          (principalAxisJoin short u
            (allocatedActiveContainedProgression B U basis S step H c hsubset v))) o.1.val := by
  have he (j : Input) :
      (allocatedActiveContainedProgression B U basis S step H c hsubset v j none : ℝ) =
      (c j : ℝ) + (step j : ℝ) * (v j none : ℝ) := by
    exact_mod_cast allocatedActiveContainedProgression_value B U basis S step H c hH hsubset v hv j
  simpa only [he] using allocatedOriginalSampleFullSliceMap_physical_join B U basis S sample x u
    (allocatedActiveContainedProgression B U basis S step H c hsubset v)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a))
  (fun a : Active => layerSamplerDegree I n (Subtype.val a))
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedActiveContainedTupleMap_eq
    (step H : Input → ℕ) (c : Input → ℤ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ)) :
    containedProgressionTupleMap (α := Empty)
      (fun a : Active => B (Subtype.val a)) (fun a : Active => layerSamplerDegree I n (Subtype.val a))
      (principalAxisLength (fun a => ¬short a) sides) H step c
      (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)
      (fun j => by
        simpa only [principalAxisLength, allocatedPrincipalSides_not_short B U basis S j.1 j.2]
          using hsubset j) =
      allocatedActiveContainedProgression B U basis S step H c hsubset := by
  funext v j i
  apply Subtype.ext
  simp only [containedProgressionTupleMap, allocatedActiveContainedProgression,
    containedProgressionCubeMap]
  split_ifs <;> rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NormalizedTwistAffineCells
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {K X : Type*} [Fintype K] [Fintype X]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem integerPhysicalSite_local_parameter_dist
    (N : X → ℕ) (P : K → ℕ) (hP : ∀ k, 0 < P k)
    (frame : Option K × X → ℤ) (u v : K → ℤ)
    (C : K → ℝ) (hC : ∀ k, 0 ≤ C k) {η : ℝ} (hη : 0 ≤ η)
    (hslope : ∀ k x, |(frame (some k, x) : ℝ) / N x| * P k ≤ C k)
    (hcell : ∀ k, |(u k : ℝ) / P k - (v k : ℝ) / P k| ≤ η) :
    dist (fun x => (integerPhysicalSite u frame x : ℝ) / N x)
      (fun x => (integerPhysicalSite v frame x : ℝ) / N x) ≤ η * ∑ k, C k := by
  apply (dist_pi_le_iff (mul_nonneg hη (Finset.sum_nonneg (fun k _ => hC k)))).mpr
  intro x
  rw [Real.dist_eq]
  have heq : (integerPhysicalSite u frame x : ℝ) / N x -
      (integerPhysicalSite v frame x : ℝ) / N x =
      ∑ k, ((u k : ℝ) / P k - (v k : ℝ) / P k) *
        ((frame (some k, x) : ℝ) / N x) * P k := by
    simp only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul, add_div,
      Finset.sum_div]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (P k : ℝ) ≠ 0 := by exact_mod_cast (hP k).ne'
    field_simp
  rw [heq]
  calc
    _ ≤ ∑ k, |((u k : ℝ) / P k - (v k : ℝ) / P k) *
        ((frame (some k, x) : ℝ) / N x) * P k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, η * C k := by
      apply Finset.sum_le_sum
      intro k _
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (P k) : (0 : ℝ) ≤ _), mul_assoc]
      exact mul_le_mul (hcell k) (hslope k x) (by positivity) hη
    _ = _ := (Finset.mul_sum _ _ _).symm

omit [Fintype X] in

theorem integerPhysicalSite_residue_of_parameter_residue
    (q : ℕ) (frame : Option K × X → ℤ) (u v : K → ℤ)
    (hcell : ∀ k, (u k : ZMod q) = (v k : ZMod q)) :
    (fun x => (integerPhysicalSite u frame x : ZMod q)) =
      (fun x => (integerPhysicalSite v frame x : ZMod q)) := by
  funext x
  simp only [integerPhysicalSite, Int.cast_add, Int.cast_sum, Int.cast_mul, hcell]

theorem eval_local_parameter_freezing [IsEmpty (Σ j, J j)]
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (P : K → ℕ) (hP : ∀ k, 0 < P k)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (frame : Option K × X → ℤ) (u v : K → ℤ)
    (C : K → ℝ) (hC : ∀ k, 0 ≤ C k) {η : ℝ} (hη : 0 ≤ η)
    (hslope : ∀ k x, |(frame (some k, x) : ℝ) / N x| * P k ≤ C k)
    (hcell : ∀ k, |(u k : ℝ) / P k - (v k : ℝ) / P k| ≤ η)
    (hres : ∀ k, (u k : ZMod W.modulus) = (v k : ZMod W.modulus)) :
    ‖W.eval N poly (integerPhysicalSite u frame) -
      W.eval N poly (integerPhysicalSite v frame)‖ ≤ (L : ℝ) * η * ∑ k, C k := by
  have hu : physicalGridFactorInput W.cover poly
      (fun x => (integerPhysicalSite u frame x : ℝ)) = 0 := Subsingleton.elim _ _
  have hv : physicalGridFactorInput W.cover poly
      (fun x => (integerPhysicalSite v frame x : ℝ)) = 0 := Subsingleton.elim _ _
  have hres' := integerPhysicalSite_residue_of_parameter_residue W.modulus frame u v hres
  have he := W.frozenTorus_spatial_error
    (fun x => (integerPhysicalSite v frame x : ZMod W.modulus))
    (fun x => (integerPhysicalSite u frame x : ℝ) / N x)
    (fun x => (integerPhysicalSite v frame x : ℝ) / N x) 0
  simp only [eval, hu, hv, hres']
  refine he.trans ?_
  exact (mul_le_mul_of_nonneg_left
    (integerPhysicalSite_local_parameter_dist N P hP frame u v C hC hη hslope hcell)
    L.coe_nonneg).trans_eq (by ring)

theorem correlation_after_freezing {T : Type*} [Fintype T]
    (μ : FiniteProbabilityWeights T) (twist signal : T → ℂ) (c : ℂ)
    (hc : ‖c‖ ≤ 1) (hsignal : ∀ t, ‖signal t‖ ≤ 1)
    {ε δ : ℝ} (hfreeze : ∀ t, μ.weight t ≠ 0 → ‖twist t - c‖ ≤ ε)
    (hbias : δ ≤ ‖μ.complexMean (fun t => star (twist t) * signal t)‖) :
    δ - ε ≤ ‖μ.complexMean signal‖ := by
  have he := μ.norm_complexMean_sub_le
    (fun t => star (twist t) * signal t) (fun t => star c * signal t)
    (fun _ => ε) (fun t ht => by
      rw [← sub_mul, ← star_sub, norm_mul, norm_star]
      exact (mul_le_mul (hfreeze t ht) (hsignal t) (norm_nonneg _) (by
        exact (norm_nonneg _).trans (hfreeze t ht))).trans_eq (mul_one _))
  rw [μ.mean_const] at he
  have hconst : μ.complexMean (fun t => star c * signal t) = star c * μ.complexMean signal := by
    simp only [FiniteProbabilityWeights.complexMean, Finset.mul_sum]
    congr 1
    funext t
    ring
  have hb : ‖μ.complexMean (fun t => star c * signal t)‖ ≤ ‖μ.complexMean signal‖ := by
    rw [hconst, norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)
  have ht := norm_le_norm_sub_add
    (μ.complexMean (fun t => star (twist t) * signal t))
    (μ.complexMean (fun t => star c * signal t))
  linarith

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

end OAI
end

