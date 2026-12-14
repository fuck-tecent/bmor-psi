import Conjectures.Erdos.ProgressionsPort.G0041
import Conjectures.Erdos.ProgressionsPort.G0123

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalCubeSelection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {dim : ℕ} (X : Type*) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin dim) S.value S.positive)

theorem allocatedOriginalPathLaw_finite_self_cube_selection
    {T : Type*} [Nonempty T] (e : T → LayerSamplerVariables G I n B → ℤ)
    (he : Function.Injective e)
    (hcover : ∀ t ∈ integerBox sides, ∃ u, e u = t) (f : (X → ℤ) → ℂ)
    (Good : (G → IntegerScalarCubeBox (Fin dim) S.value) → Prop)
    (genuine : ∀ x, Good x → (X → ℤ) → ℂ)
    {δ ε : ℝ} (hδ : 0 < δ)
    (hcomparison :
      ‖(allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
          stride cells hmass bases hbases htotal).complexMean (fun z =>
            𝔼 cube : SupportedCube dim (integerBox sides : Set (LayerSamplerVariables G I n B → ℤ)),
              physicalCubeSiteTest (integerSelfSiteTest dim f)
                (physicalCubeRootDifferences cube.val.2 cube.val.1 z.1.val z.2.val)) -
        (kernelLaw).goodPartBaseMean bases Good genuine‖ ≤ ε)
    (hdetected : δ + ε ≤
      ((allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem N hN hW hτ hξ
        stride cells hmass bases hbases htotal).complexMean (fun z =>
          normalizedSupportedCubeSum dim (integerBox sides)
            (fun _ t => finiteSiteExtension e
              (fun u => f (jointIntegerPhysicalSite (e u) (z.1.val, z.2.val))) t))).re) :
    ∃ (x : G → IntegerScalarCubeBox (Fin dim) S.value) (hx : Good x) (base : X → ℤ),
      0 < (kernelLaw).weight x ∧ base ∈ bases ∧ δ ≤ (genuine x hx base).re := by
  have hfinite := allocatedOriginalPathLaw_finite_self_cube_source (dim := dim) B U b hb o hR hσ
    S X poly hmem N hN hW hτ hξ stride cells hmass bases hbases htotal e he hcover f
  have hphysical := allocatedOriginalPathLaw_cube_source (dim := dim) B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal
      (physicalCubeSiteTest (integerSelfSiteTest dim f))
  rw [hfinite, ← hphysical] at hdetected
  exact (kernelLaw).exists_good_base_of_comparison bases hbases Good genuine hδ hcomparison hdetected

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AllocatedNiltestSourceSelection
noncomputable section
namespace OAI

universe u v w w₁ w₂ w₃ w₄

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_nested_box_niltest_detection (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I] {L : Type u} [LieRing L] [LieAlgebra ℚ L] {dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s dim) (p : ℝ), 0 ≤ p →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) p →
      ∀ (T : D.Niltest (fun _ : I => 1)), T.ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) p) →
      ∀ (c b : I → ℤ) (m d : ℕ) (H K : I → ℕ), 0 < m → 0 < d → (∀ i, 0 < K i) →
      commonStrideBox b d K ⊆ commonStrideBox c m H →
      ∀ f : (I → ℤ) → ℂ, (∀ x ∈ commonStrideBox b d K, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (commonStrideBox b d K) f
        (fun y => T.eval (commonStrideIndex c m y))‖ →
      Real.exp (-((p + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1) (integerBox K)
        (fun x => f (commonStridePoint b d x)) := by
  obtain ⟨C, hC, hdetect⟩ := exists_polynomial_box_detection s P
  refine ⟨C, hC, ?_⟩
  intro I _ _ L _ _ dim _ _ _ _ D p hp hI T hT c b m d H K hm hd hK hsub f hf hcorr
  obtain ⟨U, hU, heval⟩ := T.exists_nested_box_restriction c b hm hd H K hK hsub
  let _ : ∀ i, NeZero (K i) := fun i => ⟨(hK i).ne'⟩
  have hzero : translatedIntegerBox (0 : I → ℤ) K = integerBox K := by
    simp [translatedIntegerBox, translateSupport]
  have hcorr' : Real.exp (-p) ≤ ‖finiteCorrelation (integerBox K)
      (fun x => f (commonStridePoint b d x)) U.eval‖ := by
    rw [finiteCorrelation_commonStrideBox b hd] at hcorr
    have he : finiteCorrelation (integerBox K) (fun x => f (commonStridePoint b d x)) U.eval =
        finiteCorrelation (integerBox K) (fun x => f (commonStridePoint b d x))
          (fun x => T.eval (commonStrideIndex c m (commonStridePoint b d x))) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [heval x hx]
    rwa [he]
  have hn := hdetect D p hp hI (fun _ : I => 1) (fun _ => zero_lt_one) U ((hU _).mpr hT)
    0 K (fun x => f (commonStridePoint b d x))
    (fun x hx => hf _ (commonStridePoint_mem b d K (hzero ▸ hx))) (hzero.symm ▸ hcorr')
  simpa only [hzero] using hn

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_finite_site_niltest_detection (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I] {L : Type u} [LieRing L] [LieAlgebra ℚ L] {dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s dim) (p : ℝ), 0 ≤ p →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) p →
      ∀ (U : D.Niltest (fun _ : I => 1)), U.ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) p) →
      ∀ {T : Type w} [Nonempty T] [DecidableEq T] (e : T → I → ℤ), Function.Injective e →
      ∀ (A S : Finset T) (c b : I → ℤ) (m d : ℕ) (H K : I → ℕ),
      0 < m → 0 < d → (∀ i, 0 < K i) → A ⊆ S →
      S.image e = commonStrideBox c m H → A.image e = commonStrideBox b d K →
      ∀ (f w : T → ℂ), (∀ t, ‖f t‖ ≤ 1) →
      (∀ t ∈ S, w t = star (U.eval (commonStrideIndex c m (e t)))) →
      Real.exp (-p) ≤ ‖𝔼 t ∈ A, f t * w t‖ →
      Real.exp (-((p + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1) (integerBox K)
        (fun x => finiteSiteExtension e f (commonStridePoint b d x)) := by
  obtain ⟨C, hC, hdetect⟩ := exists_nested_box_niltest_detection s P
  refine ⟨C, hC, ?_⟩
  intro I _ _ L _ _ dim _ _ _ _ D p hp hI U hU T _ _ e he A S c b m d H K hm hd hK hAS hS hA f w hf hw hc
  have hsub : commonStrideBox b d K ⊆ commonStrideBox c m H := by
    rw [← hA, ← hS]
    exact Finset.image_subset_image hAS
  have heq := finiteSiteExtension_test_mean e he A f w
    (fun y => U.eval (commonStrideIndex c m y)) (fun t ht => hw t (hAS ht))
  rw [heq, hA] at hc
  exact hdetect D p hp hI U hU c b m d H K hm hd hK hsub (finiteSiteExtension e f)
    (fun x _ => finiteSiteExtension_norm_le e f hf x) hc

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators Classical

theorem exists_sampled_niltest_cube_detection (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I]
      {Ω : Type w₁} [Fintype Ω] [Nonempty Ω] {T : Type w₂} [Fintype T] [Nonempty T]
      {X : Type w₃} {J : Ω → Type w₄} [∀ z, Nonempty (J z)]
      {L : ∀ z, J z → Type u} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
      {dim : ∀ z, J z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)] [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
      (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dim z j))
      (U : ∀ z j, (D z j).Niltest (fun _ : I => 1))
      (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
      (S : ∀ z, J z → Finset T) (e : T → I → ℤ), Function.Injective e →
      ∀ (c : ∀ z, J z → I → ℤ) (m : ∀ z, J z → ℕ) (H : ∀ z, J z → I → ℕ),
      (∀ z j, 0 < m z j) → (∀ z j, (S z j).image e = commonStrideBox (c z j) (m z j) (H z j)) →
      ∀ (p q : ℝ) (N : I → ℕ), 0 ≤ p → 0 ≤ q →
      (∀ z j, IsDenseCommonStrideBox N p ((S z j).image e)) →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q →
      (∀ z j, (U z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q)) →
      (∀ z j, ((U z j).normBound : ℝ) ≤ 1) →
      ∀ (v : X → ℂ) (α : ℝ), (∀ x, ‖v x‖ ≤ 1) → 0 < α → α ≤ 1 →
      Fintype.card I * Real.exp (-p) ≤ α / 8 → Real.exp (-q) ≤ α / 4 →
      α ≤ sampledSliceSeminorm μ F S
        (fun z j t => star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))) v →
      ∃ (b : I → ℤ) (d : ℕ) (K : I → ℕ), 0 < d ∧ (∀ i, 0 < K i) ∧
        IsDenseCommonStrideBox N (p + 1) (commonStrideBox b d K) ∧
        commonStrideBox b d K ⊆ Finset.univ.image e ∧
        (Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) * (α / 2)) *
          Real.exp (-((q + C) ^ C)) ^ (2 ^ (s + 1)) ≤
          (μ.complexMean (fun z => normalizedSupportedCubeSum (s + 1) (integerBox K)
            (fun _ x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x)))).re := by
  obtain ⟨C, hC, hdetect⟩ := exists_finite_site_niltest_detection s P
  refine ⟨C, hC, ?_⟩
  intro I _ _ Ω _ _ T _ _ X J _ L _ _ dim _ _ _ _ D U μ F S e he c m H hm hS p q N hp hq
    hslice hI hU hcap v α hv hα hαone hmesh hthreshold hmean
  let w : ∀ z, J z → T → ℂ := fun z j t =>
    star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))
  have hw (z) (j) (t) : ‖w z j t‖ ≤ 1 := by
    simpa only [w, norm_star] using
      ((U z j).norm_eval_le (commonStrideIndex (c z j) (m z j) (e t))).trans (hcap z j)
  obtain ⟨A, hAn, hAdense, G, j, hmass, hcorr⟩ :=
    exists_dense_common_sampled_box_of_seminorm μ F S w e he hp N hslice hw v hv hα hαone hmesh hmean
  have hDense := hAdense
  obtain ⟨b, d, K, hd, hK, _, _, hA⟩ := hAdense
  have hnorm (z : Ω) (hz : z ∈ G) :
      Real.exp (-((q + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1) (integerBox K)
        (fun x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x)) := by
    exact hdetect (D z (j z)) q hq hI (U z (j z)) (hU z (j z)) e he A (S z (j z))
      (c z (j z)) b (m z (j z)) d (H z (j z)) K (hm z (j z)) hd hK
      (hcorr z hz).1 (hS z (j z)) hA (fun t => v (F z t)) (w z (j z))
      (fun t => hv _) (fun _ _ => rfl) (hthreshold.trans (hcorr z hz).2)
  refine ⟨b, d, K, hd, hK, ?_, ?_, ?_⟩
  · rw [← hA]
    exact hDense
  · rw [← hA]
    exact Finset.image_subset_image (Finset.subset_univ A)
  · let _ : ∀ i, NeZero (K i) := fun i => ⟨(hK i).ne'⟩
    exact sampled_normalized_cube_lower_bound (boxReduction_reflectsPairSums K) μ G s
      (fun z x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x))
      (Real.exp_nonneg _) hmass hnorm

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators Classical

theorem exists_sampled_niltest_cube_detection_with_sides (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I]
      {Ω : Type w₁} [Fintype Ω] [Nonempty Ω] {T : Type w₂} [Fintype T] [Nonempty T]
      {X : Type w₃} {J : Ω → Type w₄} [∀ z, Nonempty (J z)]
      {L : ∀ z, J z → Type u} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
      {dim : ∀ z, J z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)] [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
      (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dim z j))
      (U : ∀ z j, (D z j).Niltest (fun _ : I => 1))
      (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
      (S : ∀ z, J z → Finset T) (e : T → I → ℤ), Function.Injective e →
      ∀ (c : ∀ z, J z → I → ℤ) (m : ∀ z, J z → ℕ) (H : ∀ z, J z → I → ℕ),
      (∀ z j, 0 < m z j) → (∀ z j, (S z j).image e = commonStrideBox (c z j) (m z j) (H z j)) →
      ∀ (p q : ℝ) (N : I → ℕ), 0 ≤ p → 0 ≤ q →
      (∀ z j, IsDenseCommonStrideBox N p ((S z j).image e)) →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q →
      (∀ z j, (U z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q)) →
      (∀ z j, ((U z j).normBound : ℝ) ≤ 1) →
      ∀ (v : X → ℂ) (α : ℝ), (∀ x, ‖v x‖ ≤ 1) → 0 < α → α ≤ 1 →
      Fintype.card I * Real.exp (-p) ≤ α / 8 → Real.exp (-q) ≤ α / 4 →
      α ≤ sampledSliceSeminorm μ F S
        (fun z j t => star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))) v →
      ∃ (b : I → ℤ) (d : ℕ) (K : I → ℕ), 0 < d ∧ (∀ i, 0 < K i) ∧
        (∀ i, integerProgressionSupport (b i) (d : ℤ) (K i) ⊆ Finset.Ico (0 : ℤ) (N i : ℤ)) ∧
        (∀ i, Real.exp (-(p + 1)) * N i ≤ (K i : ℝ)) ∧
        IsDenseCommonStrideBox N (p + 1) (commonStrideBox b d K) ∧
        commonStrideBox b d K ⊆ Finset.univ.image e ∧
        (Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) * (α / 2)) *
          Real.exp (-((q + C) ^ C)) ^ (2 ^ (s + 1)) ≤
          (μ.complexMean (fun z => normalizedSupportedCubeSum (s + 1) (integerBox K)
            (fun _ x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x)))).re := by
  obtain ⟨C, hC, hdetect⟩ := exists_finite_site_niltest_detection s P
  refine ⟨C, hC, ?_⟩
  intro I _ _ Ω _ _ T _ _ X J _ L _ _ dim _ _ _ _ D U μ F S e he c m H hm hS p q N hp hq
    hslice hI hU hcap v α hv hα hαone hmesh hthreshold hmean
  let w : ∀ z, J z → T → ℂ := fun z j t =>
    star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))
  have hw (z) (j) (t) : ‖w z j t‖ ≤ 1 := by
    simpa only [w, norm_star] using
      ((U z j).norm_eval_le (commonStrideIndex (c z j) (m z j) (e t))).trans (hcap z j)
  obtain ⟨A, hAn, hAdense, G, j, hmass, hcorr⟩ :=
    exists_dense_common_sampled_box_of_seminorm μ F S w e he hp N hslice hw v hv hα hαone hmesh hmean
  have hDense := hAdense
  obtain ⟨b, d, K, hd, hK, hsubsetK, hdenseK, hA⟩ := hAdense
  have hnorm (z : Ω) (hz : z ∈ G) :
      Real.exp (-((q + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1) (integerBox K)
        (fun x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x)) := by
    exact hdetect (D z (j z)) q hq hI (U z (j z)) (hU z (j z)) e he A (S z (j z))
      (c z (j z)) b (m z (j z)) d (H z (j z)) K (hm z (j z)) hd hK
      (hcorr z hz).1 (hS z (j z)) hA (fun t => v (F z t)) (w z (j z))
      (fun t => hv _) (fun _ _ => rfl) (hthreshold.trans (hcorr z hz).2)
  refine ⟨b, d, K, hd, hK, hsubsetK, hdenseK, ?_, ?_, ?_⟩
  · rw [← hA]
    exact hDense
  · rw [← hA]
    exact Finset.image_subset_image (Finset.subset_univ A)
  · let _ : ∀ i, NeZero (K i) := fun i => ⟨(hK i).ne'⟩
    exact sampled_normalized_cube_lower_bound (boxReduction_reflectsPairSums K) μ G s
      (fun z x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x))
      (Real.exp_nonneg _) hmass hnorm

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators Classical

theorem exists_sampled_niltest_fullbox_detection (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I]
      {Ω : Type w₁} [Fintype Ω] [Nonempty Ω] {T : Type w₂} [Fintype T] [Nonempty T]
      {X : Type w₃} {J : Ω → Type w₄} [∀ z, Nonempty (J z)]
      {L : ∀ z, J z → Type u} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
      {dim : ∀ z, J z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)] [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
      (D : ∀ z j, RationalFilteredNilmanifold (L z j) (s + 1) (dim z j))
      (U : ∀ z j, (D z j).Niltest (fun _ : I => 1))
      (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
      (S : ∀ z, J z → Finset T) (e : T → I → ℤ), Function.Injective e →
      ∀ (c : ∀ z, J z → I → ℤ) (m : ∀ z, J z → ℕ) (H : ∀ z, J z → I → ℕ),
      (∀ z j, 0 < m z j) → (∀ z j, (S z j).image e = commonStrideBox (c z j) (m z j) (H z j)) →
      ∀ (p q : ℝ) (N : I → ℕ), 0 ≤ p → 0 ≤ q → (∀ i, 0 < N i) →
      (∀ z j, IsDenseCommonStrideBox N p ((S z j).image e)) →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q →
      (∀ z j, (U z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q)) →
      (∀ z j, ((U z j).normBound : ℝ) ≤ 1) →
      ∀ (v : X → ℂ) (α : ℝ), (∀ x, ‖v x‖ ≤ 1) → 0 < α → α ≤ 1 →
      Fintype.card I * Real.exp (-p) ≤ α / 8 → Real.exp (-q) ≤ α / 4 →
      α ≤ sampledSliceSeminorm μ F S
        (fun z j t => star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))) v →
      (Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) * (α / 2)) *
        Real.exp (-denseBoxGowersTransferCost s (Fintype.card I) (p + 1) ((q + C) ^ C)) ^
          (2 ^ (s + 2)) ≤
        (μ.complexMean (fun z => normalizedSupportedCubeSum (s + 2) (integerBox N)
          (fun _ x => finiteSiteExtension e (fun t => v (F z t)) x))).re := by
  obtain ⟨C, hC, hdetect⟩ := exists_finite_site_niltest_detection (s + 1) P
  refine ⟨C, hC, ?_⟩
  intro I _ _ Ω _ _ T _ _ X J _ L _ _ dim _ _ _ _ D U μ F S e he c m H hm hS p q N hp hq
    hN hslice hI hU hcap v α hv hα hαone hmesh hthreshold hmean
  let w : ∀ z, J z → T → ℂ := fun z j t =>
    star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))
  have hw (z) (j) (t) : ‖w z j t‖ ≤ 1 := by
    simpa only [w, norm_star] using
      ((U z j).norm_eval_le (commonStrideIndex (c z j) (m z j) (e t))).trans (hcap z j)
  obtain ⟨A, hAn, hAdense, G, j, hmass, hcorr⟩ :=
    exists_dense_common_sampled_box_of_seminorm μ F S w e he hp N hslice hw v hv hα hαone hmesh hmean
  have hDense := hAdense
  obtain ⟨b, d, K, hd, hK, _, _, hA⟩ := hAdense
  let : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  have hnorm (z : Ω) (hz : z ∈ G) :
      Real.exp (-denseBoxGowersTransferCost s (Fintype.card I) (p + 1) ((q + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 2) (integerBox N)
          (fun x => finiteSiteExtension e (fun t => v (F z t)) x) := by
    have hlocal : Real.exp (-((q + C) ^ C)) ≤ finiteSupportGowersNorm (s + 2) (integerBox K)
        (fun x => finiteSiteExtension e (fun t => v (F z t)) (commonStridePoint b d x)) :=
      hdetect (D z (j z)) q hq hI (U z (j z)) (hU z (j z)) e he A (S z (j z))
        (c z (j z)) b (m z (j z)) d (H z (j z)) K (hm z (j z)) hd hK
        (hcorr z hz).1 (hS z (j z)) hA (fun t => v (F z t)) (w z (j z))
        (fun t => hv _) (fun _ _ => rfl) (hthreshold.trans (hcorr z hz).2)
    have hdense : IsDenseCommonStrideBox N (p + 1) (commonStrideBox b d K) := by
      rw [← hA]
      exact hDense
    have hlocal' : Real.exp (-((q + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 2) (commonStrideBox b d K)
          (finiteSiteExtension e (fun t => v (F z t))) := by
      rwa [finiteSupportGowersNorm_commonStride (s + 2) b hd K]
    exact denseBox_gowers_transfer s N (by linarith) (by positivity) hdense
      (finiteSiteExtension e (fun t => v (F z t)))
      (fun x _ => finiteSiteExtension_norm_le e _ (fun t => hv _) x) hlocal'
  exact sampled_normalized_cube_lower_bound (boxReduction_reflectsPairSums N) μ G (s + 1)
    (fun z x => finiteSiteExtension e (fun t => v (F z t)) x) (Real.exp_nonneg _) hmass hnorm

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators Classical

theorem exists_sampled_niltest_fullbox_detection_uniform (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {I : Type v} [Fintype I] [DecidableEq I]
      {Ω : Type w₁} [Fintype Ω] [Nonempty Ω] {T : Type w₂} [Fintype T] [Nonempty T]
      {X : Type w₃} {J : Ω → Type w₄} [∀ z, Nonempty (J z)]
      {L : ∀ z, J z → Type u} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
      {dim : ∀ z, J z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)] [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
      (D : ∀ z j, RationalFilteredNilmanifold (L z j) (s + 1) (dim z j))
      (U : ∀ z j, (D z j).Niltest (fun _ : I => 1))
      (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
      (S : ∀ z, J z → Finset T) (e : T → I → ℤ), Function.Injective e →
      ∀ (c : ∀ z, J z → I → ℤ) (m : ∀ z, J z → ℕ) (H : ∀ z, J z → I → ℕ),
      (∀ z j, 0 < m z j) → (∀ z j, (S z j).image e = commonStrideBox (c z j) (m z j) (H z j)) →
      ∀ (p q : ℝ) (N : I → ℕ), 0 ≤ p → 0 ≤ q → (∀ i, 0 < N i) →
      (∀ z j, IsDenseCommonStrideBox N p ((S z j).image e)) →
      (Fintype.card I : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q →
      (∀ z j, (U z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q)) →
      (∀ z j, ((U z j).normBound : ℝ) ≤ 1) →
      ∀ (v : X → ℂ) (α : ℝ), (∀ x, ‖v x‖ ≤ 1) → 0 < α → α ≤ 1 →
      Fintype.card I * Real.exp (-p) ≤ α / 8 → Real.exp (-q) ≤ α / 4 →
      α ≤ sampledSliceSeminorm μ F S
        (fun z j t => star ((U z j).eval (commonStrideIndex (c z j) (m z j) (e t)))) v →
      Real.exp (-((p + q + C) ^ C)) ≤
        (μ.complexMean (fun z => normalizedSupportedCubeSum (s + 2) (integerBox N)
          (fun _ x => finiteSiteExtension e (fun t => v (F z t)) x))).re := by
  obtain ⟨C₀, hC₀, hdetect⟩ := exists_sampled_niltest_fullbox_detection s P
  obtain ⟨C, hC, hbudget⟩ := exists_sampledFullboxDetection_budget s C₀ P
  refine ⟨C, hC, ?_⟩
  intro I _ _ Ω _ _ T _ _ X J _ L _ _ dim _ _ _ _ D U μ F S e he c m H hm hS p q N hp hq
    hN hslice hI hU hcap v α hv hα hαone hmesh hthreshold hmean
  have hwhole := hdetect D U μ F S e he c m H hm hS p q N hp hq hN hslice hI hU hcap
    v α hv hα hαone hmesh hthreshold hmean
  have hcost := hbudget p q (Fintype.card I) hp hq hI
  exact (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans
    ((sampledFullboxDetection_exp_lower s C₀ (Fintype.card I) p q α hthreshold).trans hwhole)

end Erdos3

end

section

namespace Erdos3

noncomputable def sampledSlicedDetectionConstant (s : ℕ) (P : Polynomial ℕ) : ℕ :=
  Classical.choose (exists_sampled_niltest_cube_detection.{0,0,0,0,0,0} s P)

theorem sampledSlicedDetectionConstant_two_le (s : ℕ) (P : Polynomial ℕ) :
    2 ≤ sampledSlicedDetectionConstant s P :=
  (Classical.choose_spec (exists_sampled_niltest_cube_detection.{0,0,0,0,0,0} s P)).1

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_niltest_sliced_detection
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f) :
    ∃ (c₀ : LayerSamplerVariables G I n B → ℤ) (step₀ : ℕ)
      (H₀ : LayerSamplerVariables G I n B → ℕ) (_hstep₀ : 0 < step₀) (hH₀ : ∀ k, 0 < H₀ k),
      IsDenseCommonStrideBox sides (p + 1) (commonStrideBox c₀ step₀ H₀) ∧
      commonStrideBox c₀ step₀ H₀ ⊆ Finset.univ.image e ∧
      (Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
        Real.exp (-((q + sampledSlicedDetectionConstant s P) ^ sampledSlicedDetectionConstant s P)) ^
          (2 ^ (s + 1)) ≤
        (allocatedSlicedCubeSource (dim := s + 1) B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases H₀ hH₀ c₀ step₀ f).re := by
  obtain ⟨z, _⟩ := (pathLaw).exists_weight_pos
  let : Nonempty Path := ⟨z⟩
  obtain ⟨c₀, step₀, H₀, hstep₀, hH₀, hdense₀, hcover₀, hcube⟩ :=
    (Classical.choose_spec (exists_sampled_niltest_cube_detection.{0,0,0,0,0,0} s P)).2
      D V (pathLaw) (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val))
      slices e he c step H hstep hslices p q sides hp hq hdense hdimension hcomplexity hcap
      f α hf hα hαone hmesh hthreshold hdetected
  have hcover' (t) (ht : t ∈ integerBox H₀) : ∃ u, e u = commonStridePoint c₀ step₀ t := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hcover₀ (commonStridePoint_mem c₀ step₀ H₀ ht))
    exact ⟨u, hu⟩
  have hext (z : Path) :
      normalizedSupportedCubeSum (s + 1) (integerBox H₀)
        (fun _ t => finiteSiteExtension e
          (fun u => f (jointIntegerPhysicalSite (e u) (z.1.val, z.2.val))) (commonStridePoint c₀ step₀ t)) =
      normalizedSupportedCubeSum (s + 1) (integerBox H₀)
        (fun _ t => f (jointIntegerPhysicalSite (commonStridePoint c₀ step₀ t) (z.1.val, z.2.val))) := by
    exact normalizedSupportedCubeSum_finiteSiteExtension_on_map (s + 1) (integerBox H₀)
      e he (commonStridePoint c₀ step₀) hcover'
      (fun t => f (jointIntegerPhysicalSite t (z.1.val, z.2.val)))
  simp only [hext] at hcube
  rw [allocatedOriginalPathLaw_sliced_cube_source B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal H₀ hH₀ c₀ step₀ f] at hcube
  exact ⟨c₀, step₀, H₀, hstep₀, hH₀, hdense₀, hcover₀, hcube⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

noncomputable def sampledFullboxDetectionConstant (s : ℕ) (P : Polynomial ℕ) : ℕ :=
  Classical.choose (exists_sampled_niltest_fullbox_detection_uniform.{0,0,0,0,0,0} s P)

theorem sampledFullboxDetectionConstant_two_le (s : ℕ) (P : Polynomial ℕ) :
    2 ≤ sampledFullboxDetectionConstant s P :=
  (Classical.choose_spec (exists_sampled_niltest_fullbox_detection_uniform.{0,0,0,0,0,0} s P)).1

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_niltest_selection
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    (hcover : ∀ t ∈ integerBox sides, ∃ u, e u = t)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) (s + 1) (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f)
    (Good : (G → IntegerScalarCubeBox (Fin (s + 2)) S.value) → Prop)
    (genuine : ∀ x, Good x → (X → ℤ) → ℂ)
    {E η : ℝ}
    (hE : (p + q + sampledFullboxDetectionConstant s P) ^
      sampledFullboxDetectionConstant s P + 5 ≤ E)
    (hη : η ≤ Real.exp (-((p + q + sampledFullboxDetectionConstant s P) ^
      sampledFullboxDetectionConstant s P + 5)))
    (hcomparison :
      ‖(pathLaw).complexMean (fun z =>
        𝔼 cube : SupportedCube (s + 2) (integerBox sides : Set (LayerSamplerVariables G I n B → ℤ)),
          physicalCubeSiteTest (integerSelfSiteTest (s + 2) f)
            (physicalCubeRootDifferences cube.val.2 cube.val.1 z.1.val z.2.val)) -
        (kernelLaw).goodPartBaseMean bases Good genuine‖ ≤ 2 * Real.exp (-E) + η) :
    ∃ (x : G → IntegerScalarCubeBox (Fin (s + 2)) S.value) (hx : Good x) (base : X → ℤ),
      0 < (kernelLaw).weight x ∧ base ∈ bases ∧
        Real.exp (-((p + q + sampledFullboxDetectionConstant s P) ^
          sampledFullboxDetectionConstant s P + 1)) ≤ (genuine x hx base).re := by
  obtain ⟨z, _⟩ := (pathLaw).exists_weight_pos
  let : Nonempty Path := ⟨z⟩
  have hparam : ∀ i, 0 < sides i := by
    intro i
    cases i with
    | inl g => exact S.positive
    | inr i => exact allocatedPrincipalSides_pos B U b S i
  have hcube := (Classical.choose_spec
    (exists_sampled_niltest_fullbox_detection_uniform.{0,0,0,0,0,0} s P)).2
    D V (pathLaw) (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val))
    slices e he c step H hstep hslices p q sides hp hq hparam hdense hdimension hcomplexity hcap
    f α hf hα hαone hmesh hthreshold hdetected
  exact allocatedOriginalPathLaw_finite_self_cube_selection B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal e he hcover f Good genuine
    (Real.exp_pos _) hcomparison ((sourceDetection_error_share hE hη).trans hcube)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AllocatedNiltestSupportedSlicedDetection
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def sampledSupportedSlicedDetectionConstant (s : ℕ) (P : Polynomial ℕ) : ℕ :=
  Classical.choose (exists_sampled_niltest_cube_detection_with_sides.{0,0,0,0,0,0} s P)

theorem sampledSupportedSlicedDetectionConstant_two_le (s : ℕ) (P : Polynomial ℕ) :
    2 ≤ sampledSupportedSlicedDetectionConstant s P :=
  (Classical.choose_spec (exists_sampled_niltest_cube_detection_with_sides.{0,0,0,0,0,0} s P)).1

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {s : ℕ} (X : Type) [Fintype X]
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

variable (N : X → ℕ) (hN : ∀ t, 0 < N t)
variable {W τ ξ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hξ : 0 < ξ)
variable (stride : X → ℕ)
variable (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))

local notation "widths" => narrowTrimmedSpatialWidths (G := G)
  (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N

variable (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N) z)
variable (bases : Finset (X → ℤ)) (hbases : bases.Nonempty)
variable (htotal : 0 < selectedJointDensityMass bases stride cells
  (narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N)
  (allocatedJointBaseDensity B U b hb o hR hσ S X poly hmem))

local notation "sides" => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S)
local notation "kernelLaw" => FiniteProbabilityWeights.pi
  (fun _ : G => integerScalarCubeWeights (Fin (s + 2)) S.value S.positive)

local notation "Path" => bases × rectangularWeightIndices 0 widths 1
local notation "pathLaw" => allocatedOriginalPathLaw B U b hb o hR hσ S X poly hmem
  N hN hW hτ hξ stride cells hmass bases hbases htotal

theorem allocatedOriginalPathLaw_niltest_sliced_detection_with_sides
    (P : Polynomial ℕ)
    {T : Type} [Fintype T] [Nonempty T]
    (e : T → LayerSamplerVariables G I n B → ℤ) (he : Function.Injective e)
    {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
    {L : ∀ z, Tests z → Type} [∀ z j, LieRing (L z j)] [∀ z j, LieAlgebra ℚ (L z j)]
    {dims : ∀ z, Tests z → ℕ}
    [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] L z j)]
    [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L z j)]
    [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] L z j)]
    (D : ∀ z j, RationalFilteredNilmanifold (L z j) s (dims z j))
    (V : ∀ z j, (D z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
    (slices : ∀ z, Tests z → Finset T)
    (c : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
    (step : ∀ z, Tests z → ℕ)
    (H : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ)
    (hstep : ∀ z j, 0 < step z j)
    (hslices : ∀ z j, (slices z j).image e = commonStrideBox (c z j) (step z j) (H z j))
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hdense : ∀ z j, IsDenseCommonStrideBox sides p ((slices z j).image e))
    (hdimension : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) q)
    (hcomplexity : ∀ z j, (V z j).ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) q))
    (hcap : ∀ z j, ((V z j).normBound : ℝ) ≤ 1)
    (f : (X → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (α : ℝ) (hα : 0 < α) (hαone : α ≤ 1)
    (hmesh : Fintype.card (LayerSamplerVariables G I n B) * Real.exp (-p) ≤ α / 8)
    (hthreshold : Real.exp (-q) ≤ α / 4)
    (hdetected : α ≤ sampledSliceSeminorm (pathLaw)
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((V z j).eval (commonStrideIndex (c z j) (step z j) (e t)))) f) :
    ∃ (c₀ : LayerSamplerVariables G I n B → ℤ) (step₀ : ℕ)
      (H₀ : LayerSamplerVariables G I n B → ℕ) (_hstep₀ : 0 < step₀) (hH₀ : ∀ k, 0 < H₀ k),
      (∀ i, integerProgressionSupport (c₀ i) (step₀ : ℤ) (H₀ i) ⊆ Finset.Ico (0 : ℤ) (sides i : ℤ)) ∧
      (∀ i, Real.exp (-(p + 1)) * sides i ≤ (H₀ i : ℝ)) ∧
      IsDenseCommonStrideBox sides (p + 1) (commonStrideBox c₀ step₀ H₀) ∧
      commonStrideBox c₀ step₀ H₀ ⊆ Finset.univ.image e ∧
      (Real.exp (-((5 * p + 20) * Fintype.card (LayerSamplerVariables G I n B) + p + 2)) * (α / 2)) *
        Real.exp (-((q + sampledSupportedSlicedDetectionConstant s P) ^ sampledSupportedSlicedDetectionConstant s P)) ^
          (2 ^ (s + 1)) ≤
        (allocatedSlicedCubeSource (dim := s + 1) B U b hb o hR hσ S X poly hmem
          N hN hW hτ hξ stride cells hmass bases H₀ hH₀ c₀ step₀ f).re := by
  obtain ⟨z, _⟩ := (pathLaw).exists_weight_pos
  let : Nonempty Path := ⟨z⟩
  obtain ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hcounts₀, hdense₀, hcover₀, hcube⟩ :=
    (Classical.choose_spec (exists_sampled_niltest_cube_detection_with_sides.{0,0,0,0,0,0} s P)).2
      D V (pathLaw) (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val))
      slices e he c step H hstep hslices p q sides hp hq hdense hdimension hcomplexity hcap
      f α hf hα hαone hmesh hthreshold hdetected
  have hcover' (t) (ht : t ∈ integerBox H₀) : ∃ u, e u = commonStridePoint c₀ step₀ t := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hcover₀ (commonStridePoint_mem c₀ step₀ H₀ ht))
    exact ⟨u, hu⟩
  have hext (z : Path) :
      normalizedSupportedCubeSum (s + 1) (integerBox H₀)
        (fun _ t => finiteSiteExtension e
          (fun u => f (jointIntegerPhysicalSite (e u) (z.1.val, z.2.val))) (commonStridePoint c₀ step₀ t)) =
      normalizedSupportedCubeSum (s + 1) (integerBox H₀)
        (fun _ t => f (jointIntegerPhysicalSite (commonStridePoint c₀ step₀ t) (z.1.val, z.2.val))) := by
    exact normalizedSupportedCubeSum_finiteSiteExtension_on_map (s + 1) (integerBox H₀)
      e he (commonStridePoint c₀ step₀) hcover'
      (fun t => f (jointIntegerPhysicalSite t (z.1.val, z.2.val)))
  simp only [hext] at hcube
  rw [allocatedOriginalPathLaw_sliced_cube_source B U b hb o hR hσ S X poly hmem
    N hN hW hτ hξ stride cells hmass bases hbases htotal H₀ hH₀ c₀ step₀ f] at hcube
  exact ⟨c₀, step₀, H₀, hstep₀, hH₀, hsubset₀, hcounts₀, hdense₀, hcover₀, hcube⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CubeMixtureVertex
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_large_vertex_of_cube_mixture
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    {φ : A →+ B} {Q : Finset A} (hφ : ReflectsPairSums φ (Q : Set A))
    (s : ℕ) {I : Type*} [Fintype I] (p : ℝ)
    (c : I → ℂ) (F : I → (Fin (s + 1) → Bool) → A → ℂ)
    (hF : ∀ i ω x, x ∈ Q → ‖F i ω x‖ ≤ 1)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp p)
    (z : ℂ) (hz : Real.exp (-p) ≤ z.re)
    (herr : ‖z - ∑ i, c i * normalizedSupportedCubeSum (s + 1) Q (F i)‖ ≤ Real.exp (-p) / 2)
    (ω : Fin (s + 1) → Bool) :
    ∃ i, Real.exp (-(2 * p + 2)) ≤ finiteSupportGowersNorm (s + 1) Q (F i ω) := by
  have hlarge : Real.exp (-p) / 2 ≤
      ‖∑ i, c i * normalizedSupportedCubeSum (s + 1) Q (F i)‖ := by
    have h := norm_sub_norm_le z (∑ i, c i * normalizedSupportedCubeSum (s + 1) Q (F i))
    have hreal := Complex.re_le_norm z
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term c
    (fun i => normalizedSupportedCubeSum (s + 1) Q (F i))
    (half_pos (Real.exp_pos _)) (Real.exp_pos p) hc hlarge
  have he : Real.exp (-(2 * p)) / 2 = (Real.exp (-p) / 2) / Real.exp p := by
    rw [div_right_comm, ← Real.exp_sub]
    congr 2
    ring
  have hsmall : Real.exp (-(2 * p + 2)) ≤ Real.exp (-(2 * p)) / 2 :=
    (Real.exp_le_exp.mpr (by linarith : -(2 * p + 2) ≤ -(2 * p) - 1)).trans
      (exp_sub_one_le_half_exp (-(2 * p)))
  rw [he] at hsmall
  exact ⟨i, (hsmall.trans hi).trans (normalizedSupportedCubeSum_le_vertex hφ s (F i) (hF i) ω)⟩

theorem exists_site_twist_of_degree_zero_cube_mixture
    {X : Type*} [Fintype X] [DecidableEq X] (N : X → ℕ) [∀ x, NeZero (N x)]
    {I : Type*} [Fintype I] (p : ℝ) (f : (X → ℤ) → ℂ) (c : I → ℂ)
    (twist : I → Finset (Fin 1) → (X → ℤ) → ℂ)
    (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (ht : ∀ i ω x, x ∈ integerBox N → ‖twist i ω x‖ ≤ 1)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp p) (z : ℂ) (hz : Real.exp (-p) ≤ z.re)
    (herr : ‖z - ∑ i, c i *
      (𝔼 cube : SupportedCube 1 (integerBox N : Set (X → ℤ)),
        let u := (BooleanCubeKernel.physicalCubeParametersEquiv X 1).symm cube.val
        ∏ ω, conjugationPower ω.card (f (BooleanCubeKernel.physicalCubeVertexValue u ω)) *
          twist i ω (BooleanCubeKernel.physicalCubeVertexValue u ω))‖ ≤ Real.exp (-p) / 2) :
    ∃ i, Real.exp (-(2 * p + 2)) ≤ ‖𝔼 x ∈ integerBox N, f x * twist i ∅ x‖ := by
  let F : I → (Fin 1 → Bool) → (X → ℤ) → ℂ := fun i ω x =>
    f x * conjugationPower (booleanWeight ω)
      (twist i (BooleanCubeKernel.vertexFinsetEquiv 1 ω) x)
  have hF : ∀ i ω x, x ∈ integerBox N → ‖F i ω x‖ ≤ 1 := by
    intro i ω x hx
    dsimp only [F]
    rw [norm_mul, conjugationPower_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf x hx)).trans (ht i _ x hx)
  simp_rw [BooleanCubeKernel.physical_twisted_cube_mean] at herr
  obtain ⟨i, hi⟩ := exists_large_vertex_of_cube_mixture (boxReduction_reflectsPairSums N)
    0 p c F hF hc z hz herr (fun _ => false)
  rw [finiteSupportGowersNorm_degree_one_of_embedding
    (boxReduction_reflectsPairSums N) (integerBox_nonempty N)] at hi
  refine ⟨i, ?_⟩
  simpa only [F, booleanWeight, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
    conjugationPower, RingHom.id_apply, BooleanCubeKernel.vertexFinsetEquiv,
    Equiv.coe_fn_mk, Finset.filter_false] using hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CubeMixtureAllDegrees
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem exists_native_partner_of_physical_cube_mixture_all_degrees (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {n : ℕ} (N : Fin n → ℕ) [∀ i, NeZero (N i)]
      {I : Type*} [Fintype I] (p : ℝ), 0 ≤ p → (n : ℝ) ≤ p →
      ∀ (f : (Fin n → ℤ) → ℂ) (c : I → ℂ)
        (twist : I → Finset (Fin (s + 1)) → (Fin n → ℤ) → ℂ),
      (∀ x ∈ integerBox N, ‖f x‖ ≤ 1) →
      (∀ i ω x, x ∈ integerBox N → ‖twist i ω x‖ ≤ 1) →
      (∑ i, ‖c i‖) ≤ Real.exp p →
      ∀ z : ℂ, Real.exp (-p) ≤ z.re →
      ‖z - ∑ i, c i * (𝔼 cube : SupportedCube (s + 1) (integerBox N : Set ((Fin n) → ℤ)),
        let u := (physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val
        ∏ ω, conjugationPower ω.card (f (physicalCubeVertexValue u ω)) *
          twist i ω (physicalCubeVertexValue u ω))‖ ≤ Real.exp (-p) / 2 →
      ∃ (i : I) (V : NativeSampleCorrelation (fun _ : Fin n => 1) s ((p + 2) ^ C)
        (integerBox N) id (fun x => f x * twist i ∅ x)),
        V.test.normBound ≤ 1 ∧
        Real.exp (-((p + 2) ^ C)) ≤
          ‖𝔼 x ∈ integerBox N, f x * star (star (twist i ∅ x) * V.test.eval x)‖ := by
  by_cases hs : s = 0
  · subst s
    refine ⟨2, le_rfl, ?_⟩
    intro n N _ I _ p hp hn f c twist hf ht hc z hz herr
    obtain ⟨i, hi⟩ := exists_site_twist_of_degree_zero_cube_mixture (X := Fin n)
      (I := I) N p f c twist hf ht hc z hz herr
    have hcost : 2 * p + 2 ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
    have hlow : 2 ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
    let V : NativeSampleCorrelation (fun _ : Fin n => 1) 0 ((p + 2) ^ 2)
        (integerBox N) id (fun x => f x * twist i ∅ x) :=
      NativeSampleCorrelation.ofMean hlow ((Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hi)
    refine ⟨i, V, ?_, ?_⟩
    · simp only [V, NativeSampleCorrelation.ofMean, RationalFilteredNilmanifold.Niltest.const,
        nnnorm_one, le_refl]
    · simpa only [star_mul, star_star, id_eq, mul_assoc, mul_left_comm, mul_comm] using V.correlation
  · exact exists_native_partner_of_physical_cube_mixture s (Nat.one_le_iff_ne_zero.mpr hs)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedCenteredConditionalPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped Classical

variable {m : ℕ} {X : Type*} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable (c : ∀ j, U j) (a : X → ℤ)

noncomputable def allocatedCenteredConditionalPolynomial (j : Fin m) :
    VectorPolynomial X ℝ (J j → ℝ) :=
  translate (fun i => (a i : ℝ)) (subtractConstant (c j).val (poly j))

omit [∀ j, Fintype (J j)] in
include hmem in
theorem allocatedCenteredConditionalPolynomial_mem (j : Fin m) (e : X →₀ ℕ) :
    coefficients (allocatedCenteredConditionalPolynomial U poly c a j) e ∈ U j :=
  coefficients_translate_mem (U j) _ _
    (coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)) e

omit [∀ j, Fintype (J j)] in
theorem allocatedCenteredConditionalPolynomial_degree
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) (j : Fin m) :
    DegreeLE (1 : X → ℕ) (j.val + 1) (allocatedCenteredConditionalPolynomial U poly c a j) :=
  degreeLE_translate _ (fun _ => by norm_num) _ _ ((hp j).subtractConstant _)

theorem allocatedCenteredConditionalPolynomial_rank
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (H : X → ℝ) (Rrank : ℝ) (j : Fin m) :
    HasLayerSamplingRank (j.val + 1) H Rrank (U j)
      (allocatedCenteredConditionalPolynomial U poly c a j) ↔
      HasLayerSamplingRank (j.val + 1) H Rrank (U j) (poly j) := by
  unfold allocatedCenteredConditionalPolynomial
  rw [hasLayerSamplingRank_translate_iff _ _ _ _ _ _ ((hp j).subtractConstant _),
    hasLayerSamplingRank_subtractConstant_iff (by omega)]

variable {G : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ x, Fintype (B x)]
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

omit [Fintype X] in
theorem allocatedCenteredConditionalPolynomial_density
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedCoefficientDensity B U b hb o hR hσ S
      (affineSampleCoefficientTorus U (allocatedCenteredConditionalPolynomial U poly c a)
        (allocatedCenteredConditionalPolynomial_mem U poly hmem c a)
        (fun k x => (z (k,x) : ℝ))) =
      allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center a z := by
  exact congrFun (congrFun
    (allocatedJointBaseDensity_subtractConstant_centered B U b hb o hR hσ S poly hmem center c hc) a) z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCenteredJointProductivity
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

attribute [local irreducible] selectedJointFiniteLaw selectedJointReference selectedResidueFiniteLaw

theorem selectedJointFiniteLaw_integral_productivity
    {C B K I R Y : Type*} [MeasurableSpace C] [Fintype K] [Fintype I] [Fintype R]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (μ : Measure C) [IsProbabilityMeasure μ]
    (D : C → B → (K × I → ℤ) → ℝ)
    (hDm : ∀ a z, Measurable (fun c => D c a z))
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus T W (D c))
    (sites : FiniteProbabilityWeights R)
    (image : B → (K × I → ℤ) → R → Y) (test : Y → ℝ)
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hmarginal : ∀ r,
      let F := fun c => (selectedJointFiniteLaw A hA modulus T W hW hZ (D c)
        (hD0 c) (hD c)).complexMean (fun z => (test (image z.1.val z.2.val r) : ℂ))
      Integrable F μ ∧ ‖(∫ c, F c ∂μ) - (parent : ℂ)‖ ≤ η)
    (hcollision : ∀ c,
      (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).mean
        (fun z => noninjectivityIndicator (image z.1.val z.2.val)) ≤ σ / 16) :
    σ / 4 ≤ ∫ c,
      (selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)).mass
        (Finset.univ.filter (fun z => Function.Injective (image z.1.val z.2.val) ∧
          σ / 2 ≤ sites.mean (fun r => test (image z.1.val z.2.val r)))) ∂μ := by
  let law := fun c => selectedJointFiniteLaw A hA modulus T W hW hZ (D c) (hD0 c) (hD c)
  let sampledImage := fun (z : A × rectangularWeightIndices 0 W 1) r => image z.1.val z.2.val r
  have hi (f : B → (K × I → ℤ) → ℝ) (hf : ∀ a z, |f a z| ≤ 1) :
      Integrable (fun c => (law c).mean (fun z => f z.1.val z.2.val)) μ :=
    selectedJointFiniteLaw_realTest_integrable A hA modulus T W hW hZ μ D hDm hD0 hD f hf
  have hiBad : Integrable (fun c => (law c).mean
      (fun z => noninjectivityIndicator (sampledImage z))) μ := by
    apply hi (fun a z => noninjectivityIndicator (image a z))
    intro a z
    simp only [noninjectivityIndicator]
    split_ifs <;> norm_num
  have hiProd : Integrable (fun c => (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (sampledImage z) ∧ σ / 2 ≤
        sites.mean (fun r => test (sampledImage z r))))) μ := by
    simp only [← FiniteProbabilityWeights.mean_indicator, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply hi (fun a z => if Function.Injective (image a z) ∧
      σ / 2 ≤ sites.mean (fun r => test (image a z r)) then 1 else 0)
    intro a z
    split_ifs <;> norm_num
  have hbadmean : (∫ c, (law c).mean
      (fun z => noninjectivityIndicator (sampledImage z)) ∂μ) ≤ σ / 16 := by
    have h := integral_mono hiBad (integrable_const (σ / 16)) hcollision
    simpa only [integral_const, probReal_univ, one_smul] using h
  exact integral_productive_injective_mass_of_complex_marginals μ law sites sampledImage test
    hσ hη hparent htest (fun r => (hmarginal r).1) (fun r => (hmarginal r).2)
    hiBad hiProd hbadmean

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G X Sites : Type*} [Fintype G] [Fintype X] [Fintype Sites] [Nonempty Sites]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j e, coefficients (poly j) e ∈ U j)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]

theorem allocatedCenteredJoint_productivity
    (bases : Finset (X → ℤ)) (hbases : bases.Nonempty) (stride : X → ℕ)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (widths : Option (LayerSamplerVariables G I n B) × X → ℝ)
    (hwidths : ∀ z, 0 < widths z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells widths z)
    (hD : ∀ center, 0 < selectedJointDensityMass bases stride cells widths
      (allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem center))
    (site : Sites → LayerSamplerVariables G I n B → ℤ)
    (test : (X → ℤ) → ℝ) {gain error parent : ℝ}
    (hgain : 0 < gain) (herror : error ≤ gain / 8) (hparent : gain ≤ parent)
    (htest : ∀ y, test y ≤ 1) :
    let density := allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem
    let law := fun center => selectedJointFiniteLaw bases hbases stride cells widths hwidths hmass
      (density center)
      (allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem center) (hD center)
    (∀ q, Integrable (fun center => (law center).complexMean
      (fun z => (test (jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) : ℂ))) μ ∧
      ‖(∫ center, (law center).complexMean
        (fun z => (test (jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) : ℂ)) ∂μ) -
          (parent : ℂ)‖ ≤ error) →
    (∀ center, (law center).mean
      (fun z => noninjectivityIndicator (fun q => jointIntegerPhysicalSite (site q)
        (z.1.val,z.2.val))) ≤ gain / 16) →
    let productive := Finset.univ.filter (fun z : bases × rectangularWeightIndices 0 widths 1 =>
      Function.Injective (fun q => jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)) ∧
        gain / 2 ≤ 𝔼 q : Sites, test (jointIntegerPhysicalSite (site q) (z.1.val,z.2.val)))
    let joint := centeredFiniteProbabilityMeasure μ law
    IsProbabilityMeasure joint ∧
      MeasurableSet {z : CoefficientTorus (K := LayerSamplerVariables G I n B) U ×
        (bases × rectangularWeightIndices 0 widths 1) | z.2 ∈ productive} ∧
      gain / 4 ≤ joint.real {z | z.2 ∈ productive} ∧
      (∀ᵐ z ∂joint, ∃ c : ∀ j, U j,
        coefficientConstantCenter U z.1 =
          -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
            (constantCoefficientArray U (fun s => c s.1))) ∧
        allocatedAffineDensity B U b hb o hR hσ S poly hmem c
          (fun k v => (jointIntegerFrame (z.2.1.val,z.2.2.val) k v : ℝ)) ≠ 0) := by
  intro density law hmarginal hcollision productive joint
  have hDm (a : X → ℤ) z : Measurable (fun center => density center a z) :=
    allocatedCenteredJointDensity_measurable_center B U b hb o hR hσ S poly hmem a z
  have hD0 := allocatedCenteredJointDensity_nonneg B U b hb o hR hσ S poly hmem
  have hp := selectedJointFiniteLaw_integral_productivity bases hbases stride cells widths
    hwidths hmass μ density hDm hD0 hD (FiniteProbabilityWeights.uniform Sites)
    (fun a z q => jointIntegerPhysicalSite (site q) (a,z)) test
    hgain herror hparent htest hmarginal hcollision
  have hp' : gain / 4 ≤ ∫ center, (law center).mass productive ∂μ := by
    simpa only [FiniteProbabilityWeights.uniform_mean] using hp
  have hweight z : Measurable (fun center => (law center).weight z) :=
    selectedJointFiniteLaw_weight_measurable bases hbases stride cells widths hwidths hmass
      density hDm hD0 hD z
  apply centeredFiniteProbabilityMeasure_productive_family μ law hweight productive _ _ hp'
  intro center z hz
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
  refine ⟨c, hc, ?_⟩
  have hd := (selectedJointFiniteLaw_support bases hbases stride cells widths hwidths hmass
    (density center) (hD0 center) (hD center) z hz).2
  change 0 < allocatedCenteredJointDensity B U b hb o hR hσ S poly hmem
    center z.1.val z.2.val at hd
  rw [allocatedCenteredJointDensity_eq_affine B U b hb o hR hσ S poly hmem center c hc] at hd
  exact hd.ne'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReconstructedCubeNativePartner
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical
attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem native_partner_of_physical_cube_norm {s n : ℕ} (N : Fin n → ℕ)
    [∀ i, NeZero (N i)] (p : ℝ) (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p)
    (f : (Fin n → ℤ) → ℂ) (twist : Finset (Fin (s + 1)) → (Fin n → ℤ) → ℂ)
    (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (ht : ∀ site x, x ∈ integerBox N → ‖twist site x‖ ≤ 1)
    (hsource : Real.exp (-p) ≤ ‖𝔼 cube : SupportedCube (s + 1) (integerBox N : Set (Fin n → ℤ)),
      let u := (physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val
      ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        twist site (physicalCubeVertexValue u site)‖) :
    ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s
      ((p + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))
      (integerBox N) id (fun x => f x * twist ∅ x),
      V.test.normBound ≤ 1 ∧
      Real.exp (-((p + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))) ≤
        ‖𝔼 x ∈ integerBox N, f x * star (star (twist ∅ x) * V.test.eval x)‖ := by
  let z : ℂ := 𝔼 cube : SupportedCube (s + 1) (integerBox N : Set (Fin n → ℤ)),
    let u := (physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val
    ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
      twist site (physicalCubeVertexValue u site)
  obtain ⟨c, hc, hcz⟩ := Complex.exists_norm_eq_mul_self z
  have hmass : (∑ _ : Unit, ‖c‖) ≤ Real.exp p := by
    simpa only [Finset.univ_unique, Finset.sum_singleton, hc] using Real.one_le_exp hp
  have hpositive : Real.exp (-p) ≤ (c * z).re := by
    rw [← hcz, Complex.ofReal_re]
    exact hsource
  have he : ‖c * z - ∑ _ : Unit, c * z‖ ≤ Real.exp (-p) / 2 := by
    simp only [Finset.univ_unique, Finset.sum_singleton, sub_self, norm_zero]
    positivity
  obtain ⟨i, V, hV, hcorr⟩ :=
    (Classical.choose_spec (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s)).2
      N p hp hn f (fun _ : Unit => c) (fun _ => twist) hf (fun _ => ht) hmass (c * z) hpositive he
  exact ⟨V, hV, hcorr⟩

end Erdos3

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical
attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

theorem native_partner_of_reconstructed_cube_norm {s n : ℕ} {K : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix (Fin (s + 1)) K ℤ) (base : Fin n → ℤ)
    (residue : Option K × Fin n → ℤ) (stride N : Fin n → ℕ)
    [∀ i, NeZero (N i)] (hstride : ∀ i, 0 < stride i)
    (H : Fin n → ℝ) (radius : ℝ)
    (f : (Fin n → ℤ) → ℂ) (twist : Finset (Fin (s + 1)) → (Fin n → ℤ) → ℂ)
    (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (ht : ∀ site x, x ∈ integerBox N → ‖twist site x‖ ≤ 1)
    (hbox : ∀ u, (∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        twist site (physicalCubeVertexValue u site)) ≠ 0 →
      ∀ site, physicalCubeVertexValue u site ∈ integerBox N)
    (hresidue : ∀ u, (∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        twist site (physicalCubeVertexValue u site)) ≠ 0 →
      u ∈ Set.range (physicalResidueReconstruction root D base residue stride))
    {p q volume : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : (n : ℝ) ≤ p + q)
    (hvolume : 0 < volume) (hratio : (integerBoxCubeCount N (s + 1) : ℝ) / volume ≤ Real.exp q)
    (hsource : Real.exp (-p) ≤ ‖(∑ v ∈ spatialWindow H radius,
      let u := physicalResidueReconstruction root D base residue stride v
      ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        twist site (physicalCubeVertexValue u site)) / (volume : ℂ)‖) :
    let mask := physicalResidueWindowSiteMask root D base residue stride H radius
    ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s
      ((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))
      (integerBox N) id (fun x => f x * (mask ∅ x * twist ∅ x)),
      V.test.normBound ≤ 1 ∧
      Real.exp (-((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))) ≤
        ‖𝔼 x ∈ integerBox N, f x * star (star (mask ∅ x * twist ∅ x) * V.test.eval x)‖ := by
  intro mask
  have hb := physicalResidueWindow_norm_le_cube_mean root base residue stride H radius D N hstride
    (fun site u => conjugationPower site.card (f u) * twist site u) hbox hresidue hvolume hratio
  let z : ℂ := 𝔼 cube : SupportedCube (s + 1) (integerBox N : Set (Fin n → ℤ)),
    let u := (physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val
    ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
      (mask site (physicalCubeVertexValue u site) * twist site (physicalCubeVertexValue u site))
  have hz : Real.exp (-p) ≤ Real.exp q * ‖z‖ := by
    simpa only [z, mask, mul_assoc, mul_left_comm, mul_comm] using hsource.trans hb
  have hnorm : Real.exp (-(p + q)) ≤ ‖z‖ := by
    have he : Real.exp (-(p + q)) = Real.exp (-p) / Real.exp q := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [he]
    exact (div_le_iff₀ (Real.exp_pos q)).mpr (by simpa only [mul_comm] using hz)
  apply native_partner_of_physical_cube_norm N (p + q) (add_nonneg hp hq) hn f
    (fun site u => mask site u * twist site u) hf ?_ hnorm
  intro site u hu
  rw [norm_mul]
  exact (mul_le_mul (physicalResidueWindowSiteMask_bound root D base residue stride H radius site u)
    (ht site u hu) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialSiteNativePartner
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators Classical

variable {K X : Type*} [Fintype K] [Fintype X] [DecidableEq X] {dim : ℕ}
variable (root : K → ℤ) (D : Matrix (Fin dim) K ℤ) (base : X → ℤ)
variable (residue : Option K × X → ℤ) (q N : X → ℕ) (H : X → ℝ) (radius mesh : ℝ)
variable {modulus : ℕ} (t : X → SpatialSiteLabel (Fin dim) modulus radius mesh)
variable (input : (X → ℤ) → ℂ) (analytic : Finset (Fin dim) → (X → ℤ) → ℂ)
local notation "spatial" => physicalResidueSpatialSiteFactor root D base residue q radius mesh H t

theorem physicalSpatialProduct_support
    (hinput : ∀ u, u ∉ integerBox N → input u = 0)
    (u : X → (Unit ⊕ Fin dim) → ℤ)
    (hproduct : (∏ site, conjugationPower site.card (input (physicalCubeVertexValue u site)) *
      (spatial site (physicalCubeVertexValue u site) * analytic site (physicalCubeVertexValue u site))) ≠ 0) :
    (∀ site, physicalCubeVertexValue u site ∈ integerBox N) ∧
      u ∈ Set.range (physicalResidueReconstruction root D base residue q) := by
  have hsite (site : Finset (Fin dim)) := (Finset.prod_ne_zero_iff.mp hproduct) site (Finset.mem_univ site)
  constructor
  · intro site
    by_contra hnot
    apply hsite site
    simp only [hinput _ hnot, map_zero, zero_mul]
  · apply physicalResidueSpatialSiteFactor_prod_nonzero_mem_range root D base residue q radius mesh H t u
    apply Finset.prod_ne_zero_iff.mpr
    intro site _
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hsite site)).2).1

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical
attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff

variable {s n : ℕ} {K : Type*} [Fintype K]
variable (root : K → ℤ) (D : Matrix (Fin (s + 1)) K ℤ) (base : Fin n → ℤ)
variable (residue : Option K × Fin n → ℤ) (stride N : Fin n → ℕ)
variable [∀ i, NeZero (N i)] (H : Fin n → ℝ) (radius mesh : ℝ)
variable {modulus : ℕ} (t : Fin n → SpatialSiteLabel (Fin (s + 1)) modulus radius mesh)
variable (f : (Fin n → ℤ) → ℂ) (analytic : Finset (Fin (s + 1)) → (Fin n → ℤ) → ℂ)
local notation "spatial" => physicalResidueSpatialSiteFactor root D base residue stride radius mesh H t
local notation "twist" => (fun site u => spatial site u * analytic site u)
local notation "mask" => physicalResidueWindowSiteMask root D base residue stride H radius

theorem native_partner_of_spatial_site_source
    (hstride : ∀ i, 0 < stride i) (hmesh : 0 < mesh)
    (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (hzero : ∀ x, x ∉ integerBox N → f x = 0)
    (ha : ∀ site x, x ∈ integerBox N → ‖analytic site x‖ ≤ 1)
    {p q volume : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : (n : ℝ) ≤ p + q)
    (hvolume : 0 < volume) (hratio : (integerBoxCubeCount N (s + 1) : ℝ) / volume ≤ Real.exp q)
    (hsource : Real.exp (-p) ≤ ‖(∑ v ∈ spatialWindow H radius,
      let u := physicalResidueReconstruction root D base residue stride v
      ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        (spatial site (physicalCubeVertexValue u site) * analytic site (physicalCubeVertexValue u site))) /
          (volume : ℂ)‖) :
    ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s
      ((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))
      (integerBox N) id (fun x => f x * (mask ∅ x * (spatial ∅ x * analytic ∅ x))),
      V.test.normBound ≤ 1 ∧
      Real.exp (-((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))) ≤
        ‖𝔼 x ∈ integerBox N, f x * star (star (mask ∅ x * (spatial ∅ x * analytic ∅ x)) * V.test.eval x)‖ := by
  have ht : ∀ site x, x ∈ integerBox N → ‖twist site x‖ ≤ 1 := by
    intro site x hx
    rw [norm_mul]
    exact (mul_le_mul (physicalResidueSpatialSiteFactor_bound root D base residue stride radius hmesh H t site x)
      (ha site x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsupport := physicalSpatialProduct_support root D base residue stride N H radius mesh t f analytic hzero
  exact native_partner_of_reconstructed_cube_norm root D base residue stride N hstride H radius f twist hf ht
    (fun u hu => (hsupport u hu).1) (fun u hu => (hsupport u hu).2) hp hq hn hvolume hratio hsource

theorem native_partner_of_supported_spatial_site_source
    (hstride : ∀ i, 0 < stride i) (hmesh : 0 < mesh)
    (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (hzero : ∀ x, x ∉ integerBox N → f x = 0)
    (ha : ∀ site x, x ∈ integerBox N → ‖analytic site x‖ ≤ 1)
    (hwindow : ∀ v, v ∉ spatialWindow H radius →
      (∏ site, spatial site (physicalCubeVertexValue
        (physicalResidueReconstruction root D base residue stride v) site)) = 0)
    {p q volume : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : (n : ℝ) ≤ p + q)
    (hvolume : 0 < volume) (hratio : (integerBoxCubeCount N (s + 1) : ℝ) / volume ≤ Real.exp q)
    (hsource : Real.exp (-p) ≤ ‖(∑ v ∈ spatialWindow H radius,
      let u := physicalResidueReconstruction root D base residue stride v
      ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
        (spatial site (physicalCubeVertexValue u site) * analytic site (physicalCubeVertexValue u site))) /
          (volume : ℂ)‖) :
    ∃ V : NativeSampleCorrelation (fun _ : Fin n => 1) s
      ((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))
      (integerBox N) id (fun x => f x * (spatial ∅ x * analytic ∅ x)),
      V.test.normBound ≤ 1 ∧
      Real.exp (-((p + q + 2) ^ Classical.choose (exists_native_partner_of_physical_cube_mixture_all_degrees.{0} s))) ≤
        ‖𝔼 x ∈ integerBox N, f x * star (star (spatial ∅ x * analytic ∅ x) * V.test.eval x)‖ := by
  let φ := fun u => ∏ site, conjugationPower site.card (f (physicalCubeVertexValue u site)) *
    (spatial site (physicalCubeVertexValue u site) * analytic site (physicalCubeVertexValue u site))
  have hsupport := physicalSpatialProduct_support root D base residue stride N H radius mesh t f analytic hzero
  have hwindow' (v) (hv : v ∉ spatialWindow H radius) :
      φ (physicalResidueReconstruction root D base residue stride v) = 0 := by
    dsimp only [φ]
    simp only [Finset.prod_mul_distrib]
    rw [hwindow v hv, zero_mul, mul_zero]
  have he := physicalResidueWindow_sum_eq_count_mul_mean root D base residue stride N hstride
    (spatialWindow H radius) φ (fun v _ hv => (hsupport _ hv).1) hwindow'
    (fun u hu => (hsupport u hu).2)
  let z : ℂ := 𝔼 cube : SupportedCube (s + 1) (integerBox N : Set (Fin n → ℤ)),
    φ ((physicalCubeParametersEquiv (Fin n) (s + 1)).symm cube.val)
  have hbound : Real.exp (-p) ≤ Real.exp q * ‖z‖ := by
    change Real.exp (-p) ≤ ‖(∑ v ∈ spatialWindow H radius,
      φ (physicalResidueReconstruction root D base residue stride v)) / (volume : ℂ)‖ at hsource
    rw [he, norm_div, norm_mul] at hsource
    have hc : 0 ≤ (integerBoxCubeCount N (s + 1) : ℝ) := Nat.cast_nonneg _
    simp only [Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hvolume.le] at hsource
    calc
      _ ≤ (integerBoxCubeCount N (s + 1) : ℝ) / volume * ‖z‖ := by
        simpa only [z, div_mul_eq_mul_div] using hsource
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
  have hnorm : Real.exp (-(p + q)) ≤ ‖z‖ := by
    have hexp : Real.exp (-(p + q)) = Real.exp (-p) / Real.exp q := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [hexp]
    exact (div_le_iff₀ (Real.exp_pos q)).mpr (by simpa only [mul_comm] using hbound)
  apply native_partner_of_physical_cube_norm N (p + q) (add_nonneg hp hq) hn f twist hf ?_ hnorm
  intro site u hu
  rw [norm_mul]
  exact (mul_le_mul (physicalResidueSpatialSiteFactor_bound root D base residue stride radius hmesh H t site u)
    (ha site u hu) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedModularCanonicalDetectorThreshold
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable abbrev allocatedDetectedZeroGain (variableCount : ℕ)
    (Pdetect : Polynomial ℕ) (p q α : ℝ) : ℝ :=
  (Real.exp (-((5 * p + 20) * variableCount + p + 2)) * (α / 2)) *
    Real.exp (-((q + sampledSupportedSlicedDetectionConstant 0 Pdetect) ^
      sampledSupportedSlicedDetectionConstant 0 Pdetect)) ^ (2 ^ (0 + 1))

noncomputable abbrev allocatedDetectedZeroKernelCutoff (G : Type) [Fintype G]
    (variableCount : ℕ) (Pdetect : Polynomial ℕ) (p q α : ℝ) : ℕ :=
  scalarKernelCutoff (Fin (0 + 1)) G 1 ⌈Real.exp (p + 1)⌉₊
    (allocatedDetectedZeroGain variableCount Pdetect p q α / 2)

theorem allocatedDetectedZeroGain_pos (count : ℕ) (Pdetect : Polynomial ℕ)
    (p q : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < allocatedDetectedZeroGain count Pdetect p q α := by
  unfold allocatedDetectedZeroGain
  positivity

theorem allocatedDetectedZeroKernelCutoff_pos (G : Type) [Fintype G]
    (count : ℕ) (Pdetect : Polynomial ℕ) (p q : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < allocatedDetectedZeroKernelCutoff G count Pdetect p q α :=
  (scalarKernelCutoff_bounds (Fin (0 + 1)) G (by decide)
    (Nat.ceil_pos.mpr (Real.exp_pos _))
    (half_pos (allocatedDetectedZeroGain_pos count Pdetect p q hα))).1

theorem allocatedDetectedZeroGain_lower (count : ℕ) (Pdetect : Polynomial ℕ)
    {p q a α pGain : ℝ} (hα : Real.exp (-a) ≤ α)
    (hlog : slicedDetectionGainLog 0 (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      count p q a ≤ pGain) :
    Real.exp (-pGain) / 2 ≤ allocatedDetectedZeroGain count Pdetect p q α / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Real.exp_le_exp.mpr (neg_le_neg hlog)).trans
    (slicedDetectionGain_lower 0 (sampledSupportedSlicedDetectionConstant 0 Pdetect) count hα)

theorem exists_allocatedDetectedZero_parameter_budget (Pdetect : Polynomial ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {D p q a α : ℝ} {count : ℕ} (G : Type) [Fintype G],
      0 ≤ D → 0 ≤ p → 0 ≤ q → 0 ≤ a →
      (count : ℝ) ≤ D → (Fintype.card G : ℝ) ≤ D → Real.exp (-a) ≤ α →
      let budget := (D + p + q + a + A) ^ A
      0 ≤ budget ∧ 0 < allocatedDetectedZeroGain count Pdetect p q α ∧
      Real.exp (-budget) / 2 ≤ allocatedDetectedZeroGain count Pdetect p q α / 2 ∧
      0 < allocatedDetectedZeroKernelCutoff G count Pdetect p q α ∧
      (allocatedDetectedZeroKernelCutoff G count Pdetect p q α : ℝ) ≤ Real.exp budget := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_slicedDetection_uniform_budget 0 (sampledSupportedSlicedDetectionConstant 0 Pdetect)
  refine ⟨A, hA, ?_⟩
  intro D p q a α count G _ hD hp hq ha hcount hG hα budget
  obtain ⟨hgainLog, hkernelLog⟩ := hbound G hD hp hq ha hcount hG
  have hαpos : 0 < α := (Real.exp_pos _).trans_le hα
  refine ⟨by dsimp only [budget]; positivity,
    allocatedDetectedZeroGain_pos count Pdetect p q hαpos,
    allocatedDetectedZeroGain_lower count Pdetect hα hgainLog,
    allocatedDetectedZeroKernelCutoff_pos G count Pdetect p q hαpos, ?_⟩
  exact (slicedDetection_kernel_cutoff_bound 0
    (sampledSupportedSlicedDetectionConstant 0 Pdetect) count G hp hq ha hα).trans
      (Real.exp_le_exp.mpr hkernelLog)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedModularCanonicalDetectorThreshold_parameters
    {u pModel K Ctail : ℝ} (count : ℕ)
    (hu : 0 ≤ u) (hpModel : 0 ≤ pModel) (hK : 0 ≤ K) (hCtail : 0 ≤ Ctail)
    (hKcap : K ≤ Real.exp pModel) (hCtailCap : Ctail ≤ Real.exp pModel)
    (hcount : (count : ℝ) ≤ Real.exp pModel) :
    let pDetect := allocatedModelTestLog u pModel
    let α := allocatedModelUnitThreshold u pModel K Ctail
    let aDetect := 2 * u + 4 * pModel + 7
    0 ≤ pDetect ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ aDetect ∧ Real.exp (-aDetect) ≤ α ∧
      count * Real.exp (-pDetect) ≤ α / 8 ∧ Real.exp (-pDetect) ≤ α / 4 := by
  obtain ⟨hα, hαone, hαlower⟩ :=
    allocatedModelUnitThreshold_bounds hu hpModel hK hCtail hKcap hCtailCap
  obtain ⟨hpDetect, hmesh, herror⟩ :=
    allocatedModelTestLog_detection hu hpModel hK hCtail hKcap hCtailCap hcount
  exact ⟨hpDetect, hα, hαone, by positivity, hαlower, hmesh, herror⟩

theorem preparedModularCanonicalDetectorThreshold_gain_kernel
    (G : Type) [Fintype G] (Pdetect : Polynomial ℕ) (count : ℕ)
    {u pModel K Ctail : ℝ}
    (hu : 0 ≤ u) (hpModel : 0 ≤ pModel) (hK : 0 ≤ K) (hCtail : 0 ≤ Ctail)
    (hKcap : K ≤ Real.exp pModel) (hCtailCap : Ctail ≤ Real.exp pModel) :
    let pDetect := allocatedModelTestLog u pModel
    let α := allocatedModelUnitThreshold u pModel K Ctail
    let aDetect := 2 * u + 4 * pModel + 7
    let gainLog := slicedDetectionGainLog 0 (sampledSupportedSlicedDetectionConstant 0 Pdetect)
      count pDetect pDetect aDetect
    let Pk := scalarKernelLogarithmicBudget (Fin (0 + 1)) G (gainLog + pDetect + 4)
    0 < allocatedDetectedZeroGain count Pdetect pDetect pDetect α ∧
      Real.exp (-gainLog) / 2 ≤ allocatedDetectedZeroGain count Pdetect pDetect pDetect α / 2 ∧
      0 < allocatedDetectedZeroKernelCutoff G count Pdetect pDetect pDetect α ∧
      (allocatedDetectedZeroKernelCutoff G count Pdetect pDetect pDetect α : ℝ) ≤ Real.exp Pk := by
  intro pDetect α aDetect gainLog Pk
  obtain ⟨hα, _, hαlower⟩ :=
    allocatedModelUnitThreshold_bounds hu hpModel hK hCtail hKcap hCtailCap
  have hpDetect : 0 ≤ pDetect := by
    dsimp only [pDetect, allocatedModelTestLog]
    positivity
  have haDetect : 0 ≤ aDetect := by dsimp only [aDetect]; positivity
  refine ⟨allocatedDetectedZeroGain_pos count Pdetect pDetect pDetect hα,
    allocatedDetectedZeroGain_lower count Pdetect hαlower le_rfl,
    allocatedDetectedZeroKernelCutoff_pos G count Pdetect pDetect pDetect hα, ?_⟩
  exact slicedDetection_kernel_cutoff_bound 0 (sampledSupportedSlicedDetectionConstant 0 Pdetect)
    count G hpDetect hpDetect haDetect hαlower

theorem preparedModularCanonicalDetectorThreshold_dense
    {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → ℕ} {A : Finset (I → ℤ)} {P pSlice u : ℝ}
    (hP : 0 ≤ P) (hpSlice : 0 ≤ pSlice) (hu : 0 ≤ u)
    (hdense : IsDenseCommonStrideBox N pSlice A) :
    IsDenseCommonStrideBox N
      (allocatedModelTestLog u (allocatedEarlyModelLog P pSlice (Fintype.card I))) A := by
  apply hdense.mono_parameter
  have hcap : 0 ≤ earlyFiberCapLog P := earlyFiberCapLog_nonneg hP
  have hcount : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  dsimp only [allocatedModelTestLog, allocatedEarlyModelLog]
  nlinarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCenteredNarrowAmplitudeNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_narrow_amplitude_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let pa := fun (base : X → ℤ) j => translate (fun d => (base d : ℝ)) (p j)
    let hma := fun (base : X → ℤ) j => coefficients_translate_mem (U j) (fun d => (base d : ℝ)) (p j) (hm j)
    let density := fun base z => allocatedCoefficientDensity B U basis hb o hR hσ S
      (affineSampleCoefficientTorus U (pa base) (hma base) (fun k d => (z (k, d) : ℝ)))
    ∃ (hwidths : ∀ z, 0 < widths z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
      (∀ (base : X → ℤ) (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
        (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
          (Lip : ℝ) ≤ Real.exp P →
        ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
          ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
            (amplitude (fun t => (z t : ℝ) / widths t) * (density base z : ℂ))) -
          ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
            ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
              amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
          3 * positiveProjectionAccuracy P) ∧
      ∀ base, |selectedResidueDensityMass stride T widths (density base) - 1| ≤
          3 * positiveProjectionAccuracy P ∧
        ∃ (hD0 : ∀ z, 0 ≤ density base z)
          (hD : 0 < selectedResidueDensityMass stride T widths (density base)),
          ∀ (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
            (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
              (Lip : ℝ) ≤ Real.exp P →
            ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
              ((selectedResidueDensityPMF stride T widths hwidths hZ
                (density base) hD0 hD z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)) -
              ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
                ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
              6 * positiveProjectionAccuracy P := by
  obtain ⟨A₀, _, hmass⟩ := exists_affine_coefficient_amplitude_density_test m
  obtain ⟨b, _, hbnd⟩ := exists_positiveComparisonDataBudget_bound m 0
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C b) ^ b + 8 * Polynomial.X + 128 + Polynomial.C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths pa hma density
  have h2P : 0 ≤ 2 * P := mul_nonneg (by norm_num) hP
  have hP2P : P ≤ 2 * P := by linarith
  have hτξ : 0 < ξ * τ := mul_pos hξ hτ
  have hτξP : (ξ * τ)⁻¹ ≤ Real.exp (2 * P) := by
    rw [mul_inv_rev]
    calc
      τ⁻¹ * ξ⁻¹ ≤ Real.exp P * Real.exp P := by gcongr
      _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
  let Q := positiveComparisonDataBudget m 0 P + spatialSamplingBudget (2 * P)
  have hdata := positiveComparisonDataBudget_bounds m 0 hP
  have hdataQ : positiveComparisonDataBudget m 0 P ≤ Q :=
    le_add_of_nonneg_right (h2P.trans (le_spatialSamplingBudget h2P))
  have hspatialQ : spatialSamplingBudget (2 * P) ≤ Q := le_add_of_nonneg_left hdata.1
  have hPQ : P ≤ Q := hdata.2.1.trans hdataQ
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hExp := Real.exp_le_exp.mpr hPQ
  have hcut : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    have hbase : Q + (A₀ : ℝ) ≤ (P + b) ^ b + 8 * P + 128 + A₀ := by
      have h := hbnd P hP
      dsimp [Q, spatialSamplingBudget]
      linarith
    calc
      _ ≤ ((P + b) ^ b + 8 * P + 128 + A₀) ^ A₀ :=
        pow_le_pow_left₀ (add_nonneg hQ (Nat.cast_nonneg A₀)) hbase A₀
      _ ≤ _ := by simpa [Polynomial.eval₂_pow] using hbudget P hP
  obtain ⟨_, F, inst, frequency, coeff, hfreq, hcoeff, happ⟩ :=
    exists_allocated_positive_fourier_data B U basis hb o S C V hC hV 0
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hmSize hK hRP hσP hcount hI hn hJ hAP hLP hCP hVP
  let _ := inst
  have hspec := allocatedCoefficientDensity_spec B U basis hb o hR hσ S
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hN (d) : 0 < N d := by exact_mod_cast (Real.exp_pos _).trans_le (hsize d)
  have hwidths := narrowTrimmedSpatialWidths_pos (G := G)
    (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτ hξ N hN
  have hwidthLower (z : Option (LayerSamplerVariables G I n B) × X) :
      spatialWidthFraction (2 * P) (ξ * τ) * (N z.2 : ℝ) ≤ widths z :=
    (spatialWidthFraction_le_allocated_width h2P hW
      (hWP.trans (Real.exp_le_exp.mpr hP2P)) hτξ.le N z).trans
        (narrowTrimmedSpatialWidths_lower hW hτ hξ1 N hN z)
  have hη : 0 < positiveProjectionAccuracy P := Real.exp_pos _
  have hηQ : 1 / positiveProjectionAccuracy P ≤ Real.exp Q := by
    simp only [one_div, positiveProjectionAccuracy, Real.exp_neg, inv_inv]
    exact Real.exp_le_exp.mpr (hdata.2.2.1.trans hdataQ)
  have hlocal (base : X → ℤ)
      (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ)
      (hamp : ∀ x, ‖amplitude x‖ ≤ 1) {Lip : ℝ≥0}
      (hLip : LipschitzWith Lip amplitude) (hLipP : (Lip : ℝ) ≤ Real.exp P) :
      ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z,
        ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
          ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
            (amplitude (fun t => (z t : ℝ) / widths t) * (density base z : ℂ))) -
          ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
            ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
              amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
          3 * positiveProjectionAccuracy P := by
    have hpa (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (pa base j) :=
      degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
    have hranka (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (pa base j) :=
      (hasLayerSamplingRank_translate_iff _ _ _ _ _ _ (hp j)).mpr (hrank j)
    obtain ⟨hZ, hclose⟩ := hmass hQ (hX.trans hPQ) (hdim.trans hPQ) U μ
      (Real.exp_nonneg Q) le_rfl frequency
      (fun t j d hd i => (hfreq t j d hd i).trans (Real.exp_le_exp.mpr hdataQ))
      coeff (Real.exp_nonneg Q) le_rfl (hcoeff.trans (Real.exp_le_exp.mpr hdataQ))
      (pa base) hpa (hma base) stride hs (Real.exp_nonneg Q) le_rfl
      (spatialWidthFraction_pos (2 * P) hτξ) hη
      ((spatialWidthFraction_inv_le h2P hτξ hτξP).trans (Real.exp_le_exp.mpr hspatialQ)) hηQ
      (fun d => (hsP d).trans hExp) (fun d => (N d : ℝ))
      (fun d => (Real.exp_le_exp.mpr hcut).trans (hsize d)) hranka
      ((Real.exp_le_exp.mpr hcut).trans hRank) T hT widths hwidths
      hwidthLower amplitude hamp hLip (hLipP.trans hExp)
      (allocatedCoefficientDensity B U basis hb o hR hσ S) hspec.2.2.1 hspec.2.2.2.1 hη.le happ
    refine ⟨hZ, ?_⟩
    exact hclose.trans_eq (by ring)
  obtain ⟨hZ, _⟩ := hlocal 0 (fun _ => 0) (by simp) (LipschitzWith.const 0)
    (by simpa using (Real.exp_nonneg P))
  refine ⟨hwidths, hZ, ?_, ?_⟩
  · intro base amplitude hamp Lip hLip hLipP
    exact (hlocal base amplitude hamp hLip hLipP).choose_spec
  · intro base
    have hmass := selectedResidueDensityMass_bound_of_constant_test stride T widths hwidths hZ
      (density base) ((hlocal base (fun _ => 1) (by simp) (LipschitzWith.const 1)
        (by simpa using (Real.exp_nonneg P))).choose_spec)
    have hD0 : ∀ z, 0 ≤ density base z := fun _ => hspec.2.1 _
    have hD := (positiveProjectionAccuracy_normalizer hP hmass).2.2.1
    refine ⟨hmass, hD0, hD, ?_⟩
    intro amplitude hamp Lip hLip hLipP
    have htest := (hlocal base amplitude hamp hLip hLipP).choose_spec
    have hn := selectedResidueDensityPMF_error_of_bounded_test stride T widths hwidths hZ
      (density base) hD0 hD (fun z => amplitude (fun t => (z t : ℝ) / widths t))
      (fun z => hamp _) htest hmass
    exact hn.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_centered_narrow_amplitude_normalization (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G]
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
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : X → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    ∃ (hwidths : ∀ z, 0 < widths z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
      (∀ (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (base : X → ℤ) (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
        (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
          (Lip : ℝ) ≤ Real.exp P →
        ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
          ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
            (amplitude (fun t => (z t : ℝ) / widths t) * (density center base z : ℂ))) -
          ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
            ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
              amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
          3 * positiveProjectionAccuracy P) ∧
      ∀ center base, |selectedResidueDensityMass stride T widths (density center base) - 1| ≤
          3 * positiveProjectionAccuracy P ∧
        ∃ (hD0 : ∀ z, 0 ≤ density center base z)
          (hD : 0 < selectedResidueDensityMass stride T widths (density center base)),
          ∀ (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
            (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
              (Lip : ℝ) ≤ Real.exp P →
            ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
              ((selectedResidueDensityPMF stride T widths hwidths hZ
                (density center base) hD0 hD z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)) -
              ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
                ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
              6 * positiveProjectionAccuracy P := by
  obtain ⟨A, hA, hnormalization⟩ := exists_allocated_narrow_amplitude_normalization m
  refine ⟨A, hA, ?_⟩
  intro X G _ _ _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths density
  have hcenter (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    ∃ (hwidths : ∀ z, 0 < widths z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z),
      (∀ (base : X → ℤ) (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
        (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
          (Lip : ℝ) ≤ Real.exp P →
        ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
          ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
            (amplitude (fun t => (z t : ℝ) / widths t) * (density center base z : ℂ))) -
          ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
            ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
              amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
          3 * positiveProjectionAccuracy P) ∧
      ∀ base, |selectedResidueDensityMass stride T widths (density center base) - 1| ≤
          3 * positiveProjectionAccuracy P ∧
        ∃ (hD0 : ∀ z, 0 ≤ density center base z)
          (hD : 0 < selectedResidueDensityMass stride T widths (density center base)),
          ∀ (amplitude : (Option (LayerSamplerVariables G I n B) × X → ℝ) → ℂ),
            (∀ x, ‖amplitude x‖ ≤ 1) → ∀ {Lip : ℝ≥0}, LipschitzWith Lip amplitude →
              (Lip : ℝ) ≤ Real.exp P →
            ‖(∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
              ((selectedResidueDensityPMF stride T widths hwidths hZ
                (density center base) hD0 hD z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)) -
              ∑' z : Option (LayerSamplerVariables G I n B) × X → ℤ,
                ((selectedResidueSmoothPMF stride T widths hwidths hZ z).toReal : ℂ) *
                  amplitude (fun t => (z t : ℝ) / widths t)‖ ≤
              6 * positiveProjectionAccuracy P := by
    obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
    have hp' (j) : DegreeLE (1 : X → ℕ) (j.val + 1) (subtractConstant (c j).val (p j)) :=
      (hp j).subtractConstant _
    have hm' := fun j => coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)
    have hrank' (j) : HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j)
        (subtractConstant (c j).val (p j)) :=
      (hasLayerSamplingRank_subtractConstant_iff (by omega) _ _ _ _ _).mpr (hrank j)
    have h := hnormalization B U basis S hb o μ ν hR hσ hσ1 C V hC hV Cinv hCinv
      hchart hsmall hP hmSize hK hX hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP
      (fun j => subtractConstant (c j).val (p j)) hp' hm' stride hs hsP hW hWP hτ hτP hξ hξ1 hξP
      N hsize hrank' hRank T hT
    have heq := allocatedJointBaseDensity_subtractConstant_centered B U basis hb o hR hσ S p hm
      center c hc
    obtain ⟨hw, hZ, hraw, hnorm⟩ := h
    refine ⟨hw, hZ, ?_, ?_⟩
    · intro base amplitude hamp Lip hLip hLipP
      have hh := hraw base amplitude hamp hLip hLipP
      simpa only [density, ← heq, allocatedJointBaseDensity] using hh
    · intro base
      obtain ⟨hmass, _, _, _⟩ := hnorm base
      have hmass' : |selectedResidueDensityMass stride T widths (density center base) - 1| ≤
          3 * positiveProjectionAccuracy P := by
        dsimp only [density]
        rw [← heq]
        unfold allocatedJointBaseDensity
        exact hmass
      have hD0' : ∀ z, 0 ≤ density center base z := fun z =>
        allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center base z
      have hD' := (positiveProjectionAccuracy_normalizer hP hmass').2.2.1
      refine ⟨hmass', hD0', hD', ?_⟩
      intro amplitude hamp Lip hLip hLipP
      have hh := selectedResidueDensityPMF_error_of_bounded_test stride T widths hw hZ
        (density center base) hD0' hD'
        (fun z => amplitude (fun t => (z t : ℝ) / widths t)) (fun _ => hamp _)
        (ε := 3 * positiveProjectionAccuracy P)
        (by simpa only [density, ← heq, allocatedJointBaseDensity] using
          hraw base amplitude hamp hLip hLipP) hmass'
      exact hh.trans_eq (by ring)
  obtain ⟨hwidths, hZ, _, _⟩ := hcenter 0
  refine ⟨hwidths, hZ, ?_, ?_⟩
  · intro center base amplitude hamp Lip hLip hLipP
    obtain ⟨_, _, hraw, _⟩ := hcenter center
    exact hraw base amplitude hamp hLip hLipP
  · intro center base
    obtain ⟨_, _, _, hnorm⟩ := hcenter center
    exact hnorm base

end Erdos3.VectorPolynomial

end

end OAI
end

