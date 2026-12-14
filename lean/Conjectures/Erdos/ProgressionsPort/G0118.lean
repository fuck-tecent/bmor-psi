import Conjectures.Erdos.ProgressionsPort.G0112
import Conjectures.Erdos.ProgressionsPort.G0113

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.ContainedKernelPhysicalDisplacement
noncomputable section
namespace OAI

section

namespace Erdos3
open BooleanCubeKernel
open scoped BigOperators Classical NNReal
variable {G X : Type*} [Fintype G] [Fintype X]

noncomputable def fixedSpatialKernelMap (W L : ℝ) (z : Option G × X → ℝ)
    (t : G → ℝ) : (Σ _ : X, Unit ⊕ Empty) → ℝ :=
  fun a => z (none, a.1) + (L / (1 + W)) * ∑ g, z (some g, a.1) * t g

theorem fixedSpatialKernelMap_lipschitz (W L : ℝ) (z : Option G × X → ℝ)
    (hz : ∀ g x, |z (some g, x)| ≤ 1) :
    LipschitzWith ((Fintype.card G : ℝ≥0) * ‖L / (1 + W)‖₊)
      (fixedSpatialKernelMap W L z) := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro a
  change |(z (none, a.1) + _ * _) - (z (none, a.1) + _ * _)| ≤ _
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  have hsum : |(∑ g, z (some g, a.1) * t g) - ∑ g, z (some g, a.1) * u g| ≤
      (Fintype.card G : ℝ) * dist t u := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ g, |z (some g, a.1) * t g - z (some g, a.1) * u g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g : G, dist t u := by
        apply Finset.sum_le_sum
        intro g _
        rw [← mul_sub, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hz g a.1) (abs_nonneg _)).trans
          (by simpa only [one_mul, Real.dist_eq] using dist_le_pi_dist t u g)
      _ = _ := by simp
  have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (L / (1 + W)))
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, coe_nnnorm, Real.norm_eq_abs,
    mul_left_comm, mul_assoc] using h

theorem fixedSpatialKernelMap_lipschitz_one {W L : ℝ}
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1) :
    LipschitzWith 1 (fixedSpatialKernelMap W L z) := by
  apply (fixedSpatialKernelMap_lipschitz W L z hz).weaken
  change (Fintype.card G : ℝ) * ‖L / (1 + W)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hL (by linarith))]
  rw [← mul_div_assoc]
  exact (div_le_one (by linarith : 0 < 1 + W)).mpr (by linarith)

variable [DecidableEq G]

omit [Fintype X] in
theorem fixedSpatialKernelMap_integer (s : Empty ↪ G) (root : G → ℤ)
    (D : Matrix Empty G ℤ) {W L : ℝ} (hW : 0 ≤ W) (hL : L ≠ 0)
    (z : Option G × X → ℝ) :
    fixedSpatialKernelMap W L z (fun g => (root g : ℝ) / L) =
      canonicalZeroSpatialInputMap s root D W L z := by
  funext a
  rcases a with ⟨x, a⟩
  cases a with
  | inr e => exact Empty.elim e
  | inl u =>
    cases u
    rw [canonicalZeroSpatialInputMap_apply s root D W L hW]
    unfold fixedSpatialKernelMap
    simp only
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    field_simp

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical
variable {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]

noncomputable def fixedSpatialKernelBlock (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ) (second : Bool) : Matrix X X ℝ :=
  fun x i => (L / (1 + W)) * z (some (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)), x)

noncomputable def fixedSpatialKernelRest (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ) (t : T → ℝ) : X → ℝ :=
  fun x => (L / (1 + W)) * ∑ j, z (some (e.symm (Sum.inr (Sum.inr j))), x) * t j

omit [Fintype G] [Fintype X] in
theorem fixedSpatialKernelRest_measurable (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ) :
    Measurable (fixedSpatialKernelRest e W L z) := by
  unfold fixedSpatialKernelRest
  fun_prop

theorem fixedSpatialKernelMap_blocks (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ)
    (u v : X → ℝ) (t : T → ℝ) (x : X) :
    fixedSpatialKernelMap W L z ((Sum.elim u (Sum.elim v t)) ∘ e) ⟨x, Sum.inl ()⟩ =
      z (none, x) + (fixedSpatialKernelBlock e W L z false).mulVec u x +
        (fixedSpatialKernelBlock e W L z true).mulVec v x +
        fixedSpatialKernelRest e W L z t x := by
  unfold fixedSpatialKernelMap
  rw [← e.symm.sum_comp]
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  unfold fixedSpatialKernelBlock fixedSpatialKernelRest Matrix.mulVec dotProduct
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
  simp only [mul_add, Finset.mul_sum, mul_assoc]
  ring

theorem fixedSpatialKernelMap_blocks_actual (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ) (t : G → ℝ) (x : X) :
    fixedSpatialKernelMap W L z t ⟨x, Sum.inl ()⟩ =
      z (none, x) + (fixedSpatialKernelBlock e W L z false).mulVec
          (fun i => t (e.symm (Sum.inl i))) x +
        (fixedSpatialKernelBlock e W L z true).mulVec
          (fun i => t (e.symm (Sum.inr (Sum.inl i)))) x +
        fixedSpatialKernelRest e W L z (fun j => t (e.symm (Sum.inr (Sum.inr j)))) x := by
  convert fixedSpatialKernelMap_blocks e W L z
    (fun i => t (e.symm (Sum.inl i))) (fun i => t (e.symm (Sum.inr (Sum.inl i))))
    (fun j => t (e.symm (Sum.inr (Sum.inr j)))) x using 1
  congr 1
  funext g
  simp only [Function.comp_apply]
  generalize he : e g = a
  have hg := congrArg e.symm he
  simp only [Equiv.symm_apply_apply] at hg
  subst g
  rcases a with i | (i | j) <;> rfl

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

theorem rectangularWeightIndices_normalized_norm_le
    {K : Type*} [Fintype K] (V : K → ℝ) (hV : ∀ k, 0 < V k)
    {z : K → ℤ} (hz : z ∈ rectangularWeightIndices 0 V 1) :
    ‖fun k => (z k : ℝ) / V k‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hV k), div_le_one (hV k)]
  exact rectangularWeightIndices_zero_bound V hz k

theorem selectedResidueSmoothPMF_normalized_norm_le
    {K X : Type*} [Fintype K] [Fintype X]
    (modulus : X → ℕ) (cells : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ k, 0 < V k)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells V z)
    {z : K × X → ℤ} (hz : z ∈ (selectedResidueSmoothPMF modulus cells V hV hZ).support) :
    ‖fun k => (z k : ℝ) / V k‖ ≤ 1 := by
  apply rectangularWeightIndices_normalized_norm_le V hV
  by_contra hn
  have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz) (PMF.apply_ne_top _ _)
  have hzero : (selectedResidueSmoothPMF modulus cells V hV hZ z).toReal = 0 := by
    rw [selectedResidueSmoothPMF_toReal,
      selectedResidueSmoothWeight_zero_off modulus cells V hV z hn, zero_div]
  exact hpos.ne' hzero

variable {G N X : Type*} [Fintype G] [DecidableEq G]
  [Fintype N] [DecidableEq N] [Fintype X]

theorem fixedSpatialKernelMap_narrow_physical_dist
    (root : G → ℤ) (principal : N → ℤ) {W L τ ξ : ℝ}
    (hW : 0 ≤ W) (hL : L ≠ 0) (hξ : 0 < ξ)
    (hbudget : (∑ k : G ⊕ N, |((Sum.elim root principal k : ℤ) : ℝ)|) ≤ W)
    (box : X → ℕ) (z : Option (G ⊕ N) × X → ℤ)
    (hz : ‖fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k‖ ≤ 1) :
    dist (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (Sum.elim root principal) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8))
      (fixedSpatialKernelMap W L
        ((fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G N X)
        (fun g => (root g : ℝ) / L)) ≤ ξ := by
  let s : Empty ↪ G := ⟨Empty.elim, fun e => Empty.elim e⟩
  let sf : Empty ↪ (G ⊕ N) := ⟨Empty.elim, fun e => Empty.elim e⟩
  let D : Matrix Empty G ℤ := fun e => Empty.elim e
  let Df : Matrix Empty (G ⊕ N) ℤ := fun e => Empty.elim e
  have hsite : canonicalZeroSpatialInputMap sf (Sum.elim root principal) Df W L
      (canonicalZeroSpatialNarrowInput ξ
        (fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k)) =
      fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (Sum.elim root principal) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8) := by
    funext o
    rcases o with ⟨x, a⟩
    cases a with
    | inr e => exact Empty.elim e
    | inl a =>
      cases a
      exact canonicalZeroSpatialNarrowInputMap_physicalSite sf _ Df hW hξ.ne' L τ box z x
  rw [fixedSpatialKernelMap_integer s root D hW hL, ← hsite, dist_eq_norm]
  exact (canonicalZeroSpatialNarrowPrincipal_norm_le s sf root principal D Df W L
    hW ξ hξ.le _ hz).trans (mul_le_of_le_one_right hξ.le
      (canonicalZeroSpatialPrincipal_mass_ratio_le_one root principal W hW hbudget))

theorem fixedSpatialKernelMap_narrow_physical_test_error
    (root : G → ℤ) (principal : N → ℤ) {W L τ ξ : ℝ}
    (hW : 0 ≤ W) (hL : L ≠ 0) (hξ : 0 < ξ)
    (hbudget : (∑ k : G ⊕ N, |((Sum.elim root principal k : ℤ) : ℝ)|) ≤ W)
    (box : X → ℕ) (z : Option (G ⊕ N) × X → ℤ)
    (hz : ‖fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k‖ ≤ 1)
    {A : ℝ≥0} (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    (hφ : LipschitzWith A φ) :
    ‖φ (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (Sum.elim root principal) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8)) -
      φ (fixedSpatialKernelMap W L
        ((fun k => (z k : ℝ) / narrowTrimmedSpatialWidths W τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G N X)
        (fun g => (root g : ℝ) / L))‖ ≤ (A : ℝ) * ξ := by
  rw [← dist_eq_norm]
  exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (fixedSpatialKernelMap_narrow_physical_dist root principal hW hL hξ hbudget box z hz)
    A.coe_nonneg)

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "principal" => PrincipalTupleIndex B (layerSamplerDegree I n)
local notation "vars" => LayerSamplerVariables G I n B
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

theorem allocatedFixedSpatialKernelMap_narrow_physical_dist
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S))
    {τ ξ : ℝ} (hξ : 0 < ξ) (box : X → ℕ)
    (z : Option vars × X → ℤ)
    (hz : ‖fun k => (z k : ℝ) /
      narrowTrimmedSpatialWidths (G := G) (J := principal) budget τ ξ box k‖ ≤ 1) :
    dist (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8))
      (fixedSpatialKernelMap budget (S.value : ℝ)
        ((fun k => (z k : ℝ) / narrowTrimmedSpatialWidths budget τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G principal X)
        (fun g => ((x g none : ℤ) : ℝ) / (S.value : ℝ))) ≤ ξ := by
  have hr : allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y =
      Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) := by
    funext k
    simp only [allocatedPhysicalCubeRoot, zero_add]
  have hbudget : (∑ k : vars,
      |((Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) k : ℤ) : ℝ)|) ≤ budget := by
    simpa only [hr] using allocatedPhysicalCube_root_sum B U basis S (fun _ => 0) x y
  rw [hr]
  exact fixedSpatialKernelMap_narrow_physical_dist _ _
    (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0))
    (Nat.cast_ne_zero.mpr S.positive.ne') hξ hbudget box z hz

theorem allocatedFixedSpatialKernelMap_supported_narrow_physical_dist
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S))
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ o, 0 < box o)
    (z : Option vars × X → ℤ)
    (hz : z ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := principal) budget τ ξ box) 1) :
    dist (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8))
      (fixedSpatialKernelMap budget (S.value : ℝ)
        ((fun k => (z k : ℝ) / narrowTrimmedSpatialWidths budget τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G principal X)
        (fun g => ((x g none : ℤ) : ℝ) / (S.value : ℝ))) ≤ ξ := by
  exact allocatedFixedSpatialKernelMap_narrow_physical_dist B U basis S x y hξ box z
    (rectangularWeightIndices_normalized_norm_le _
      (narrowTrimmedSpatialWidths_pos
        (allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)) hτ hξ box hbox) hz)

theorem allocatedFixedSpatialKernelMap_supported_narrow_physical_test_error
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S))
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ o, 0 < box o)
    (z : Option vars × X → ℤ)
    (hz : z ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := principal) budget τ ξ box) 1)
    {A : ℝ≥0} (φ : ((Σ _ : X, Unit ⊕ Empty) → ℝ) → ℂ)
    (hφ : LipschitzWith A φ) :
    ‖φ (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y) z o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8)) -
      φ (fixedSpatialKernelMap budget (S.value : ℝ)
        ((fun k => (z k : ℝ) / narrowTrimmedSpatialWidths budget τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G principal X)
        (fun g => ((x g none : ℤ) : ℝ) / (S.value : ℝ)))‖ ≤ (A : ℝ) * ξ := by
  rw [← dist_eq_norm]
  exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (allocatedFixedSpatialKernelMap_supported_narrow_physical_dist
      B U basis S x y hτ hξ box hbox z hz) A.coe_nonneg)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]

def fixedSpatialKernelBlockCoordinates (e : G ≃ X ⊕ (X ⊕ T))
    (t : G → ℝ) : (T → ℝ) × ((X → ℝ) × (X → ℝ)) :=
  (fun j => t (e.symm (.inr (.inr j))),
    (fun i => t (e.symm (.inl i)), fun i => t (e.symm (.inr (.inl i)))))

theorem fixedSpatialKernelBlockCoordinates_measurePreserving (e : G ≃ X ⊕ (X ⊕ T)) :
    MeasurePreserving (fixedSpatialKernelBlockCoordinates e) (unitBoxMeasure G)
      ((unitBoxMeasure T).prod ((unitBoxMeasure X).prod (unitBoxMeasure X))) := by
  let e' := e.trans (Equiv.sumAssoc X X T).symm
  have hr := (unitBoxMeasure_sum (X ⊕ X) T).comp (unitBoxMeasure_reindex e')
  have hp := ((unitBoxMeasure_sum X X).prod (MeasurePreserving.id (unitBoxMeasure T))).comp hr
  have hs := (Measure.measurePreserving_swap
    (μ := (unitBoxMeasure X).prod (unitBoxMeasure X)) (ν := unitBoxMeasure T)).comp hp
  convert hs using 1
  funext t
  ext j <;> simp [fixedSpatialKernelBlockCoordinates, e',
    MeasurableEquiv.coe_piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi, Equiv.piCongrLeft_apply_eq_cast]

theorem fixedSpatialKernelBlockCoordinates_image_law (e : G ≃ X ⊕ (X ⊕ T)) :
    (unitBoxMeasure G).map (fixedSpatialKernelBlockCoordinates e) =
      (unitBoxMeasure T).prod ((unitBoxMeasure X).prod (unitBoxMeasure X)) :=
  (fixedSpatialKernelBlockCoordinates_measurePreserving e).map_eq

variable [DecidableEq X]

theorem fixedSpatialKernelMap_block_image_law (e : G ≃ X ⊕ (X ⊕ T))
    (W L : ℝ) (z : Option G × X → ℝ)
    (A B : (X → ℝ) ≃L[ℝ] (X → ℝ))
    (hA : ∀ u, A u = (fixedSpatialKernelBlock e W L z false).mulVec u)
    (hB : ∀ u, B u = (fixedSpatialKernelBlock e W L z true).mulVec u) :
    (unitBoxMeasure G).map (fun t x => fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩) =
      realDensityMeasure volume (fixedSpatialBlockDensity (unitBoxMeasure T)
        (fun x => z (none, x)) (fixedSpatialKernelRest e W L z) A B) := by
  have h := fixedSpatialBlockDensity_image_law (unitBoxMeasure T) (fun x => z (none, x))
    (fixedSpatialKernelRest_measurable e W L z) A B
  let F := fun p : (T → ℝ) × ((X → ℝ) × (X → ℝ)) =>
    (fun x => z (none, x)) + A p.2.1 + B p.2.2 + fixedSpatialKernelRest e W L z p.1
  have hF : Measurable F := by
    exact ((measurable_const.add (A.continuous.measurable.comp (measurable_fst.comp measurable_snd))).add
      (B.continuous.measurable.comp (measurable_snd.comp measurable_snd))).add
      ((fixedSpatialKernelRest_measurable e W L z).comp measurable_fst)
  change ((unitBoxMeasure T).prod ((unitBoxMeasure X).prod (unitBoxMeasure X))).map F = _ at h
  rw [← fixedSpatialKernelBlockCoordinates_image_law e,
    Measure.map_map hF (fixedSpatialKernelBlockCoordinates_measurePreserving e).measurable] at h
  have he : F ∘ fixedSpatialKernelBlockCoordinates e =
      fun t x => fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩ := by
    funext t x
    simp only [Function.comp_apply, F, fixedSpatialKernelBlockCoordinates, Pi.add_apply, hA, hB]
    exact (fixedSpatialKernelMap_blocks_actual e W L z t x).symm
  rw [he] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {G X : Type*} [Fintype G]

noncomputable def fixedSpatialKernelSliceFrame (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) : Option G × X → ℝ :=
  fun a => match a.1 with
    | none => z (none, a.2) + (L / (1 + W)) * ∑ g, z (some g, a.2) * lower g
    | some g => width g * z (some g, a.2)

@[simp] theorem fixedSpatialKernelSliceFrame_none (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) (x : X) :
    fixedSpatialKernelSliceFrame W L z lower width (none, x) =
      z (none, x) + (L / (1 + W)) * ∑ g, z (some g, x) * lower g := rfl

@[simp] theorem fixedSpatialKernelSliceFrame_some (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) (g : G) (x : X) :
    fixedSpatialKernelSliceFrame W L z lower width (some g, x) =
      width g * z (some g, x) := rfl

theorem fixedSpatialKernelMap_slice (W L : ℝ)
    (z : Option G × X → ℝ) (lower width t : G → ℝ) :
    fixedSpatialKernelMap W L (fixedSpatialKernelSliceFrame W L z lower width) t =
      fixedSpatialKernelMap W L z (fun g => lower g + width g * t g) := by
  funext a
  simp only [fixedSpatialKernelMap, fixedSpatialKernelSliceFrame_none,
    fixedSpatialKernelSliceFrame_some, mul_add, Finset.sum_add_distrib,
    mul_assoc, mul_left_comm]
  ring

variable {T : Type*} [Fintype X]

omit [Fintype X] in
theorem fixedSpatialKernelBlock_slice (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) (second : Bool) :
    fixedSpatialKernelBlock e W L (fixedSpatialKernelSliceFrame W L z lower width) second =
      fun x i => fixedSpatialKernelBlock e W L z second x i *
        width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)) := by
  funext x i
  simp only [fixedSpatialKernelBlock, fixedSpatialKernelSliceFrame_some]
  ring

theorem fixedSpatialKernelBlock_slice_det (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) (second : Bool) :
    (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det =
      (fixedSpatialKernelBlock e W L z second).det *
        ∏ i, width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)) := by
  have hmatrix : fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second =
      fixedSpatialKernelBlock e W L z second * Matrix.diagonal
        (fun i => width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i))) := by
    ext x i
    simp only [Matrix.mul_diagonal, fixedSpatialKernelBlock, fixedSpatialKernelSliceFrame_some]
    ring
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]

theorem fixedSpatialKernelBlock_slice_det_ne_zero
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ)
    (z : Option G × X → ℝ) (lower width : G → ℝ) (second : Bool)
    (hdet : (fixedSpatialKernelBlock e W L z second).det ≠ 0)
    (hwidth : ∀ g, width g ≠ 0) :
    (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det ≠ 0 := by
  rw [fixedSpatialKernelBlock_slice_det]
  exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr (fun _ _ => hwidth _))

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {G : Type*} [Fintype G]

noncomputable def containedKernelCubeMap (S : ℕ) (H step : G → ℕ) (c : G → ℤ)
    (hS : 0 < S)
    (hsubset : ∀ g, integerProgressionSupport (c g) (step g : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S : ℤ))
    (x : ∀ g, IntegerScalarCubeBox Empty (H g)) : G → IntegerScalarCubeBox Empty S :=
  fun g => containedProgressionCubeMap Empty S (H g) (step g) (c g) hS (hsubset g) (x g)

theorem containedKernelCubeMap_value (S : ℕ) (H step : G → ℕ) (c : G → ℤ)
    (hS : 0 < S) (hH : ∀ g, 0 < H g)
    (hsubset : ∀ g, integerProgressionSupport (c g) (step g : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S : ℤ))
    (x : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hx : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight x ≠ 0)
    (g : G) :
    (containedKernelCubeMap S H step c hS hsubset x g none : ℤ) =
      c g + (step g : ℤ) * (x g none : ℤ) := by
  have hpos := lt_of_le_of_ne ((FiniteProbabilityWeights.pi
    (fun g => integerScalarCubeWeights Empty (H g) (hH g))).nonneg x) hx.symm
  have hg := FiniteProbabilityWeights.pi_weight_pos_component
    (fun g => integerScalarCubeWeights Empty (H g) (hH g)) x hpos g
  have hcube := (mem_integerScalarCubeSet (H g) (x g)).mp
    ((FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ (x g)).mp hg).1
  simpa only [containedKernelCubeMap, ite_true] using
    (containedProgressionCubeMap_value Empty S (H g) (step g) (c g) hS
      (hsubset g) (x g) hcube none)

theorem containedKernelCubeMap_normalized (S : ℕ) (H step : G → ℕ) (c : G → ℤ)
    (hS : 0 < S) (hH : ∀ g, 0 < H g)
    (hsubset : ∀ g, integerProgressionSupport (c g) (step g : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S : ℤ))
    (x : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hx : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight x ≠ 0) :
    (fun g => ((containedKernelCubeMap S H step c hS hsubset x g none : ℤ) : ℝ) / S) =
      fun g => ((c g : ℝ) + (step g : ℝ) * (x g none : ℝ)) / S := by
  funext g
  rw [containedKernelCubeMap_value S H step c hS hH hsubset x hx g]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]

namespace VectorPolynomial

variable {m : ℕ} {X : Type*} [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "principal" => PrincipalTupleIndex B (layerSamplerDegree I n)
local notation "vars" => LayerSamplerVariables G I n B
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

theorem allocatedContainedKernel_supported_narrow_physical_dist
    (H step : G → ℕ) (c : G → ℤ) (hH : ∀ g, 0 < H g)
    (hsubset : ∀ g, integerProgressionSupport (c g) (step g : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (x : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hx : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight x ≠ 0)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S))
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ o, 0 < box o)
    (integerFrame : Option vars × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := principal) budget τ ξ box) 1) :
    dist (fun o : Σ _ : X, Unit ⊕ Empty =>
        (integerPhysicalSite (allocatedPhysicalCubeRoot B U basis S (fun _ => 0)
          (containedKernelCubeMap S.value H step c S.positive hsubset x) y) integerFrame o.1 : ℝ) /
          (τ * (box o.1 : ℝ) / 8))
      (fixedSpatialKernelMap budget (S.value : ℝ)
        ((fun k => (integerFrame k : ℝ) / narrowTrimmedSpatialWidths budget τ ξ box k) ∘
          canonicalZeroSpatialKernelEmbedding G principal X)
        (fun g => ((c g : ℝ) + (step g : ℝ) * (x g none : ℝ)) / S.value)) ≤ ξ := by
  rw [← containedKernelCubeMap_normalized S.value H step c S.positive hH hsubset x hx]
  exact allocatedFixedSpatialKernelMap_supported_narrow_physical_dist B U basis S
    (containedKernelCubeMap S.value H step c S.positive hsubset x) y
    hτ hξ box hbox integerFrame hframe

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedSpatialKernelSliceDensity
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X] [Fintype T]
variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)

noncomputable def fixedSpatialKernelBlockEquiv (b : Bool)
    (h : (fixedSpatialKernelBlock e W L z b).det ≠ 0) : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
  Classical.choose (matrixSupCLM_inverse_spec (fixedSpatialKernelBlock e W L z b) h).1

omit [Fintype G] [Fintype T] in
theorem fixedSpatialKernelBlockEquiv_coe (b : Bool)
    (h : (fixedSpatialKernelBlock e W L z b).det ≠ 0) :
    (fixedSpatialKernelBlockEquiv e W L z b h).toContinuousLinearMap =
      matrixSupCLM (fixedSpatialKernelBlock e W L z b) :=
  Classical.choose_spec (matrixSupCLM_inverse_spec (fixedSpatialKernelBlock e W L z b) h).1

omit [Fintype G] [Fintype T] in
theorem fixedSpatialKernelBlockEquiv_apply (b : Bool)
    (h : (fixedSpatialKernelBlock e W L z b).det ≠ 0) (t : X → ℝ) :
    fixedSpatialKernelBlockEquiv e W L z b h t =
      (fixedSpatialKernelBlock e W L z b).mulVec t :=
  congrArg (fun f : (X → ℝ) →L[ℝ] (X → ℝ) => f t)
    (fixedSpatialKernelBlockEquiv_coe e W L z b h)

omit [Fintype G] [Fintype T] in
theorem fixedSpatialKernelBlockEquiv_jacobian (b : Bool)
    (h : (fixedSpatialKernelBlock e W L z b).det ≠ 0) :
    inverseJacobian (fixedSpatialKernelBlockEquiv e W L z b h) =
      |(fixedSpatialKernelBlock e W L z b).det|⁻¹ := by
  rw [inverseJacobian_eq]
  congr 2
  change LinearMap.det (fixedSpatialKernelBlockEquiv e W L z b h).toContinuousLinearMap.toLinearMap = _
  rw [fixedSpatialKernelBlockEquiv_coe]
  exact LinearMap.det_toLin' _

variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)

noncomputable def fixedSpatialKernelDensity : (X → ℝ) → ℝ :=
  fixedSpatialBlockDensity (unitBoxMeasure T) (fun x => z (none,x))
    (fixedSpatialKernelRest e W L z)
    (fixedSpatialKernelBlockEquiv e W L z false h0)
    (fixedSpatialKernelBlockEquiv e W L z true h1)

omit [Fintype G] in
theorem fixedSpatialKernelDensity_bounds :
    (∀ x, fixedSpatialKernelDensity e W L z h0 h1 x ∈ Set.Icc (0 : ℝ)
      (fixedSpatialBlockDensityCap (fixedSpatialKernelBlockEquiv e W L z true h1))) ∧
      LipschitzWith (fixedSpatialBlockDensityLipschitz
        (fixedSpatialKernelBlockEquiv e W L z false h0)
        (fixedSpatialKernelBlockEquiv e W L z true h1))
        (fixedSpatialKernelDensity e W L z h0 h1) :=
  fixedSpatialBlockDensity_bounds (unitBoxMeasure T) _
    (fixedSpatialKernelRest_measurable e W L z) _ _

omit [Fintype G] in
theorem fixedSpatialKernelDensity_probability_density :
    (∀ x, 0 ≤ fixedSpatialKernelDensity e W L z h0 h1 x) ∧
      Integrable (fixedSpatialKernelDensity e W L z h0 h1) ∧
      (∫ x, fixedSpatialKernelDensity e W L z h0 h1 x) = 1 :=
  fixedSpatialBlockDensity_probability_density (unitBoxMeasure T) _
    (fixedSpatialKernelRest_measurable e W L z) _ _

omit [Fintype G] in
theorem fixedSpatialKernelDensity_probability :
    IsProbabilityMeasure (realDensityMeasure volume (fixedSpatialKernelDensity e W L z h0 h1)) :=
  fixedSpatialBlockDensity_probability (unitBoxMeasure T) _
    (fixedSpatialKernelRest_measurable e W L z) _ _

theorem fixedSpatialKernelDensity_image_law :
    (unitBoxMeasure G).map (fun t x => fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩) =
      realDensityMeasure volume (fixedSpatialKernelDensity e W L z h0 h1) :=
  fixedSpatialKernelMap_block_image_law e W L z _ _
    (fixedSpatialKernelBlockEquiv_apply e W L z false h0)
    (fixedSpatialKernelBlockEquiv_apply e W L z true h1)

omit [Fintype G] in
theorem fixedSpatialKernelDensity_bounds_of_det
    {H κ0 κ1 : ℝ} (hH : 0 ≤ H) (hκ0 : 0 < κ0) (hκ1 : 0 < κ1)
    (hentry : ∀ i j, |fixedSpatialKernelBlock e W L z false i j| ≤ H)
    (hdet0 : κ0 ≤ |(fixedSpatialKernelBlock e W L z false).det|)
    (hdet1 : κ1 ≤ |(fixedSpatialKernelBlock e W L z true).det|) :
    (∀ x, fixedSpatialKernelDensity e W L z h0 h1 x ∈ Set.Icc (0 : ℝ) κ1⁻¹) ∧
      LipschitzWith
        (2 * (Fintype.card X : ℝ≥0) * Real.toNNReal (κ1⁻¹) *
          Real.toNNReal (Fintype.card X * ((Fintype.card X).factorial *
            H ^ (Fintype.card X - 1) / κ0)))
        (fixedSpatialKernelDensity e W L z h0 h1) := by
  have hcap : inverseJacobian (fixedSpatialKernelBlockEquiv e W L z true h1) ≤ κ1⁻¹ := by
    rw [fixedSpatialKernelBlockEquiv_jacobian]
    exact inv_anti₀ hκ1 hdet1
  have hnorm : ‖(fixedSpatialKernelBlockEquiv e W L z false h0).symm.toContinuousLinearMap‖ ≤
      Fintype.card X * ((Fintype.card X).factorial * H ^ (Fintype.card X - 1) / κ0) := by
    have h := (matrixSupCLM_inverse_norm_le (fixedSpatialKernelBlock e W L z false)
      hH hentry hκ0 hdet0).2
    rw [← fixedSpatialKernelBlockEquiv_coe e W L z false h0,
      ContinuousLinearMap.inverse_equiv] at h
    exact h
  have h := fixedSpatialBlockDensity_bounds_of_inverseBounds (unitBoxMeasure T)
    (fun x => z (none,x)) (fixedSpatialKernelRest_measurable e W L z)
    (fixedSpatialKernelBlockEquiv e W L z false h0)
    (fixedSpatialKernelBlockEquiv e W L z true h1)
    (Real.toNNReal (κ1⁻¹))
    (Real.toNNReal (Fintype.card X * ((Fintype.card X).factorial * H ^ (Fintype.card X - 1) / κ0)))
    (by simpa only [Real.coe_toNNReal _ (inv_nonneg.mpr hκ1.le)] using hcap)
    (by simpa only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ Fintype.card X *
      ((Fintype.card X).factorial * H ^ (Fintype.card X - 1) / κ0))] using hnorm)
  simpa only [fixedSpatialKernelDensity, Real.coe_toNNReal _ (inv_nonneg.mpr hκ1.le)] using h

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {G X : Type*} [Fintype G] [Fintype X]

theorem fixedSpatialKernelMap_norm_le_two {W L : ℝ}
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (z : Option G × X → ℝ) (hz : ∀ a, |z a| ≤ 1)
    (t : G → ℝ) (ht : ‖t‖ ≤ 1) :
    ‖fixedSpatialKernelMap W L z t‖ ≤ 2 := by
  have hLip := fixedSpatialKernelMap_lipschitz_one hW hL hsize z (fun g x => hz (some g,x))
  have hd : dist (fixedSpatialKernelMap W L z t) (fixedSpatialKernelMap W L z 0) ≤ 1 := by
    have h := hLip.dist_le_mul t 0
    simp only [NNReal.coe_one, one_mul, dist_zero_right] at h
    exact h.trans ht
  have hzero : ‖fixedSpatialKernelMap W L z 0‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro a
    simpa only [fixedSpatialKernelMap, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, Real.norm_eq_abs] using hz (none,a.1)
  calc
    _ ≤ ‖fixedSpatialKernelMap W L z t - fixedSpatialKernelMap W L z 0‖ +
        ‖fixedSpatialKernelMap W L z 0‖ := norm_le_norm_sub_add _ _
    _ ≤ 1 + 1 := add_le_add (by simpa only [dist_eq_norm] using hd) hzero
    _ = 2 := by norm_num

variable {T : Type*} [Fintype T] [DecidableEq X]
variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)

set_option maxHeartbeats 385000 in
theorem fixedSpatialKernelDensity_zero_of_norm_gt_two
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) (y : X → ℝ) (hy : 2 < ‖y‖) :
    fixedSpatialKernelDensity e W L z h0 h1 y = 0 := by
  let F := fun t x => fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩
  have hF : Measurable F := by unfold F fixedSpatialKernelMap; fun_prop
  apply continuousDensity_zero_off_closed (S := Metric.closedBall 0 2) volume _
    (fixedSpatialKernelDensity_bounds e W L z h0 h1).2.continuous
    (fixedSpatialKernelDensity_probability_density e W L z h0 h1).1
    (Metric.isClosed_closedBall) ?_ y ?_
  · rw [← fixedSpatialKernelDensity_image_law]
    apply (ae_map_iff hF.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
    filter_upwards [unitBoxMeasure_ae (ι := G)] with t ht
    simp only [dist_zero_right]
    have htnorm : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun g => by rw [Real.norm_eq_abs, abs_of_pos (ht g).1]; exact (ht g).2)
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro x
    exact (norm_le_pi_norm (fixedSpatialKernelMap W L z t) ⟨x, .inl ()⟩).trans
      (fixedSpatialKernelMap_norm_le_two hW hL hsize z hz t htnorm)
  · simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem columnScaledEquiv_symm_apply {X : Type*} [Fintype X]
    (A C : (X → ℝ) ≃L[ℝ] (X → ℝ)) (width : X → ℝ)
    (hscale : ∀ v, C v = A (fun i => width i * v i))
    (hwidth : ∀ i, width i ≠ 0) (y : X → ℝ) (i : X) :
    C.symm y i = A.symm y i / width i := by
  have hscaled : (fun j => width j * C.symm y j) = A.symm y := by
    apply A.injective
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hscale (C.symm y)).symm
  apply (eq_div_iff (hwidth i)).mpr
  simpa only [mul_comm] using congrFun hscaled i

theorem columnScaledEquiv_inverse_norm_le {X : Type*} [Fintype X]
    (A C : (X → ℝ) ≃L[ℝ] (X → ℝ)) (width : X → ℝ)
    (hscale : ∀ v, C v = A (fun i => width i * v i))
    {δ : ℝ} (hδ : 0 < δ) (hwidth : ∀ i, δ ≤ width i) :
    ‖C.symm.toContinuousLinearMap‖ ≤ δ⁻¹ * ‖A.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _))
  intro y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖C.symm y i‖ ≤ _
  rw [columnScaledEquiv_symm_apply A C width hscale
    (fun j => (hδ.trans_le (hwidth j)).ne') y i,
    Real.norm_eq_abs, abs_div, abs_of_pos (hδ.trans_le (hwidth i))]
  have hcoord0 : |A.symm y i| ≤ ‖A.symm y‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A.symm y) i
  have hcoord : |A.symm y i| ≤ ‖A.symm.toContinuousLinearMap‖ * ‖y‖ :=
    hcoord0.trans (A.symm.toContinuousLinearMap.le_opNorm y)
  calc
    _ ≤ (‖A.symm.toContinuousLinearMap‖ * ‖y‖) / width i :=
      div_le_div_of_nonneg_right hcoord (hδ.trans_le (hwidth i)).le
    _ ≤ (‖A.symm.toContinuousLinearMap‖ * ‖y‖) / δ :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hδ (hwidth i)
    _ = _ := by ring

variable {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X]

theorem fixedSpatialKernelBlockEquiv_slice_apply
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
    (lower width : G → ℝ) (second : Bool)
    (hbase : (fixedSpatialKernelBlock e W L z second).det ≠ 0)
    (hslice : (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det ≠ 0)
    (v : X → ℝ) :
    fixedSpatialKernelBlockEquiv e W L (fixedSpatialKernelSliceFrame W L z lower width) second hslice v =
      fixedSpatialKernelBlockEquiv e W L z second hbase
        (fun i => width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)) * v i) := by
  rw [fixedSpatialKernelBlockEquiv_apply, fixedSpatialKernelBlockEquiv_apply]
  rw [fixedSpatialKernelBlock_slice]
  ext x
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fixedSpatialKernelBlockEquiv_slice_inverse_norm_le
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
    (lower width : G → ℝ) (second : Bool)
    (hbase : (fixedSpatialKernelBlock e W L z second).det ≠ 0)
    (hslice : (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hwidth : ∀ g, δ ≤ width g) :
    ‖(fixedSpatialKernelBlockEquiv e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second hslice).symm.toContinuousLinearMap‖ ≤
      δ⁻¹ * ‖(fixedSpatialKernelBlockEquiv e W L z second hbase).symm.toContinuousLinearMap‖ := by
  apply columnScaledEquiv_inverse_norm_le
    (fixedSpatialKernelBlockEquiv e W L z second hbase)
    (fixedSpatialKernelBlockEquiv e W L (fixedSpatialKernelSliceFrame W L z lower width) second hslice)
    (fun i => width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)))
    (fixedSpatialKernelBlockEquiv_slice_apply e W L z lower width second hbase hslice) hδ
  intro i
  exact hwidth _

theorem fixedSpatialKernelBlockEquiv_slice_inverseJacobian_le
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
    (lower width : G → ℝ) (second : Bool)
    (hbase : (fixedSpatialKernelBlock e W L z second).det ≠ 0)
    (hslice : (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hwidth : ∀ g, δ ≤ width g) :
    inverseJacobian (fixedSpatialKernelBlockEquiv e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second hslice) ≤
      (δ⁻¹) ^ Fintype.card X *
        inverseJacobian (fixedSpatialKernelBlockEquiv e W L z second hbase) := by
  let w : X → ℝ := fun i => width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i))
  have hw : ∀ i, 0 < w i := fun i => hδ.trans_le (hwidth _)
  have hprod : δ ^ Fintype.card X ≤ ∏ i, w i := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hδ.le) (fun i _ => hwidth
        (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i))))
  have hmatrix : fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second =
      fixedSpatialKernelBlock e W L z second * Matrix.diagonal w := by
    ext x i
    rw [fixedSpatialKernelBlock_slice, Matrix.mul_diagonal]
  have hdet : (fixedSpatialKernelBlock e W L
      (fixedSpatialKernelSliceFrame W L z lower width) second).det =
      (fixedSpatialKernelBlock e W L z second).det * ∏ i, w i := by
    rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]
  rw [fixedSpatialKernelBlockEquiv_jacobian, fixedSpatialKernelBlockEquiv_jacobian,
    hdet, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hw i).le)), mul_inv_rev]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (abs_nonneg _))
  simpa only [← inv_pow] using inv_anti₀ (pow_pos hδ _) hprod

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (lower width : G → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
variable (hw : ∀ g, width g ≠ 0)
local notation "frame" => fixedSpatialKernelSliceFrame W L z lower width
local notation "h0slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lower width false h0 hw
local notation "h1slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lower width true h1 hw

noncomputable def fixedSpatialKernelSliceDensity : (X → ℝ) → ℝ :=
  fixedSpatialKernelDensity e W L frame h0slice h1slice

local notation "density" => fixedSpatialKernelSliceDensity e W L z lower width h0 h1 hw

theorem fixedSpatialKernelSliceDensity_image_law :
    (unitBoxMeasure G).map (fun t x =>
      fixedSpatialKernelMap W L z (fun g => lower g + width g * t g) ⟨x, .inl ()⟩) =
      realDensityMeasure volume density := by
  simpa only [fixedSpatialKernelSliceDensity, fixedSpatialKernelMap_slice] using
    fixedSpatialKernelDensity_image_law e W L frame h0slice h1slice

theorem fixedSpatialKernelSliceDensity_probability_data :
    (∀ y, 0 ≤ density y) ∧ Integrable density ∧ (∫ y, density y) = 1 :=
  fixedSpatialKernelDensity_probability_density e W L frame h0slice h1slice

theorem fixedSpatialKernelSliceDensity_bounds :
    (∀ y, density y ∈ Set.Icc (0 : ℝ)
      (fixedSpatialBlockDensityCap (fixedSpatialKernelBlockEquiv e W L frame true h1slice))) ∧
    LipschitzWith (fixedSpatialBlockDensityLipschitz
      (fixedSpatialKernelBlockEquiv e W L frame false h0slice)
      (fixedSpatialKernelBlockEquiv e W L frame true h1slice)) density :=
  fixedSpatialKernelDensity_bounds e W L frame h0slice h1slice

omit [Fintype T] in

theorem fixedSpatialKernelBlock_slice_det_lower (second : Bool)
    {κ δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ g, δ ≤ width g)
    (hdet : κ ≤ |(fixedSpatialKernelBlock e W L z second).det|) :
    κ * δ ^ Fintype.card X ≤ |(fixedSpatialKernelBlock e W L frame second).det| := by
  rw [fixedSpatialKernelBlock_slice_det, abs_mul]
  have hprod : δ ^ Fintype.card X ≤
      ∏ i : X, width (e.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i)) := by
    calc
      _ = ∏ _i : X, δ := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hδ.le) (fun i _ => hmin _)
  have hp : 0 ≤ ∏ i : X, width (e.symm
      (if second then Sum.inr (Sum.inl i) else Sum.inl i)) :=
    Finset.prod_nonneg (fun i _ => hδ.le.trans (hmin _))
  rw [abs_of_nonneg hp]
  exact mul_le_mul hdet hprod (pow_nonneg hδ.le _) (abs_nonneg _)

omit [Fintype X] [Fintype T] in
theorem fixedSpatialKernelBlock_slice_entry_bound
    {H : ℝ} (hentry : ∀ i j, |fixedSpatialKernelBlock e W L z false i j| ≤ H)
    (hwidth : ∀ g, 0 ≤ width g ∧ width g ≤ 1) :
    ∀ i j, |fixedSpatialKernelBlock e W L frame false i j| ≤ H := by
  intro i j
  rw [fixedSpatialKernelBlock_slice]
  dsimp only
  rw [abs_mul, abs_of_nonneg (hwidth _).1]
  exact (mul_le_mul_of_nonneg_left (hwidth _).2 (abs_nonneg _)).trans
    (by simpa only [mul_one] using hentry i j)

theorem fixedSpatialKernelSliceDensity_bounds_of_det
    {H κ0 κ1 δ : ℝ} (hH : 0 ≤ H) (hκ0 : 0 < κ0) (hκ1 : 0 < κ1) (hδ : 0 < δ)
    (hentry : ∀ i j, |fixedSpatialKernelBlock e W L z false i j| ≤ H)
    (hdet0 : κ0 ≤ |(fixedSpatialKernelBlock e W L z false).det|)
    (hdet1 : κ1 ≤ |(fixedSpatialKernelBlock e W L z true).det|)
    (hmin : ∀ g, δ ≤ width g) (hmax : ∀ g, width g ≤ 1) :
    (∀ y, density y ∈ Set.Icc (0 : ℝ) (κ1 * δ ^ Fintype.card X)⁻¹) ∧
    LipschitzWith
      (2 * (Fintype.card X : ℝ≥0) * Real.toNNReal ((κ1 * δ ^ Fintype.card X)⁻¹) *
        Real.toNNReal (Fintype.card X * ((Fintype.card X).factorial *
          H ^ (Fintype.card X - 1) / (κ0 * δ ^ Fintype.card X)))) density := by
  exact fixedSpatialKernelDensity_bounds_of_det e W L frame h0slice h1slice hH
    (mul_pos hκ0 (pow_pos hδ _)) (mul_pos hκ1 (pow_pos hδ _))
    (fixedSpatialKernelBlock_slice_entry_bound e W L z lower width hentry
      (fun g => ⟨hδ.le.trans (hmin g), hmax g⟩))
    (fixedSpatialKernelBlock_slice_det_lower e W L z lower width false hδ hmin hdet0)
    (fixedSpatialKernelBlock_slice_det_lower e W L z lower width true hδ hmin hdet1)

set_option maxHeartbeats 400000 in
theorem fixedSpatialKernelSliceDensity_zero_of_norm_gt_two
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) (hl : ∀ g, 0 ≤ lower g)
    (hw0 : ∀ g, 0 ≤ width g) (hcontained : ∀ g, lower g + width g ≤ 1)
    (y : X → ℝ) (hy : 2 < ‖y‖) : density y = 0 := by
  let F := fun (t : G → ℝ) x => fixedSpatialKernelMap W L z
    (fun g => lower g + width g * t g) ⟨x, .inl ()⟩
  have hF : Measurable F := by unfold F fixedSpatialKernelMap; fun_prop
  apply continuousDensity_zero_off_closed (S := Metric.closedBall 0 2) volume _
    (fixedSpatialKernelSliceDensity_bounds e W L z lower width h0 h1 hw).2.continuous
    (fixedSpatialKernelSliceDensity_probability_data e W L z lower width h0 h1 hw).1
    Metric.isClosed_closedBall ?_ y ?_
  · rw [← fixedSpatialKernelSliceDensity_image_law]
    apply (ae_map_iff hF.aemeasurable Metric.isClosed_closedBall.measurableSet).mpr
    filter_upwards [unitBoxMeasure_ae (ι := G)] with t ht
    simp only [dist_zero_right]
    have htnorm : ‖fun g => lower g + width g * t g‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro g
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hl g) (mul_nonneg (hw0 g) (ht g).1.le))]
      have hmul : width g * t g ≤ width g := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht g).2 (hw0 g)
      exact (add_le_add (le_refl (lower g)) hmul).trans (hcontained g)
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    intro x
    exact (norm_le_pi_norm (fixedSpatialKernelMap W L z (fun g => lower g + width g * t g)) ⟨x, .inl ()⟩).trans
      (fixedSpatialKernelMap_norm_le_two hW hL hsize z hz (fun g => lower g + width g * t g) htnorm)
  · simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FixedSpatialKernelProgressionForecastIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X]
  [MeasurableSpace T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Input" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a)) (fun a : Active => degree (Subtype.val a))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Domain" => ((X → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (μ : Measure T) [IsProbabilityMeasure μ] (center : X → ℝ) {rest : T → X → ℝ}
variable (hrest : Measurable rest) (A₁ A₂ : (X → ℝ) ≃L[ℝ] (X → ℝ))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def fixedSpatialOriginalSampleForecastDensity (sample : Sample) : Domain → ℝ :=
  binaryDensity (fixedSpatialBlockDensity μ center rest A₁ A₂)
    (allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample))

noncomputable def fixedSpatialOriginalSampleForecastSource (sample : Sample) : Measure Domain :=
  (realDensityMeasure volume (fixedSpatialBlockDensity μ center rest A₁ A₂)).prod
    ((unitBoxMeasure Input).map (allocatedOriginalSampleLiftMap B U basis S lower width sample))

noncomputable def fixedSpatialOriginalForecastCap {δ : ℝ} (hδ : 0 < δ) : ℝ≥0 :=
  fixedSpatialBlockDensityCap A₂ * allocatedForecastAllAxisLiftCap B hδ

noncomputable def fixedSpatialOriginalForecastLip {δ : ℝ} (hδ : 0 < δ) : ℝ≥0 :=
  allocatedForecastAllAxisLiftCap B hδ * fixedSpatialBlockDensityLipschitz A₁ A₂ +
    fixedSpatialBlockDensityCap A₂ * allocatedForecastAllAxisLiftLip B hδ

local notation "spatial" => fixedSpatialBlockDensity μ center rest A₁ A₂
local notation "liftDensity" => (fun sample => allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample))
local notation "density" => fixedSpatialOriginalSampleForecastDensity (rest := rest)
  B U basis S μ center A₁ A₂ hB lower width
local notation "source" => fixedSpatialOriginalSampleForecastSource (rest := rest)
  B U basis S μ center A₁ A₂ lower width

variable {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastDensity_probability_data :
    (∀ y, 0 ≤ density sample y) ∧ Integrable (density sample) ∧
      (∫ y, density sample y) = 1 := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hf := fixedSpatialBlockDensity_probability_density μ center hrest A₁ A₂
  have hg := allocatedFixedPathLiftDensity_law_probability B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  refine ⟨fun y => mul_nonneg (hf.1 y.1) (hg.2.1 y.2),
    binaryDensity_integrable hf.2.1 hg.2.2.1, ?_⟩
  change (∫ y, binaryDensity spatial (liftDensity sample) y ∂volume.prod volume) = 1
  rw [binaryDensity_mass, hf.2.2, hg.2.2.2, one_mul]

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastDensity_bounds :
    (∀ y, density sample y ∈ Set.Icc (0 : ℝ) (fixedSpatialOriginalForecastCap B A₂ hδ)) ∧
      LipschitzWith (fixedSpatialOriginalForecastLip B A₁ A₂ hδ) (density sample) := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hf := fixedSpatialBlockDensity_bounds μ center hrest A₁ A₂
  have hg := allocatedFixedPathLiftDensity_cap_lipschitz B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hgcap : ∀ y, liftDensity sample y ∈ Set.Icc (0 : ℝ) (allocatedForecastAllAxisLiftCap B hδ) := by
    intro y
    exact ⟨(hg.1 y).1, (hg.1 y).2.trans (by
      exact_mod_cast allocatedFixedPathLift_prod_le_allAxis B short hδ)⟩
  have hglip := hg.2.weaken (allocatedFixedPathLift_lip_le_allAxis B short hδ)
  exact ⟨binaryDensity_cap spatial (liftDensity sample) _ _ hf.1 hgcap,
    binaryDensity_lipschitz spatial (liftDensity sample) _ _ _ _ hf.1 hgcap hf.2 hglip⟩

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastSource_density :
    source sample = realDensityMeasure volume (density sample) := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hg := allocatedFixedPathLiftDensity_law_probability B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hglip := allocatedFixedPathLiftDensity_cap_lipschitz B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  unfold fixedSpatialOriginalSampleForecastSource
  rw [allocatedOriginalSampleLiftMap_eq_fixedPath B U basis S lower width hR hσ sample, hg.1]
  exact binaryDensity_measure volume volume spatial (liftDensity sample)
    (fixedSpatialBlockDensity_measurable μ center hrest A₁ A₂) hglip.2.continuous.measurable
    (fun y => (fixedSpatialBlockDensity_bounds μ center hrest A₁ A₂).1 y |>.1)

include hrest in
theorem fixedSpatialOriginalSampleForecastSource_probability :
    IsProbabilityMeasure (source sample) := by
  let := fixedSpatialBlockDensity_probability μ center hrest A₁ A₂
  let : IsProbabilityMeasure ((unitBoxMeasure Input).map
      (allocatedOriginalSampleLiftMap B U basis S lower width sample)) := by
    infer_instance
  change IsProbabilityMeasure ((realDensityMeasure volume spatial).prod _)
  infer_instance

include hrest in
theorem fixedSpatialOriginalSampleForecastSource_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, ‖φ y‖ ≤ C) :
    (∫ y, φ y ∂source sample) =
      ∫ z, ∫ v, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample v)
        ∂unitBoxMeasure Input ∂realDensityMeasure volume spatial := by
  let := fixedSpatialBlockDensity_probability μ center hrest A₁ A₂
  exact probability_prod_map_integral (realDensityMeasure volume spatial) (unitBoxMeasure Input)
    (allocatedOriginalSampleLiftMap B U basis S lower width sample)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample) φ hφ hC

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastDensity_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, ‖φ y‖ ≤ C) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ z, ∫ v, φ (z, allocatedOriginalSampleLiftMap B U basis S lower width sample v)
        ∂unitBoxMeasure Input ∂realDensityMeasure volume spatial := by
  rw [← fixedSpatialOriginalSampleForecastSource_density B U basis hR hσ S μ center hrest
    A₁ A₂ hB lower width hδ hw hl sample hs]
  exact fixedSpatialOriginalSampleForecastSource_test_integral B U basis S μ center hrest
    A₁ A₂ lower width sample φ hφ hC

include hrest in
theorem fixedSpatialOriginalSampleForecastSource_image :
    ((μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))).prod
      (unitBoxMeasure Input)).map
      (fun p => (center + A₁ p.1.2.1 + A₂ p.1.2.2 + rest p.1.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)) =
      source sample := by
  unfold fixedSpatialOriginalSampleForecastSource
  rw [← fixedSpatialBlockDensity_image_law μ center hrest A₁ A₂]
  have hmap : Measurable (fun p : T × ((X → ℝ) × (X → ℝ)) =>
      center + A₁ p.2.1 + A₂ p.2.2 + rest p.1) := by fun_prop
  exact (Measure.map_prod_map _ _ hmap
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample)).symm

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastDensity_image :
    ((μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))).prod
      (unitBoxMeasure Input)).map
      (fun p => (center + A₁ p.1.2.1 + A₂ p.1.2.2 + rest p.1.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)) =
      realDensityMeasure volume (density sample) := by
  rw [fixedSpatialOriginalSampleForecastSource_image B U basis S μ center hrest A₁ A₂
    lower width sample]
  exact fixedSpatialOriginalSampleForecastSource_density B U basis hR hσ S μ center hrest
    A₁ A₂ hB lower width hδ hw hl sample hs

include hR hσ hrest hδ hw hl hs in
theorem fixedSpatialOriginalSampleForecastDensity_product_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ p, φ (center + A₁ p.1.2.1 + A₂ p.1.2.2 + rest p.1.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)
        ∂((μ.prod ((unitBoxMeasure X).prod (unitBoxMeasure X))).prod
          (unitBoxMeasure Input)) := by
  rw [← fixedSpatialOriginalSampleForecastDensity_image B U basis hR hσ S μ center hrest
    A₁ A₂ hB lower width hδ hw hl sample hs]
  apply integral_map _ hφ.aestronglyMeasurable
  exact (Measurable.prodMk (by fun_prop)
    ((allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample).comp
      measurable_snd)).aemeasurable

noncomputable def fixedSpatialOriginalSampleNormalizedForecast (y : Domain) : ℂ :=
  (density sample y : ℂ) / (((fixedSpatialOriginalForecastCap B A₂ hδ : ℝ) + 1 : ℝ) : ℂ)

include hR hσ hrest hw hl hs in
theorem fixedSpatialOriginalSampleNormalizedForecast_bounds :
    let F := fixedSpatialOriginalSampleNormalizedForecast (rest := rest)
      B U basis S μ center A₁ A₂ hB lower width hδ sample
    (∀ y, ‖F y‖ ≤ 1) ∧
      LipschitzWith (fixedSpatialOriginalForecastLip B A₁ A₂ hδ) F ∧
      (∀ y, (density sample y : ℂ) =
        (((fixedSpatialOriginalForecastCap B A₂ hδ : ℝ) + 1 : ℝ) : ℂ) * F y) := by
  intro F
  have hb := fixedSpatialOriginalSampleForecastDensity_bounds B U basis hR hσ S μ center hrest
    A₁ A₂ hB lower width hδ hw hl sample hs
  let cap := fixedSpatialOriginalForecastCap B A₂ hδ
  have hpos : (0 : ℝ) < cap + 1 := by positivity
  have hden : ‖(((cap : ℝ) + 1 : ℝ) : ℂ)‖ = (cap : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ‖(density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (hb.1 y).1]
    exact (div_le_one hpos).mpr ((hb.1 y).2.trans (le_add_of_nonneg_right zero_le_one))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((density sample x : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ))
      ((density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ)) ≤ _
    rw [dist_eq_norm, ← sub_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, hden]
    exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_left cap.coe_nonneg)).trans
      (by simpa only [dist_eq_norm] using hb.2.dist_le_mul x y)
  · intro y
    change (density sample y : ℂ) = (((cap : ℝ) + 1 : ℝ) : ℂ) *
      ((density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem fixedSpatialOriginalForecast_uniform_budget
    {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {X : Type*} [Fintype X]
    (A₀ A₁ : (X → ℝ) ≃L[ℝ] (X → ℝ))
    {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ)
    (hδinv : δ⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (hjac : inverseJacobian A₁ ≤ Real.exp P)
    (hinverse : ‖A₀.symm.toContinuousLinearMap‖ ≤ Real.exp P) :
    (fixedSpatialOriginalForecastCap B A₁ hδ : ℝ) + 1 ≤
        Real.exp (forecastOriginalSmoothBudget m P) ∧
      (fixedSpatialOriginalForecastLip B A₀ A₁ hδ : ℝ) ≤
        Real.exp (forecastOriginalSmoothBudget m P) := by
  let Q := ((m : ℝ) + 2) * P + 4 * m + 8
  let E := P * (Q + 1)
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hlift := allocatedForecastAllAxisLift_budget B hP hδ hδinv haxes hblocks
  have hspCap : (fixedSpatialBlockDensityCap A₁ : ℝ) ≤ Real.exp P := by
    rw [fixedSpatialBlockDensityCap_eq]
    exact hjac
  have hJ0 : 0 ≤ inverseJacobian A₁ := by
    rw [← fixedSpatialBlockDensityCap_eq]
    positivity
  have hcount : (Fintype.card X : ℝ) ≤ Real.exp P :=
    hX.trans (by linarith [Real.add_one_le_exp P])
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hspLip : (fixedSpatialBlockDensityLipschitz A₀ A₁ : ℝ) ≤ Real.exp (3 * P + 1) := by
    rw [fixedSpatialBlockDensityLipschitz_eq]
    calc
      _ ≤ Real.exp 1 * Real.exp P * Real.exp P * Real.exp P := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hcap : (fixedSpatialOriginalForecastCap B A₁ hδ : ℝ) ≤ Real.exp (P + E) := by
    rw [fixedSpatialOriginalForecastCap, NNReal.coe_mul]
    exact (mul_le_mul hspCap hlift.1 (by positivity) (Real.exp_nonneg _)).trans_eq
      (Real.exp_add _ _).symm
  have hfirst : (allocatedForecastAllAxisLiftCap B hδ : ℝ) *
      fixedSpatialBlockDensityLipschitz A₀ A₁ ≤ Real.exp (E + 3 * P + 1) := by
    calc
      _ ≤ Real.exp E * Real.exp (3 * P + 1) :=
        mul_le_mul hlift.1 hspLip (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hsecond : (fixedSpatialBlockDensityCap A₁ : ℝ) *
      allocatedForecastAllAxisLiftLip B hδ ≤ Real.exp (E + 2 * P + 2 * Q + 1) := by
    calc
      _ ≤ Real.exp P * Real.exp (E + P + 2 * Q + 1) :=
        mul_le_mul hspCap hlift.2 (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlip : (fixedSpatialOriginalForecastLip B A₀ A₁ hδ : ℝ) ≤
      Real.exp (2 * E + 5 * P + 2 * Q + 3) := by
    have hh := add_le_exp_add_one (by positivity) (by positivity) hfirst hsecond
    rw [fixedSpatialOriginalForecastLip, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
    convert hh using 1
    congr 1
    ring
  have hbudget := forecastOriginalSmoothBudget_bounds m hP0
  have hcapBudget : P + E + 1 ≤ forecastOriginalSmoothBudget m P := by
    apply le_trans _ hbudget.2.1
    change P + E + 1 ≤ P * (2 * P + 1) + E + 1
    nlinarith [sq_nonneg P]
  have hlipBudget : 2 * E + 5 * P + 2 * Q + 3 ≤ forecastOriginalSmoothBudget m P := by
    apply le_trans _ hbudget.2.2
    change 2 * E + 5 * P + 2 * Q + 3 ≤
      2 * P * (2 * P + 1) + 2 * P * (Q + 1) + 2 * P + (4 * P + 2) + 2 * Q + 2
    dsimp only [E]
    nlinarith [sq_nonneg P]
  constructor
  · have hh := one_add_le_exp_succ (add_nonneg hP0 hE) hcap
    rw [add_comm 1] at hh
    exact hh.trans (Real.exp_le_exp.mpr hcapBudget)
  · exact hlip.trans (Real.exp_le_exp.mpr hlipBudget)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
  (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

noncomputable def fixedSpatialKernelOriginalForecastDensity (sample : Sample) : Domain → ℝ :=
  binaryDensity (fixedSpatialEmptyDensity (fixedSpatialKernelDensity e W L z h0 h1))
    (allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample))

noncomputable def fixedSpatialKernelOriginalForecastSource (sample : Sample) : Measure Domain :=
  ((unitBoxMeasure G).prod (unitBoxMeasure Input)).map
    (fun p => (fixedSpatialKernelMap W L z p.1,
      allocatedOriginalSampleLiftMap B U basis S lower width sample p.2))

local notation "A₀" => fixedSpatialKernelBlockEquiv e W L z false h0
local notation "A₁" => fixedSpatialKernelBlockEquiv e W L z true h1
local notation "spatial" => fixedSpatialEmptyDensity (fixedSpatialKernelDensity e W L z h0 h1)
local notation "liftDensity" => (fun sample => allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample))
local notation "density" => fixedSpatialKernelOriginalForecastDensity B U basis S e W L z h0 h1 hB lower width
local notation "source" => fixedSpatialKernelOriginalForecastSource B U basis S W L z lower width

variable {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

omit hR hσ [Fintype X] [DecidableEq X] in
theorem fixedSpatialKernelMap_measurable : Measurable (fixedSpatialKernelMap W L z) := by
  unfold fixedSpatialKernelMap
  fun_prop

omit hR hσ in
theorem fixedSpatialKernelEmptyDensity_image_law :
    (unitBoxMeasure G).map (fixedSpatialKernelMap W L z) = realDensityMeasure volume spatial := by
  have he : fixedSpatialKernelMap W L z =
      fixedSpatialEmptyCoordinates ∘ (fun t x => fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩) := rfl
  have hm : Measurable (fun t : G → ℝ => fun x : X =>
      fixedSpatialKernelMap W L z t ⟨x, .inl ()⟩) :=
    by unfold fixedSpatialKernelMap; fun_prop
  rw [he, ← Measure.map_map fixedSpatialEmptyCoordinates.continuous.measurable hm]
  rw [fixedSpatialKernelDensity_image_law e W L z h0 h1, fixedSpatialEmptyDensity_image_law]

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastSource_density :
    source sample = realDensityMeasure volume (density sample) := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hg := allocatedFixedPathLiftDensity_law_probability B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hglip := allocatedFixedPathLiftDensity_cap_lipschitz B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hf := fixedSpatialKernelDensity_bounds e W L z h0 h1
  have hf' := fixedSpatialEmptyDensity_bounds _ hf.1 hf.2
  unfold fixedSpatialKernelOriginalForecastSource
  change Measure.map (Prod.map (fixedSpatialKernelMap W L z)
    (allocatedOriginalSampleLiftMap B U basis S lower width sample))
    ((unitBoxMeasure G).prod (unitBoxMeasure Input)) = _
  rw [← Measure.map_prod_map _ _ (fixedSpatialKernelMap_measurable W L z)
    (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample)]
  rw [fixedSpatialKernelEmptyDensity_image_law e W L z h0 h1,
    allocatedOriginalSampleLiftMap_eq_fixedPath B U basis S lower width hR hσ sample, hg.1]
  exact binaryDensity_measure volume volume spatial (liftDensity sample)
    hf'.2.continuous.measurable hglip.2.continuous.measurable (fun y => (hf'.1 y).1)

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_probability_data :
    (∀ y, 0 ≤ density sample y) ∧ Integrable (density sample) ∧
      (∫ y, density sample y) = 1 := by
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hf := fixedSpatialKernelDensity_probability_density e W L z h0 h1
  have hf' := fixedSpatialEmptyDensity_probability_data _ hf.1 hf.2.1 hf.2.2
  have hg := allocatedFixedPathLiftDensity_law_probability B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  refine ⟨fun y => mul_nonneg (hf'.1 y.1) (hg.2.1 y.2),
    binaryDensity_integrable hf'.2.1 hg.2.2.1, ?_⟩
  change (∫ y, binaryDensity spatial (liftDensity sample) y ∂volume.prod volume) = 1
  rw [binaryDensity_mass, hf'.2.2, hg.2.2.2, one_mul]

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_bounds :
    (∀ y, density sample y ∈ Set.Icc (0 : ℝ) (fixedSpatialOriginalForecastCap B A₁ hδ)) ∧
      LipschitzWith (fixedSpatialOriginalForecastLip B A₀ A₁ hδ) (density sample) := by
  have hf := fixedSpatialKernelDensity_bounds e W L z h0 h1
  have hf' := fixedSpatialEmptyDensity_bounds _ hf.1 hf.2
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hg := allocatedFixedPathLiftDensity_cap_lipschitz B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hgcap : ∀ y, liftDensity sample y ∈ Set.Icc (0 : ℝ) (allocatedForecastAllAxisLiftCap B hδ) := by
    intro y
    exact ⟨(hg.1 y).1, (hg.1 y).2.trans (by
      exact_mod_cast allocatedFixedPathLift_prod_le_allAxis B short hδ)⟩
  have hglip := hg.2.weaken (allocatedFixedPathLift_lip_le_allAxis B short hδ)
  exact ⟨binaryDensity_cap spatial (liftDensity sample) _ _ hf'.1 hgcap,
    binaryDensity_lipschitz spatial (liftDensity sample) _ _ _ _ hf'.1 hgcap hf'.2 hglip⟩

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_bounds_of_det
    {H κ0 κ1 : ℝ} (hH : 0 ≤ H) (hκ0 : 0 < κ0) (hκ1 : 0 < κ1)
    (hentry : ∀ i j, |fixedSpatialKernelBlock e W L z false i j| ≤ H)
    (hdet0 : κ0 ≤ |(fixedSpatialKernelBlock e W L z false).det|)
    (hdet1 : κ1 ≤ |(fixedSpatialKernelBlock e W L z true).det|) :
    let Csp : ℝ≥0 := Real.toNNReal (κ1⁻¹)
    let Ksp : ℝ≥0 := 2 * (Fintype.card X : ℝ≥0) * Csp *
      Real.toNNReal (Fintype.card X * ((Fintype.card X).factorial *
        H ^ (Fintype.card X - 1) / κ0))
    (∀ y, density sample y ∈ Set.Icc (0 : ℝ)
      (Csp * allocatedForecastAllAxisLiftCap B hδ)) ∧
    LipschitzWith (allocatedForecastAllAxisLiftCap B hδ * Ksp +
      Csp * allocatedForecastAllAxisLiftLip B hδ) (density sample) := by
  intro Csp Ksp
  have hf := fixedSpatialKernelDensity_bounds_of_det e W L z h0 h1
    hH hκ0 hκ1 hentry hdet0 hdet1
  have hfcap : ∀ x, fixedSpatialKernelDensity e W L z h0 h1 x ∈ Set.Icc (0 : ℝ) Csp := by
    simpa only [Csp, Real.coe_toNNReal _ (inv_nonneg.mpr hκ1.le)] using hf.1
  have hf' := fixedSpatialEmptyDensity_bounds _ hfcap hf.2
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hg := allocatedFixedPathLiftDensity_cap_lipschitz B short R σ
    (fun j => (hR j).ne') hB lower width hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr
  have hgcap : ∀ y, liftDensity sample y ∈ Set.Icc (0 : ℝ) (allocatedForecastAllAxisLiftCap B hδ) := by
    intro y
    exact ⟨(hg.1 y).1, (hg.1 y).2.trans (by
      exact_mod_cast allocatedFixedPathLift_prod_le_allAxis B short hδ)⟩
  have hglip := hg.2.weaken (allocatedFixedPathLift_lip_le_allAxis B short hδ)
  exact ⟨binaryDensity_cap spatial (liftDensity sample) _ _ hf'.1 hgcap,
    binaryDensity_lipschitz spatial (liftDensity sample) _ _ _ _ hf'.1 hgcap hf'.2 hglip⟩

omit hR hσ [Fintype X] [DecidableEq X] in
theorem fixedSpatialKernelOriginalForecastSource_probability :
    IsProbabilityMeasure (source sample) := by
  unfold fixedSpatialKernelOriginalForecastSource
  infer_instance

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ p, φ (fixedSpatialKernelMap W L z p.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)
        ∂(unitBoxMeasure G).prod (unitBoxMeasure Input) := by
  rw [← fixedSpatialKernelOriginalForecastSource_density B U basis hR hσ S e W L z h0 h1
    hB lower width hδ hw hl sample hs]
  apply integral_map _ hφ.aestronglyMeasurable
  exact (((fixedSpatialKernelMap_measurable W L z).comp measurable_fst).prodMk
    ((allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample).comp
      measurable_snd)).aemeasurable

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

theorem fixedSpatialKernelOriginalForecastDensity_iterated_test_integral
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
    (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : Active, B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (φ : Domain → ℂ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    (∫ y, φ y ∂realDensityMeasure volume
      (fixedSpatialKernelOriginalForecastDensity B U basis S e W L z h0 h1 hB lower width sample)) =
      ∫ k, ∫ v, φ (fixedSpatialKernelMap W L z k,
        allocatedOriginalSampleLiftMap B U basis S lower width sample v)
        ∂unitBoxMeasure Input ∂unitBoxMeasure G := by
  rw [fixedSpatialKernelOriginalForecastDensity_test_integral B U basis hR hσ S
    e W L z h0 h1 hB lower width hδ hw hl sample hs φ hφ]
  apply integral_prod
  refine ⟨?_, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun p => hbound _))⟩
  exact (hφ.comp (((fixedSpatialKernelMap_measurable W L z).comp measurable_fst).prodMk
    ((allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lower width sample).comp
      measurable_snd))).aestronglyMeasurable

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
  (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "A₀" => fixedSpatialKernelBlockEquiv e W L z false h0
local notation "A₁" => fixedSpatialKernelBlockEquiv e W L z true h1
local notation "density" => fixedSpatialKernelOriginalForecastDensity B U basis S e W L z h0 h1 hB lower width

variable {δ : ℝ} (hδ : 0 < δ)

noncomputable def fixedSpatialKernelOriginalNormalizedForecast
    (sample : Sample) (y : Domain) : ℂ :=
  (density sample y : ℂ) / (((fixedSpatialOriginalForecastCap B A₁ hδ : ℝ) + 1 : ℝ) : ℂ)

variable (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

local notation "normalized" => fixedSpatialKernelOriginalNormalizedForecast
  B U basis S e W L z h0 h1 hB lower width hδ sample

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalNormalizedForecast_bounds :
    (∀ y, ‖normalized y‖ ≤ 1) ∧
      LipschitzWith (fixedSpatialOriginalForecastLip B A₀ A₁ hδ) normalized ∧
      (∀ y, (density sample y : ℂ) =
        (((fixedSpatialOriginalForecastCap B A₁ hδ : ℝ) + 1 : ℝ) : ℂ) * normalized y) := by
  have hb := fixedSpatialKernelOriginalForecastDensity_bounds B U basis hR hσ S e W L z h0 h1
    hB lower width hδ hw hl sample hs
  let cap := fixedSpatialOriginalForecastCap B A₁ hδ
  have hpos : (0 : ℝ) < cap + 1 := by positivity
  have hden : ‖(((cap : ℝ) + 1 : ℝ) : ℂ)‖ = (cap : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ‖(density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (hb.1 y).1]
    exact (div_le_one hpos).mpr ((hb.1 y).2.trans (le_add_of_nonneg_right zero_le_one))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((density sample x : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ))
      ((density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ)) ≤ _
    rw [dist_eq_norm, ← sub_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, hden]
    exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_left cap.coe_nonneg)).trans
      (by simpa only [dist_eq_norm] using hb.2.dist_le_mul x y)
  · intro y
    change (density sample y : ℂ) = (((cap : ℝ) + 1 : ℝ) : ℂ) *
      ((density sample y : ℂ) / (((cap : ℝ) + 1 : ℝ) : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_weighted_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) :
    (∫ y, (density sample y : ℂ) * φ y) =
      ∫ p, φ (fixedSpatialKernelMap W L z p.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)
        ∂(unitBoxMeasure G).prod (unitBoxMeasure Input) := by
  have hb := fixedSpatialKernelOriginalForecastDensity_bounds B U basis hR hσ S e W L z h0 h1
    hB lower width hδ hw hl sample hs
  rw [← realDensityMeasure_integral_complex volume (density sample)
    hb.2.continuous.measurable (fun y => (hb.1 y).1) φ]
  exact fixedSpatialKernelOriginalForecastDensity_test_integral B U basis hR hσ S e W L z h0 h1
    hB lower width hδ hw hl sample hs φ hφ

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalNormalizedForecast_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) :
    (((fixedSpatialOriginalForecastCap B A₁ hδ : ℝ) + 1 : ℝ) : ℂ) *
      (∫ y, normalized y * φ y) =
      ∫ p, φ (fixedSpatialKernelMap W L z p.1,
        allocatedOriginalSampleLiftMap B U basis S lower width sample p.2)
        ∂(unitBoxMeasure G).prod (unitBoxMeasure Input) := by
  have hb := fixedSpatialKernelOriginalNormalizedForecast_bounds B U basis hR hσ S e W L z h0 h1
    hB lower width hδ hw hl sample hs
  rw [← integral_const_mul]
  calc
    _ = ∫ y, (density sample y : ℂ) * φ y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun y => by
        dsimp only
        rw [← mul_assoc, ← hb.2.2 y])
    _ = _ := fixedSpatialKernelOriginalForecastDensity_weighted_test_integral
      B U basis hR hσ S e W L z h0 h1 hB lower width hδ hw hl sample hs φ hφ

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [DecidableEq X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
  (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "density" => fixedSpatialKernelOriginalForecastDensity B U basis S e W L z h0 h1 hB lower width

variable {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_zero_of_active_norm_gt_two
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (y : Domain) (hy : 2 < ‖y.2‖) : density sample y = 0 := by
  classical
  have hr := allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs
  have hg := allocatedFixedPathLiftDensity_zero_off_ball B short R σ
    (fun j => (hR j).ne') hB lower width hwidth hamin hδ
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample) hr y.2 hy
  change _ * allocatedFixedPathLiftDensity B short R σ hB lower width (noise sample) y.2 = 0
  rw [hg, mul_zero]

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_zero_of_norm_gt_two
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) (y : Domain) (hy : 2 < ‖y‖) : density sample y = 0 := by
  rcases (lt_max_iff.mp hy) with hsp | hactive
  · have hf := fixedSpatialEmptyDensity_zero_outside
      (fixedSpatialKernelDensity e W L z h0 h1)
      (fixedSpatialKernelDensity_zero_of_norm_gt_two e W L z h0 h1 hW hL hsize hz)
      y.1 hsp
    change fixedSpatialEmptyDensity (fixedSpatialKernelDensity e W L z h0 h1) y.1 * _ = 0
    rw [hf, zero_mul]
  · exact fixedSpatialKernelOriginalForecastDensity_zero_of_active_norm_gt_two B U basis hR hσ S
      e W L z h0 h1 hB lower width hδ hw hl sample hs hwidth y hactive

include hR hσ hδ hw hl hs in
theorem fixedSpatialKernelOriginalForecastDensity_compact
    (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) : HasCompactSupport (density sample) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Domain) 2)
  intro y hy
  apply fixedSpatialKernelOriginalForecastDensity_zero_of_norm_gt_two B U basis hR hσ S
    e W L z h0 h1 hB lower width hδ hw hl sample hs hwidth hW hL hsize hz y
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (lowerG widthG : G → ℝ)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
  (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
variable (hwG : ∀ g, widthG g ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lowerP widthP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "frame" => fixedSpatialKernelSliceFrame W L z lowerG widthG
local notation "h0slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lowerG widthG false h0 hwG
local notation "h1slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lowerG widthG true h1 hwG
local notation "A₀" => fixedSpatialKernelBlockEquiv e W L frame false h0slice
local notation "A₁" => fixedSpatialKernelBlockEquiv e W L frame true h1slice

noncomputable def fixedSpatialKernelSliceOriginalForecastDensity (sample : Sample) : Domain → ℝ :=
  fixedSpatialKernelOriginalForecastDensity B U basis S e W L frame h0slice h1slice
    hB lowerP widthP sample

local notation "density" => fixedSpatialKernelSliceOriginalForecastDensity B U basis S e W L z
  lowerG widthG h0 h1 hwG hB lowerP widthP

variable {δP : ℝ} (hδP : 0 < δP)
  (hwP : ∀ a p, δP ≤ widthP a p) (hlP : ∀ a p, 0 ≤ lowerP a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_image_law :
    ((unitBoxMeasure G).prod (unitBoxMeasure Input)).map
      (fun p => (fixedSpatialKernelMap W L z (fun g => lowerG g + widthG g * p.1 g),
        allocatedOriginalSampleLiftMap B U basis S lowerP widthP sample p.2)) =
      realDensityMeasure volume (density sample) := by
  simpa only [fixedSpatialKernelOriginalForecastSource, fixedSpatialKernelMap_slice,
    fixedSpatialKernelSliceOriginalForecastDensity] using
    (fixedSpatialKernelOriginalForecastSource_density B U basis hR hσ S
      e W L frame h0slice h1slice hB lowerP widthP hδP hwP hlP sample hs)

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_probability_data :
    (∀ y, 0 ≤ density sample y) ∧ Integrable (density sample) ∧
      (∫ y, density sample y) = 1 :=
  fixedSpatialKernelOriginalForecastDensity_probability_data B U basis hR hσ S
    e W L frame h0slice h1slice hB lowerP widthP hδP hwP hlP sample hs

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_bounds :
    (∀ y, density sample y ∈ Set.Icc (0 : ℝ) (fixedSpatialOriginalForecastCap B A₁ hδP)) ∧
      LipschitzWith (fixedSpatialOriginalForecastLip B A₀ A₁ hδP) (density sample) :=
  fixedSpatialKernelOriginalForecastDensity_bounds B U basis hR hσ S
    e W L frame h0slice h1slice hB lowerP widthP hδP hwP hlP sample hs

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ p, φ (fixedSpatialKernelMap W L z (fun g => lowerG g + widthG g * p.1 g),
        allocatedOriginalSampleLiftMap B U basis S lowerP widthP sample p.2)
        ∂(unitBoxMeasure G).prod (unitBoxMeasure Input) := by
  simpa only [fixedSpatialKernelMap_slice, fixedSpatialKernelSliceOriginalForecastDensity] using
    (fixedSpatialKernelOriginalForecastDensity_test_integral B U basis hR hσ S
      e W L frame h0slice h1slice hB lowerP widthP hδP hwP hlP sample hs φ hφ)

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_zero_of_active_norm_gt_two
    (hwidthP : ∀ a p, |lowerP a p| + |widthP a p| ≤ 1)
    (y : Domain) (hy : 2 < ‖y.2‖) : density sample y = 0 :=
  fixedSpatialKernelOriginalForecastDensity_zero_of_active_norm_gt_two B U basis hR hσ S
    e W L frame h0slice h1slice hB lowerP widthP hδP hwP hlP sample hs hwidthP y hy

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_zero_of_norm_gt_two
    (hwidthP : ∀ a p, |lowerP a p| + |widthP a p| ≤ 1)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) (hlG : ∀ g, 0 ≤ lowerG g) (hwG0 : ∀ g, 0 ≤ widthG g)
    (hcontained : ∀ g, lowerG g + widthG g ≤ 1)
    (y : Domain) (hy : 2 < ‖y‖) : density sample y = 0 := by
  rcases lt_max_iff.mp hy with hsp | hactive
  · have hf := fixedSpatialEmptyDensity_zero_outside
      (fixedSpatialKernelSliceDensity e W L z lowerG widthG h0 h1 hwG)
      (fixedSpatialKernelSliceDensity_zero_of_norm_gt_two e W L z lowerG widthG h0 h1 hwG
        hW hL hsize hz hlG hwG0 hcontained) y.1 hsp
    change fixedSpatialEmptyDensity
      (fixedSpatialKernelSliceDensity e W L z lowerG widthG h0 h1 hwG) y.1 * _ = 0
    rw [hf, zero_mul]
  · exact fixedSpatialKernelSliceOriginalForecastDensity_zero_of_active_norm_gt_two
      B U basis hR hσ S e W L z lowerG widthG h0 h1 hwG hB lowerP widthP
      hδP hwP hlP sample hs hwidthP y hactive

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelSliceOriginalForecastDensity_compact
    (hwidthP : ∀ a p, |lowerP a p| + |widthP a p| ≤ 1)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hsize : (Fintype.card G : ℝ) * L ≤ W)
    (hz : ∀ a, |z a| ≤ 1) (hlG : ∀ g, 0 ≤ lowerG g) (hwG0 : ∀ g, 0 ≤ widthG g)
    (hcontained : ∀ g, lowerG g + widthG g ≤ 1) : HasCompactSupport (density sample) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Domain) 2)
  intro y hy
  apply fixedSpatialKernelSliceOriginalForecastDensity_zero_of_norm_gt_two
    B U basis hR hσ S e W L z lowerG widthG h0 h1 hwG hB lowerP widthP
    hδP hwP hlP sample hs hwidthP hW hL hsize hz hlG hwG0 hcontained y
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem fixedSpatialKernelProgression_width_pos {S H : ℕ} {step : ℤ}
    (hS : 0 < S) (hstep : 0 < step) (hH : 2 ≤ H) :
    (0 : ℝ) < (step : ℝ) * ((H - 1 : ℕ) : ℝ) / S := by
  apply div_pos
  · apply mul_pos
    · exact_mod_cast hstep
    · exact_mod_cast (show 0 < H - 1 by omega)
  · exact_mod_cast hS

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

variable (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
variable (start : G → ℤ) (step : ℤ) (H : G → ℕ)
variable (hstep : 0 < step) (hH : ∀ g, 2 ≤ H g)
local notation "lowerG" => (fun g => (start g : ℝ) / S.value)
local notation "widthG" => (fun g => (step : ℝ) * ((H g - 1 : ℕ) : ℝ) / S.value)
variable (h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0)
  (h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0)
local notation "hwG" => (fun g => ne_of_gt (fixedSpatialKernelProgression_width_pos S.positive hstep (hH g)))
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lowerP widthP : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

local notation "frame" => fixedSpatialKernelSliceFrame W L z lowerG widthG
local notation "h0slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lowerG widthG false h0 hwG
local notation "h1slice" => fixedSpatialKernelBlock_slice_det_ne_zero e W L z lowerG widthG true h1 hwG
local notation "A₀" => fixedSpatialKernelBlockEquiv e W L frame false h0slice
local notation "A₁" => fixedSpatialKernelBlockEquiv e W L frame true h1slice

local notation "density" => fixedSpatialKernelSliceOriginalForecastDensity B U basis S e W L z
  lowerG widthG h0 h1 hwG hB lowerP widthP

variable {δP : ℝ} (hδP : 0 < δP)
  (hwP : ∀ a p, δP ≤ widthP a p) (hlP : ∀ a p, 0 ≤ lowerP a p)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
  (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
    (allocatedLayerWidths B U basis S j)
    (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelProgressionForecastDensity_iterated_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ k, ∫ v, φ (fixedSpatialKernelMap W L z
        (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value),
        allocatedOriginalSampleLiftMap B U basis S lowerP widthP sample v)
        ∂unitBoxMeasure Input ∂unitBoxMeasure G := by
  rw [fixedSpatialKernelSliceOriginalForecastDensity_test_integral B U basis hR hσ S
    e W L z lowerG widthG h0 h1 hwG hB lowerP widthP hδP hwP hlP sample hs φ hφ]
  have hparam (k : G → ℝ) :
      (fun g => lowerG g + widthG g * k g) =
      (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value) := by
    funext g
    dsimp only
    ring
  simp_rw [hparam]
  apply integral_prod
  refine ⟨?_, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun p => hbound _))⟩
  apply Measurable.aestronglyMeasurable
  apply hφ.comp
  apply Measurable.prodMk
  · unfold fixedSpatialKernelMap
    fun_prop
  · exact (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lowerP widthP sample).comp
      measurable_snd

include hR hσ hδP hwP hlP hs in
theorem fixedSpatialKernelProgressionForecastDensity_scalarCube_iterated_test_integral
    (φ : Domain → ℂ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    (∫ y, φ y ∂realDensityMeasure volume (density sample)) =
      ∫ k, ∫ v, φ (fixedSpatialKernelMap W L z
        (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g none) / S.value),
        allocatedOriginalSampleLiftMap B U basis S lowerP widthP sample v)
        ∂unitBoxMeasure Input ∂scalarCubeProductMeasure G Empty := by
  rw [fixedSpatialKernelProgressionForecastDensity_iterated_test_integral
    B U basis hR hσ S e W L z start step H hstep hH h0 h1 hB lowerP widthP
    hδP hwP hlP sample hs φ hφ hbound]
  let F := fun (k : G → ℝ) (v : Input → ℝ) => φ (fixedSpatialKernelMap W L z
    (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value),
    allocatedOriginalSampleLiftMap B U basis S lowerP widthP sample v)
  have hF : Measurable (Function.uncurry F) := by
    apply hφ.comp
    apply Measurable.prodMk
    · unfold fixedSpatialKernelMap
      fun_prop
    · exact (allocatedOriginalSampleLiftMap_fixed_measurable B U basis S lowerP widthP sample).comp
        measurable_snd
  have hm : Measurable (fun k : G → Option Empty → ℝ => fun g => k g none) := by fun_prop
  change (∫ k, ∫ v, F k v ∂unitBoxMeasure Input ∂unitBoxMeasure G) = _
  rw [← scalarCubeProductMeasure_empty_map G]
  exact integral_map hm.aemeasurable hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedFixedPathSlicedKernelResidueRiemann
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

include hR hσ in
theorem allocatedOriginalSampleFullSlice_residue_riemann (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H M : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Input → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).mean
        (fun z => φ (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  classical
  intro lower width K
  let F := allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1) sample
  let project := fun x : Input → Option Empty → ℝ => fun j => x j none
  have hproj : LipschitzWith 1 project := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact (dist_le_pi_dist (x j) (y j) none).trans (dist_le_pi_dist x y j)
  have hball : Set.MapsTo project (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    exact (norm_le_pi_norm (x j) none).trans ((norm_le_pi_norm x j).trans hx)
  have hF := allocatedOriginalSampleFullSliceMap_supported_lipschitzOn B U basis hR hσ S x u sample hs
    (fun _ _ => 0) (fun _ _ => 1) (by intro _ _; norm_num) ht hσbound
  have htest : LipschitzOnWith K (fun x => φ (F (project x))) (Metric.closedBall 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      _ ≤ Kφ * dist (F (project x)) (F (project y)) := hφ.dist_le_mul _ _
      _ ≤ Kφ * ((allocatedOriginalSampleFullSliceLip B U basis S t : ℝ) *
          dist (project x) (project y)) :=
        mul_le_mul_of_nonneg_left (hF.dist_le_mul _ (hball hx) _ (hball hy)) Kφ.coe_nonneg
      _ ≤ Kφ * ((allocatedOriginalSampleFullSliceLip B U basis S t : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa using hproj.dist_le_mul x y)
            (allocatedOriginalSampleFullSliceLip B U basis S t).coe_nonneg) Kφ.coe_nonneg
      _ = K * dist x y := by simp only [K, NNReal.coe_mul, mul_assoc]
  have he := progressionTuple_residue_riemann_on_box (fun _ : Input => S.value)
    step H M c (fun _ => S.positive) hstep hH hδ hsubset hdense modulus residue hm hmM
    (fun j => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j)
    (fun j => by simpa only [Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one]
      using hsmall j) hε hmesh (fun x => φ (F (project x))) htest zero_le_one
    (fun x _ => hφone _)
  have hid (z : Input → Option Empty → ℝ) :
      F (project (affineCubeTuple (fun j => (c j : ℝ) / S.value)
        (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / S.value) z)) =
      allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample (project z) := by
    exact allocatedOriginalSampleFullSliceMap_affine B U basis S x u sample lower width (project z)
  simp_rw [hid] at he
  have hmeas : Measurable (fun y =>
      φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)) :=
    hφ.continuous.measurable.comp
      (allocatedOriginalSampleFullSliceMap_measurable B U basis S x u lower width sample)
  rw [scalarCubeProductMeasure_empty_integral Input _ hmeas] at he
  simpa only [F, project, ite_true, Measure.real, scalarCubeDomain_empty_volume,
    ENNReal.toReal_one, mul_one, div_one] using he

include hR hσ in
theorem allocatedOriginalSampleFullSlice_full_residue_real_riemann
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (hS : 2 ≤ S.value) (q : ℕ) (hq : 0 < q)
    (residue : Input → Option Empty → ZMod q)
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (Output → ℝ) → ℝ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    |(principalResidueWeights (fun a : Active => B a.val) (fun a : Active => degree a.val)
        (fun _ => S.value) (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).mean
        (fun v => φ (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input| ≤
      (2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value) := by
  classical
  intro lower width K
  have he := allocatedOriginalSampleFullSlice_residue_riemann B U basis hR hσ S x u
    sample hs ht hσbound (fun _ => 1) (fun _ => S.value) (fun _ => q) (fun _ => 0)
    (fun _ => Nat.zero_lt_one) (fun _ => hS) (δ := 1) zero_lt_one
    (fun _ => fullIntervalProgression_subset S.value)
    (fun _ => by simp only [Nat.cast_one, fullIntervalProgression_card, one_mul, le_refl])
    (fun _ _ => q) residue (fun _ _ => hq) (fun _ _ => le_rfl)
    (fun _ => hsize) (fun _ => hsmall)
    (ε := 1 / S.value) (by positivity) (fun _ => by simp only [Nat.cast_one, le_refl])
    φ hφ hφone
  simpa only [principalResidueWeights, Int.cast_zero, Nat.cast_one, zero_add,
    one_mul, zero_div, lower, width, K] using he

include hR hσ in
theorem allocatedOriginalSampleFullSlice_full_residue_complex_riemann
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (hS : 2 ≤ S.value) (q : ℕ) (hq : 0 < q)
    (residue : Input → Option Empty → ZMod q)
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(principalResidueWeights (fun a : Active => B a.val) (fun a : Active => degree a.val)
        (fun _ => S.value) (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
        (fun v => φ (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
  classical
  intro lower width K
  let p := (principalResidueWeights (fun a : Active => B a.val) (fun a : Active => degree a.val)
        (fun _ => S.value) (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize))
  let F := allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1) sample
  let g := fun y => φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
  have hig : Integrable g (unitBoxMeasure Input) :=
    ⟨(hφ.continuous.measurable.comp
      (allocatedOriginalSampleFullSliceMap_measurable B U basis S x u lower width sample)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun y => hφone _))⟩
  have hφre : LipschitzWith Kφ (fun y => (φ y).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul v w)
  have hφim : LipschitzWith Kφ (fun y => (φ y).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul v w)
  have hre := allocatedOriginalSampleFullSlice_full_residue_real_riemann B U basis hR hσ S x u
    sample hs ht hσbound hS q hq residue hsize hsmall (fun y => (φ y).re) hφre
    (fun y => (Complex.abs_re_le_norm _).trans (hφone y))
  have him := allocatedOriginalSampleFullSlice_full_residue_real_riemann B U basis hR hσ S x u
    sample hs ht hσbound hS q hq residue hsize hsmall (fun y => (φ y).im) hφim
    (fun y => (Complex.abs_im_le_norm _).trans (hφone y))
  have hgre : (∫ y, g y ∂unitBoxMeasure Input).re = ∫ y, (g y).re ∂unitBoxMeasure Input := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hig).symm
  have hgim : (∫ y, g y ∂unitBoxMeasure Input).im = ∫ y, (g y).im ∂unitBoxMeasure Input := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hig).symm
  change ‖p.complexMean (fun v => φ (F (fun j => (v j none : ℝ) / S.value))) -
    ∫ y, g y ∂unitBoxMeasure Input‖ ≤ _
  calc
    _ ≤ |(p.complexMean (fun v => φ (F (fun j => (v j none : ℝ) / S.value))) -
        ∫ y, g y ∂unitBoxMeasure Input).re| +
      |(p.complexMean (fun v => φ (F (fun j => (v j none : ℝ) / S.value))) -
        ∫ y, g y ∂unitBoxMeasure Input).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
      apply add_le_add
      · rw [Complex.sub_re, FiniteProbabilityWeights.complexMean_re, hgre]
        exact hre
      · rw [Complex.sub_im, FiniteProbabilityWeights.complexMean_im, hgim]
        exact him
    _ = _ := by ring

include hR hσ in
theorem allocatedOriginalSample_full_residue_perturbed_riemann
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (hS : 2 ≤ S.value) (q : ℕ) (hq : 0 < q)
    (residue : Input → Option Empty → ZMod q)
    (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (φ : (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(principalResidueWeights (fun a : Active => B a.val) (fun a : Active => degree a.val)
        (fun _ => S.value) (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize)).complexMean
        (fun v => φ (fun o =>
          MvPolynomial.eval (allocatedOriginalSampleSliceInput B U basis S x u
            (fun _ _ => 0) (fun _ _ => 1) (fun j => (v j none : ℝ) / S.value))
            (monomialArrayPolynomial Subtype.val
              (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val)) / R o.1.val.1)) -
      ∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
        ∂unitBoxMeasure Input‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η := by
  classical
  intro lower width K
  have hSreal : (2 : ℝ) ≤ S.value := by exact_mod_cast hS
  have hSpos : (0 : ℝ) < S.value := by exact_mod_cast S.positive
  have hw0 : 0 ≤ ((S.value : ℝ) - 1) / S.value :=
    div_nonneg (by linarith) hSpos.le
  have hw1 : ((S.value : ℝ) - 1) / S.value ≤ 1 := by
    apply (div_le_one hSpos).mpr
    linarith
  have hw2 : (1 / 2 : ℝ) ≤ ((S.value : ℝ) - 1) / S.value := by
    apply (le_div_iff₀ hSpos).mpr
    linarith
  have hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1 := by
    intro a p
    simpa only [lower, width, abs_zero, zero_add, abs_of_nonneg hw0] using hw1
  have hp := allocatedOriginalSample_slice_complex_perturbation B U basis hR hσ S x u lower width
    sample hs hwidth b (δ := 1 / 2) (by norm_num) (by norm_num) hη
    (fun _ _ => hw2) (fun _ _ => le_rfl) A hA ht hσbound htail φ hφ.continuous.measurable hφone
  have hq' := allocatedOriginalSampleFullSlice_full_residue_complex_riemann
    B U basis hR hσ S x u sample hs ht hσbound hS q hq residue hsize hsmall φ hφ hφone
  let p := (principalResidueWeights (fun a : Active => B a.val) (fun a : Active => degree a.val)
        (fun _ => S.value) (fun _ => S.positive) q hq residue
        (fun _ => by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize))
  let f := fun (v : Input → IntegerScalarCubeBox Empty S.value) => φ (allocatedOriginalSampleFullSliceMap B U basis S x u
    (fun _ _ => 0) (fun _ _ => 1) sample (fun j => (v j none : ℝ) / S.value))
  have he : ‖p.complexMean f -
      ∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y) ∂unitBoxMeasure Input‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η := by
    calc
      _ ≤ ‖p.complexMean f -
          ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y) ∂unitBoxMeasure Input‖ +
        ‖(∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y) ∂unitBoxMeasure Input) -
          ∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y) ∂unitBoxMeasure Input‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add hq' (by simpa only [norm_sub_rev] using hp)
  have hmap : allocatedOriginalSampleFullSliceMap B U basis S x u
      (fun _ _ => 0) (fun _ _ => 1) sample = fun y o =>
        MvPolynomial.eval (allocatedOriginalSampleSliceInput B U basis S x u
          (fun _ _ => 0) (fun _ _ => 1) y)
          (monomialArrayPolynomial Subtype.val
            (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val)) / R o.1.val.1 := by
    funext y o
    exact allocatedOriginalSampleFullSliceMap_eq_eval B U basis S x u
      (fun _ _ => 0) (fun _ _ => 1) sample y o
  simpa only [p, f, hmap] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)

omit hR hσ [DecidableEq G] in
theorem allocatedFixedSpatialKernelMap_lipschitz
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1) :
    LipschitzWith 1 (fixedSpatialKernelMap budget (S.value : ℝ) z) := by
  apply (fixedSpatialKernelMap_lipschitz budget (S.value : ℝ) z hz).weaken
  change (Fintype.card G : ℝ) * ‖(S.value : ℝ) / (1 + budget)‖ ≤ 1
  simpa only [Real.norm_eq_abs] using allocatedKernelSlowBudget_abs_le_one B U basis S

omit hR hσ in
theorem allocatedFixedPath_kernel_residue_riemann
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (sample : Sample)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ r, LipschitzWith Kφ (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)).complexMean
        (fun x => ∫ v, φ (fun g => ((x g none : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input) -
      (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun r =>
        ∫ k, ∫ v, φ r (fixedSpatialKernelMap budget (S.value : ℝ) z k,
          allocatedOriginalSampleLiftMap B U basis S lower width sample v)
          ∂unitBoxMeasure Input ∂unitBoxMeasure G)‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  let F := fun (r : G → ZMod q) (k : G → ℝ) =>
    ∫ v, φ r (fixedSpatialKernelMap budget (S.value : ℝ) z k,
      allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input
  have hF (r : G → ZMod q) : LipschitzWith Kφ (F r) := by
    simpa only [mul_one, Function.comp_def, F] using
      (allocatedOriginalSampleForecastPartial_lipschitz B U basis S lower width sample
        (φ r) (hφ r) (hbound r)).comp
          (allocatedFixedSpatialKernelMap_lipschitz B U basis S z hz)
  have hFb (r : G → ZMod q) (k : G → ℝ) : ‖F r k‖ ≤ 1 :=
    allocatedOriginalSampleForecastPartial_norm_le B U basis S lower width sample
      (φ r) (hbound r) _
  have hproject : LipschitzWith 1 (fun k : G → Option Empty → ℝ => fun g => k g none) := by
    apply LipschitzWith.of_dist_le_mul
    intro k l
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro g
    exact (dist_le_pi_dist (k g) (l g) none).trans (dist_le_pi_dist k l g)
  have he := originalKernel_residue_slow_quadrature S.value q S.positive (NeZero.pos q) hsize
    (by simpa only [Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one] using hsmall)
    (fun r k => F r (fun g => k g none))
    (fun r => by simpa only [mul_one, Function.comp_def] using (hF r).comp hproject)
    (fun r k => hFb r _)
  have hid (r : G → ZMod q) :
      (∫ k, F r (fun g => k g none) ∂scalarCubeProductMeasure G Empty) =
        ∫ k, F r k ∂unitBoxMeasure G := by
    rw [← scalarCubeProductMeasure_empty_map G]
    exact (integral_map (by fun_prop : Measurable (fun k : G → Option Empty → ℝ => fun g => k g none)).aemeasurable
      (hF r).continuous.measurable.aestronglyMeasurable).symm
  simpa only [F, hid, FiniteProbabilityWeights.uniform_complexMean, Measure.real,
    scalarCubeDomain_empty_volume, ENNReal.toReal_one, div_one] using he

include hR hσ in
theorem allocatedFixedPath_joint_residue_riemann
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (u : PrincipalAxisTuples (α := Empty)
      (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → (Input → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG rA, LipschitzWith Kφ (φ rG rA))
    (hbound : ∀ rG rA y, ‖φ rG rA y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let active := FiniteProbabilityWeights.pi (fun _ : Input => integerScalarCubeWeights Empty S.value S.positive)
    ‖kernel.complexMean (fun x => active.complexMean (fun v =>
        φ (fun g => ((x g none : ℤ) : ZMod q)) (fun j => ((v j none : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => (v j none : ℝ) / S.value)))) -
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ k, ∫ v, φ rG rA (fixedSpatialKernelMap budget (S.value : ℝ) z k,
            allocatedOriginalSampleLiftMap B U basis S lower width sample v)
            ∂unitBoxMeasure Input ∂unitBoxMeasure G))‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  classical
  intro lower width K kernel active
  let residues := FiniteProbabilityWeights.uniform (Input → ZMod q)
  let E := 2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
    ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η
  let EA := (Fintype.card Input : ℝ) * ((q : ℝ) / S.value) + E
  let EG := (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
    (Fintype.card G * ((q : ℝ) / S.value))
  let value := fun (x : G → IntegerScalarCubeBox Empty S.value) (rA : Input → ZMod q)
      (v : Input → IntegerScalarCubeBox Empty S.value) =>
    φ (fun g => ((x g none : ℤ) : ZMod q)) rA
      (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
        allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => (v j none : ℝ) / S.value))
  let reference := fun (x : G → IntegerScalarCubeBox Empty S.value) (rA : Input → ZMod q) =>
    ∫ v, φ (fun g => ((x g none : ℤ) : ZMod q)) rA
      (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
        allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input
  let conditioned := fun rA : Input → ZMod q =>
    FiniteProbabilityWeights.pi (fun j : Input => scalarCubeResidueWeights Empty S.value q S.positive
      (fun _ => q) (fun _ => rA j) (fun _ => NeZero.pos q) (fun _ => le_rfl)
      (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize))
  have hcond (x : G → IntegerScalarCubeBox Empty S.value) (rA : Input → ZMod q) :
      ‖(conditioned rA).complexMean (value x rA) - reference x rA‖ ≤ E := by
    let test := fun w : Output → ℝ => φ (fun g => ((x g none : ℤ) : ZMod q)) rA
      (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value), w)
    have htest : LipschitzWith Kφ test := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      simpa only [test, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
        (hφ (fun g => ((x g none : ℤ) : ZMod q)) rA).dist_le_mul
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value), v)
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value), w)
    have he := allocatedOriginalSample_full_residue_perturbed_riemann B U basis hR hσ S x u
      sample hs ht hσbound hS q (NeZero.pos q) (fun j _ => rA j) hsize hsmall b hη A hA htail
      test htest (fun w => hbound _ _ _)
    have hmap : allocatedOriginalSampleFullSliceMap B U basis S x u
        (fun _ _ => 0) (fun _ _ => 1) sample = fun y o =>
          MvPolynomial.eval (allocatedOriginalSampleSliceInput B U basis S x u
            (fun _ _ => 0) (fun _ _ => 1) y)
            (monomialArrayPolynomial Subtype.val
              (allocatedSampleNormalizedCoefficients B U basis S sample o.1.val)) / R o.1.val.1 := by
      funext y o
      exact allocatedOriginalSampleFullSliceMap_eq_eval B U basis S x u
        (fun _ _ => 0) (fun _ _ => 1) sample y o
    simpa only [conditioned, value, reference, E, K, lower, width, test,
      principalResidueWeights, hmap] using he
  have hprincipal (x : G → IntegerScalarCubeBox Empty S.value) :
      ‖active.complexMean (fun v => value x (fun j => ((v j none : ℤ) : ZMod q)) v) -
        residues.complexMean (reference x)‖ ≤ EA := by
    have hmix := integerScalarCubeWeights_empty_pi_uniform_residue_error
      S.value q S.positive (NeZero.pos q) hsize (value x) (fun rA v => hbound _ _ _)
    have havg : ‖residues.complexMean (fun rA => (conditioned rA).complexMean (value x rA)) -
        residues.complexMean (reference x)‖ ≤ E :=
      (residues.norm_complexMean_sub_le _ _ (fun _ => E) (fun rA _ => hcond x rA)).trans_eq
        (residues.mean_const E)
    have hmix' : ‖active.complexMean (fun v => value x (fun j => ((v j none : ℤ) : ZMod q)) v) -
        residues.complexMean (fun rA => (conditioned rA).complexMean (value x rA))‖ ≤
        (Fintype.card Input : ℝ) * ((q : ℝ) / S.value) := by
      simpa only [active, residues, conditioned, FiniteProbabilityWeights.uniform_complexMean] using hmix
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hmix' havg)
  have hfirst := (kernel.norm_complexMean_sub_le _ _ (fun _ => EA)
    (fun x _ => hprincipal x)).trans_eq (kernel.mean_const EA)
  have hlast := (residues.norm_complexMean_sub_le _ _ (fun _ => EG)
    (fun rA _ => allocatedFixedPath_kernel_residue_riemann B U basis S z hz sample lower width
      q hsize hsmall (fun rG => φ rG rA) (fun rG => hφ rG rA) (fun rG => hbound rG rA))).trans_eq
    (residues.mean_const EG)
  rw [← FiniteProbabilityWeights.complexMean_commute kernel residues] at hlast
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hlast)

include hR hσ in
theorem allocatedFixedPath_joint_residue_weighted_riemann
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (u : PrincipalAxisTuples (α := Empty)
      (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (coefficient : (G → ZMod q) → (Input → ZMod q) → ℂ)
    (hcoefficient : ∀ rG rA, ‖coefficient rG rA‖ ≤ 1)
    (φ : (G → ZMod q) → (Input → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG rA, LipschitzWith Kφ (φ rG rA))
    (hbound : ∀ rG rA y, ‖φ rG rA y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let active := FiniteProbabilityWeights.pi (fun _ : Input => integerScalarCubeWeights Empty S.value S.positive)
    ‖kernel.complexMean (fun x => active.complexMean (fun v =>
        coefficient (fun g => ((x g none : ℤ) : ZMod q)) (fun j => ((v j none : ℤ) : ZMod q)) *
        φ (fun g => ((x g none : ℤ) : ZMod q)) (fun j => ((v j none : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z (fun g => (x g none : ℝ) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => (v j none : ℝ) / S.value)))) -
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          coefficient rG rA * ∫ k, ∫ v, φ rG rA (fixedSpatialKernelMap budget (S.value : ℝ) z k,
            allocatedOriginalSampleLiftMap B U basis S lower width sample v)
            ∂unitBoxMeasure Input ∂unitBoxMeasure G))‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) := by
  have hmul (rG : G → ZMod q) (rA : Input → ZMod q) :
      LipschitzWith Kφ (fun y => coefficient rG rA * φ rG rA y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y w
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoefficient rG rA)).trans
      (by simpa only [dist_eq_norm] using (hφ rG rA).dist_le_mul y w)
  have hb (rG : G → ZMod q) (rA : Input → ZMod q) (y : Domain) :
      ‖coefficient rG rA * φ rG rA y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoefficient rG rA)).trans
      (hbound rG rA y)
  simpa only [integral_const_mul] using
    allocatedFixedPath_joint_residue_riemann B U basis hR hσ S z hz u sample hs
      ht hσbound b hη A hA htail hS q hsize hsmall
      (fun rG rA y => coefficient rG rA * φ rG rA y) hmul hb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)

omit hR hσ in
theorem allocatedFixedPath_sliced_kernel_residue_riemann
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (sample : Sample)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (H : G → ℕ) (hH : ∀ g, 0 < H g) (start : G → ℤ)
    (step : ℕ) (hstep : 0 < step)
    (hcontained : ∀ g, integerProgressionSupport (start g) (step : ℤ) (H g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (q : ℕ) [NeZero q] (hsize : ∀ g, q ≤ H g)
    (hsmall : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H g) < 1)
    (φ : (G → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ r, LipschitzWith Kφ (φ r)) (hbound : ∀ r y, ‖φ r y‖ ≤ 1) :
    ‖(FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (H g) (hH g))).complexMean
        (fun x => ∫ v, φ (fun g => ((start g + (step : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((start g : ℝ) + (step : ℝ) * (x g none : ℝ)) / S.value),
            allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input) -
      (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun r =>
        ∫ k, ∫ v, φ (fun g => (start g : ZMod q) + (step : ZMod q) * r g)
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value),
            allocatedOriginalSampleLiftMap B U basis S lower width sample v)
          ∂unitBoxMeasure Input ∂unitBoxMeasure G)‖ ≤
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) *
        ∑ g, (q : ℝ) / H g := by
  classical
  let F := fun (r : G → ZMod q) (k : G → ℝ) =>
    ∫ v, φ r (fixedSpatialKernelMap budget (S.value : ℝ) z k,
      allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input
  have hF (r : G → ZMod q) : LipschitzWith Kφ (F r) := by
    simpa only [mul_one, Function.comp_def, F] using
      (allocatedOriginalSampleForecastPartial_lipschitz B U basis S lower width sample
        (φ r) (hφ r) (hbound r)).comp
          (allocatedFixedSpatialKernelMap_lipschitz B U basis S z hz)
  have hFb (r : G → ZMod q) (k : G → ℝ) : ‖F r k‖ ≤ 1 :=
    allocatedOriginalSampleForecastPartial_norm_le B U basis S lower width sample
      (φ r) (hbound r) _
  have hspan := affineKernel_span_of_contained H hH start step S.value hstep hcontained
  have he := affineKernel_residue_slow_quadrature H q hH (NeZero.pos q) hsize
    (fun g => by simpa only [Measure.real, scalarCubeDomain_empty_volume, ENNReal.toReal_one] using hsmall g)
    (fun g => (start g : ℝ)) (step : ℝ) (S.value : ℝ) (by exact_mod_cast S.positive)
    (Nat.cast_nonneg _) hspan
    (fun r g => (start g : ZMod q) + (step : ZMod q) * r g) F hF hFb
  have hid (r : G → ZMod q) :
      (∫ k, F (fun g => (start g : ZMod q) + (step : ZMod q) * r g)
        (affineKernelContinuousPoint (fun g => (start g : ℝ)) (step : ℝ) (S.value : ℝ) H k)
        ∂scalarCubeProductMeasure G Empty) =
      ∫ k, F (fun g => (start g : ZMod q) + (step : ZMod q) * r g)
        (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value)
        ∂unitBoxMeasure G := by
    rw [← scalarCubeProductMeasure_empty_map G]
    exact (integral_map (by fun_prop : Measurable
        (fun k : G → Option Empty → ℝ => fun g => k g none)).aemeasurable
      (show AEStronglyMeasurable (fun k : G → ℝ =>
        F (fun g => (start g : ZMod q) + (step : ZMod q) * r g)
          (fun g => ((start g : ℝ) + (step : ℝ) * ((H g - 1 : ℕ) : ℝ) * k g) / S.value))
          ((scalarCubeProductMeasure G Empty).map (fun k => fun g => k g none)) from
        ((hF _).continuous.comp (by fun_prop)).measurable.aestronglyMeasurable)).symm
  simpa only [hid, F, FiniteProbabilityWeights.uniform_complexMean, Measure.real,
    scalarCubeDomain_empty_volume, ENNReal.toReal_one, div_one,
    Int.cast_add, Int.cast_mul, Int.cast_natCast] using he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedOriginalSampleSlicedPerturbedRiemann
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

include hR hσ in
theorem allocatedOriginalSampleFullSlice_sliced_residue_complex_riemann (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H M : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Input → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (φ : (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).complexMean
        (fun z => φ (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      ∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
        ∂unitBoxMeasure Input‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε) := by
  classical
  intro lower width K
  let p := FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
    (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
    (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))
  let F := allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1) sample
  let f := fun (z : ∀ j : Input, IntegerScalarCubeBox Empty (H j)) => φ (F (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))
  let g := fun y => φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
  have hig : Integrable g (unitBoxMeasure Input) :=
    ⟨(hφ.continuous.measurable.comp
      (allocatedOriginalSampleFullSliceMap_measurable B U basis S x u lower width sample)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun y => hφone _))⟩
  have hφre : LipschitzWith Kφ (fun y => (φ y).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul v w)
  have hφim : LipschitzWith Kφ (fun y => (φ y).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by simpa only [dist_eq_norm] using hφ.dist_le_mul v w)
  have hre := allocatedOriginalSampleFullSlice_residue_riemann B U basis hR hσ S x u
    sample hs ht hσbound step H M c hstep hH hδ hsubset hdense modulus residue hm hmM
    hsize hsmall hε hmesh (fun y => (φ y).re) hφre
    (fun y => (Complex.abs_re_le_norm _).trans (hφone y))
  have him := allocatedOriginalSampleFullSlice_residue_riemann B U basis hR hσ S x u
    sample hs ht hσbound step H M c hstep hH hδ hsubset hdense modulus residue hm hmM
    hsize hsmall hε hmesh (fun y => (φ y).im) hφim
    (fun y => (Complex.abs_im_le_norm _).trans (hφone y))
  have hgre : (∫ y, g y ∂unitBoxMeasure Input).re = ∫ y, (g y).re ∂unitBoxMeasure Input := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hig).symm
  have hgim : (∫ y, g y ∂unitBoxMeasure Input).im = ∫ y, (g y).im ∂unitBoxMeasure Input := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hig).symm
  change ‖p.complexMean f - ∫ y, g y ∂unitBoxMeasure Input‖ ≤ _
  calc
    _ ≤ |(p.complexMean f - ∫ y, g y ∂unitBoxMeasure Input).re| +
        |(p.complexMean f - ∫ y, g y ∂unitBoxMeasure Input).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε) +
        ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε) := by
      apply add_le_add
      · rw [Complex.sub_re, FiniteProbabilityWeights.complexMean_re, hgre]
        exact hre
      · rw [Complex.sub_im, FiniteProbabilityWeights.complexMean_im, hgim]
        exact him
    _ = _ := by ring

include hR hσ in
theorem allocatedOriginalSample_sliced_residue_perturbed_riemann (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H M : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : Input → Option Empty → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((M j : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    (φ : (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : LipschitzWith Kφ φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights Empty (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j)
        (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))).complexMean
        (fun z => φ (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
          sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      ∫ y, φ (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
        ∂unitBoxMeasure Input‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε) + 2 * η := by
  classical
  intro lower width K
  have hg (a : Active) (p : B a.val × Fin (degree a.val)) :=
    progression_slice_endpoint_geometry (c ⟨a,p⟩) S.positive (hstep _) (hH _)
      hδ (hsubset _) (hdense _)
  have hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1 := fun a p => (hg a p).2.2.1
  have hp := allocatedOriginalSample_slice_complex_perturbation B U basis hR hσ S x u lower width
    sample hs hwidth b (δ := δ / 2) (half_pos hδ) (by linarith) hη
    (fun a i => (hg a (b a, i)).2.1) (fun a i => (hg a (b a, i)).1)
    A hA ht hσbound htail φ hφ.continuous.measurable hφone
  have hq := allocatedOriginalSampleFullSlice_sliced_residue_complex_riemann
    B U basis hR hσ S x u sample hs ht hσbound step H M c hstep hH hδ hsubset hdense
    modulus residue hm hmM hsize hsmall hε hmesh φ hφ hφone
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (∫ y, φ (allocatedOriginalSampleFullSliceMap B U basis S x u lower width sample y)
      ∂unitBoxMeasure Input) _).trans (add_le_add hq ((norm_sub_rev _ _).trans_le hp))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedChildActiveResidueComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

include hR hσ in
theorem allocatedOriginalSample_sliced_affine_residue_comparison (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) [NeZero q] (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    (φ : (Input → ZMod q) → (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ r, LipschitzWith Kφ (φ r)) (hφone : ∀ r y, ‖φ r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
        (by have := hH j; omega))).complexMean
        (fun z => φ (fun j => ((c j + (step j : ℤ) * (z j none : ℤ) : ℤ) : ZMod q))
          (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
            sample (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))) -
      𝔼 r : Input → ZMod q,
        ∫ y, φ (fun j => (c j : ZMod q) + (step j : ZMod q) * r j)
          (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
          ∂unitBoxMeasure Input‖ ≤
      (∑ j, (q : ℝ) / H j) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) + 2 * η) := by
  classical
  intro lower width K
  let hHpos : ∀ j, 0 < H j := fun j => by have := hH j; omega
  let law := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j) (hHpos j))
  let residues := FiniteProbabilityWeights.uniform (Input → ZMod q)
  let conditioned := fun r : Input → ZMod q => FiniteProbabilityWeights.pi
    (fun j : Input => scalarCubeResidueWeights Empty (H j) q (hHpos j)
      (fun _ => q) (fun _ => r j) (fun _ => NeZero.pos q) (fun _ => le_rfl)
      (by simpa only [Fintype.card_empty, zero_add, one_mul] using hsize j))
  let F := allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1) sample
  let value := fun (r : Input → ZMod q) (z : ∀ j : Input, IntegerScalarCubeBox Empty (H j)) =>
    φ (fun j => (c j : ZMod q) + (step j : ZMod q) * r j)
      (F (fun j => ((c j : ℝ) + (step j : ℝ) * (z j none : ℝ)) / S.value))
  let reference := fun r : Input → ZMod q =>
    ∫ y, φ (fun j => (c j : ZMod q) + (step j : ZMod q) * r j)
      (allocatedOriginalSampleLiftMap B U basis S lower width sample y) ∂unitBoxMeasure Input
  let error := 2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
    ∑ j, (q : ℝ) / H j + K * ε) + 2 * η
  have hc (r : Input → ZMod q) :
      ‖(conditioned r).complexMean (value r) - reference r‖ ≤ error := by
    exact allocatedOriginalSample_sliced_residue_perturbed_riemann B U basis hR hσ S x u
      sample hs ht hσbound step H (fun _ => q) c hstep hH hδ hsubset hdense
      (fun _ _ => q) (fun j _ => r j) (fun _ _ => NeZero.pos q) (fun _ _ => le_rfl)
      hsize hsmall hε hmesh hδone b hη A hA htail (φ _) (hφ _) (hφone _)
  have hm := integerScalarCubeWeights_empty_pi_uniform_residue_error_varying
    H q hHpos (NeZero.pos q) hsize value (fun r z => hφone _ _)
  have hm' : ‖law.complexMean (fun z => value (fun j => ((z j none : ℤ) : ZMod q)) z) -
      residues.complexMean (fun r => (conditioned r).complexMean (value r))‖ ≤
      ∑ j, (q : ℝ) / H j := by
    simpa only [law, residues, conditioned, FiniteProbabilityWeights.uniform_complexMean] using hm
  have ha : ‖residues.complexMean (fun r => (conditioned r).complexMean (value r)) -
      residues.complexMean reference‖ ≤ error :=
    (residues.norm_complexMean_sub_le _ _ (fun _ => error) (fun r _ => hc r)).trans_eq
      (residues.mean_const error)
  have he := (norm_sub_le_norm_sub_add_norm_sub
    (law.complexMean (fun z => value (fun j => ((z j none : ℤ) : ZMod q)) z))
    (residues.complexMean (fun r => (conditioned r).complexMean (value r)))
    (residues.complexMean reference)).trans
      (add_le_add hm' ha)
  simpa only [law, residues, conditioned, value, reference, error, F,
    FiniteProbabilityWeights.uniform_complexMean, Int.cast_add, Int.cast_mul, Int.cast_natCast] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (x : G → IntegerScalarCubeBox Empty S.value)
variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

include hR hσ in
theorem allocatedOriginalSample_child_active_residue_comparison (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    {cutoff stride : ℕ} (hcutoff : cutoff ≤ S.value)
    (slice : ResidueBoxSlice
      (fun k : {k : LayerSamplerVariables G I n B // cutoff ≤
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val) stride)
    (hstride : 0 < stride) {cost : ℝ} (hcost : 0 ≤ cost)
    (hlarge : 2 * Real.exp cost ≤ (S.value : ℝ))
    (hfraction : ∀ k, Real.exp (-cost) *
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val : ℕ) : ℝ) ≤
        slice.length k)
    (q : ℕ) [NeZero q] (hsize : ∀ j : Input, q ≤ slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2))
    (hsmall : ∀ j : Input, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2)) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : (stride : ℝ) / S.value ≤ ε)
    (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (Real.exp (-cost) / 2) A η)
    (φ : (Input → ZMod q) → (Output → ℝ) → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ r, LipschitzWith Kφ (φ r)) (hφone : ∀ r y, ‖φ r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => ((slice.start (allocatedChildNonshortCoordinate B U basis S hcutoff a p.1 p.2) : ℤ) : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (stride : ℝ) * ((slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff a p.1 p.2) : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    ‖(FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2))
        (by
          have := (allocatedChildSlice_nonshort_geometry B U basis S hcutoff slice hstride hlarge hfraction j.1 j.2.1 j.2.2).1
          omega))).complexMean
        (fun z => φ (fun j => (((slice.start (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2) : ℤ) + (stride : ℤ) * (z j none : ℤ) : ℤ) : ZMod q))
          (allocatedOriginalSampleFullSliceMap B U basis S x u (fun _ _ => 0) (fun _ _ => 1)
            sample (fun j => (((slice.start (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2) : ℤ) : ℝ) + (stride : ℝ) * (z j none : ℝ)) / S.value))) -
      𝔼 r : Input → ZMod q,
        ∫ y, φ (fun j => ((slice.start (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2) : ℤ) : ZMod q) + (stride : ZMod q) * r j)
          (allocatedOriginalSampleLiftMap B U basis S lower width sample y)
          ∂unitBoxMeasure Input‖ ≤
      (∑ j : Input, (q : ℝ) / slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2)) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j : Input, (q : ℝ) / slice.length (allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2) + K * ε) + 2 * η) := by
  classical
  let coord := fun j : Input => allocatedChildNonshortCoordinate B U basis S hcutoff j.1 j.2.1 j.2.2
  let lengths := fun j : Input => slice.length (coord j)
  let starts := fun j : Input => (slice.start (coord j) : ℤ)
  have hg (j : Input) := allocatedChildSlice_nonshort_geometry B U basis S hcutoff
    slice hstride hlarge hfraction j.1 j.2.1 j.2.2
  have hsubset (j : Input) : integerProgressionSupport (starts j) (stride : ℤ) (lengths j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ) := by
    simpa only [coord, starts, lengths, allocatedChildNonshortCoordinate_side] using slice.coordinate_progression_subset (coord j)
  have hdense (j : Input) : Real.exp (-cost) * (S.value : ℝ) ≤
      ((integerProgressionSupport (starts j) (stride : ℤ) (lengths j)).card : ℝ) := by
    rw [card_integerProgressionSupport _ _ _ hstride]
    simpa only [coord, starts, lengths, allocatedChildNonshortCoordinate_side] using hfraction (coord j)
  exact allocatedOriginalSample_sliced_affine_residue_comparison B U basis hR hσ S x u
    sample hs ht hσbound (fun _ => stride) lengths starts (fun _ => hstride) (fun j => (hg j).1)
    (Real.exp_pos (-cost)) hsubset hdense q hsize hsmall hε (fun _ => hmesh)
    (by exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcost)) b hη A hA htail φ hφ hφone

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalInactivePartialReference
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {I A Z O : Type*} [Fintype I] [Fintype A] [Fintype O] [DecidableEq O]

theorem rationalInactiveForecast_pointwise_test_summable
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (b : O → ZMod N) (test : Z → ℂ) :
    Summable (fun z => ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
      gridVolume : ℝ) : ℂ) * test z) := by
  apply (hasSum_sum_of_ne_finset_zero (s := Finset.univ.image gridPoint) ?_).summable
  intro z hz
  simp only [rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz,
    zero_div, Complex.ofReal_zero, zero_mul]

theorem rationalInactiveForecast_pointwise_tsum_test
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (b : O → ZMod N) (test : Z → ℂ) :
    (∑' z, ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
      gridVolume : ℝ) : ℂ) * test z) =
      inactive.complexMean (fun i => (rationalOutputDensity (active i) (Y i) N b : ℂ) *
        test (gridPoint i)) := by
  rw [tsum_eq_sum (s := Finset.univ.image gridPoint) (fun z hz => by
    simp only [rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz,
      zero_div, Complex.ofReal_zero, zero_mul])]
  simp only [rationalInactiveForecast, mul_div_cancel_left₀ _ hV]
  exact (inactive.complexMean_fiber_factor_sum_image gridPoint
    (fun i => rationalOutputDensity (active i) (Y i) N b) test).symm

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem rationalInactiveForecast_partial_reference
    {I A Z O K : Type*} [Fintype I] [Fintype A] [Fintype O] [DecidableEq O] [Fintype K]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0) (b : K → O → ZMod N) (test : Z → K → ℂ) :
    (∑' z, 𝔼 k : K,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) =
      inactive.complexMean (fun i => 𝔼 k : K,
        (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) * test (gridPoint i) k) := by
  rw [tsum_eq_sum (s := Finset.univ.image gridPoint) (fun z hz => by
    simp only [rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz,
      zero_div, Complex.ofReal_zero, zero_mul, Finset.expect_const_zero])]
  rw [← Finset.expect_sum_comm]
  have he (k : K) : (∑ z ∈ Finset.univ.image gridPoint,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) =
      inactive.complexMean (fun i => (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) *
        test (gridPoint i) k) := by
    simp only [rationalInactiveForecast, mul_div_cancel_left₀ _ hV]
    exact (inactive.complexMean_fiber_factor_sum_image gridPoint
      (fun i => rationalOutputDensity (active i) (Y i) N (b k)) (fun z => test z k)).symm
  simp_rw [he]
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.expect_sum_comm]
  simp only [Finset.mul_expect]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedFixedPathSlicedJointComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

variable (u : PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S))

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => Spatial × (Output → ℝ)
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)

include hR hσ in
theorem allocatedFixedPath_sliced_joint_residue_comparison
    (z : Option G × X → ℝ) (hz : ∀ g x, |z (some g, x)| ≤ 1)
    (HG : G → ℕ) (hHG : ∀ g, 0 < HG g) (cG : G → ℤ)
    (stepG : ℕ) (hstepG : 0 < stepG)
    (hcontainedG : ∀ g, integerProgressionSupport (cG g) (stepG : ℤ) (HG g) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (step H : Input → ℕ) (c : Input → ℤ)
    (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S.value : ℤ))
    (hdense : ∀ j, δ * S.value ≤
      ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (q : ℕ) [NeZero q]
    (hsizeG : ∀ g, q ≤ HG g)
    (hsmallG : ∀ g, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / HG g) < 1) (hsize : ∀ j, q ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / H j) < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / S.value ≤ ε)
    (hδone : δ ≤ 1) (b : ∀ a : Active, B a.val)
    {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (δ / 2) A η)
    (φ : (G → ZMod q) → (Input → ZMod q) → Domain → ℂ) {Kφ : ℝ≥0}
    (hφ : ∀ rG r, LipschitzWith Kφ (φ rG r)) (hφone : ∀ rG r y, ‖φ rG r y‖ ≤ 1) :
    let lower := fun (a : Active) (p : B a.val × Fin (degree a.val)) => (c ⟨a, p⟩ : ℝ) / S.value
    let width := fun (a : Active) (p : B a.val × Fin (degree a.val)) =>
      (step ⟨a, p⟩ : ℝ) * ((H ⟨a, p⟩ : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty (HG g) (hHG g))
    let active := FiniteProbabilityWeights.pi (fun j : Input => integerScalarCubeWeights Empty (H j)
      (by have := hH j; omega))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
      containedProgressionCubeMap Empty S.value (HG g) stepG (cG g) S.positive (hcontainedG g) (x g)
    ‖kernel.complexMean (fun x => active.complexMean (fun v =>
        φ (fun g => ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q))
          (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
          (fixedSpatialKernelMap budget (S.value : ℝ) z
            (fun g => ((cG g : ℝ) + (stepG : ℝ) * (x g none : ℝ)) / S.value),
            allocatedOriginalSampleFullSliceMap B U basis S (embed x) u (fun _ _ => 0) (fun _ _ => 1)
              sample (fun j => ((c j : ℝ) + (step j : ℝ) * (v j none : ℝ)) / S.value)))) -
      (FiniteProbabilityWeights.uniform (Input → ZMod q)).complexMean (fun rA =>
        (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
          ∫ k, ∫ v, φ (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
            (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j)
            (fixedSpatialKernelMap budget (S.value : ℝ) z
              (fun g => ((cG g : ℝ) + (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) * k g) / S.value),
              allocatedOriginalSampleLiftMap B U basis S lower width sample v)
            ∂unitBoxMeasure Input ∂unitBoxMeasure G))‖ ≤
      ((∑ j, (q : ℝ) / H j) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ j, (q : ℝ) / H j + K * ε) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) * ∑ g, (q : ℝ) / HG g := by
  classical
  intro lower width K kernel active embed
  let residues := FiniteProbabilityWeights.uniform (Input → ZMod q)
  let EA := (∑ j, (q : ℝ) / H j) +
    (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
      ∑ j, (q : ℝ) / H j + K * ε) + 2 * η)
  let EG := (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ) + Kφ) *
    ∑ g, (q : ℝ) / HG g
  let rkernel := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) g =>
    ((cG g + (stepG : ℤ) * (x g none : ℤ) : ℤ) : ZMod q)
  let point := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) =>
    fixedSpatialKernelMap budget (S.value : ℝ) z
      (fun g => ((cG g : ℝ) + (stepG : ℝ) * (x g none : ℝ)) / S.value)
  let source := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) =>
    active.complexMean (fun v =>
      φ (rkernel x) (fun j => ((c j + (step j : ℤ) * (v j none : ℤ) : ℤ) : ZMod q))
        (point x, allocatedOriginalSampleFullSliceMap B U basis S (embed x) u
          (fun _ _ => 0) (fun _ _ => 1) sample
          (fun j => ((c j : ℝ) + (step j : ℝ) * (v j none : ℝ)) / S.value)))
  let reference := fun (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) (rA : Input → ZMod q) =>
    ∫ v, φ (rkernel x) (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j)
      (point x, allocatedOriginalSampleLiftMap B U basis S lower width sample v) ∂unitBoxMeasure Input
  have hfirst0 (x : ∀ g, IntegerScalarCubeBox Empty (HG g)) :
      ‖source x - residues.complexMean (reference x)‖ ≤ EA := by
    let test := fun (rA : Input → ZMod q) (y : Output → ℝ) => φ (rkernel x) rA (point x, y)
    have htest (rA : Input → ZMod q) : LipschitzWith Kφ (test rA) := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      simpa only [test, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
        (hφ (rkernel x) rA).dist_le_mul (point x, v) (point x, w)
    simpa only [source, reference, EA, K, lower, width, active, test, residues,
      FiniteProbabilityWeights.uniform_complexMean] using
      allocatedOriginalSample_sliced_affine_residue_comparison B U basis hR hσ S (embed x) u
        sample hs ht hσbound step H c hstep hH hδ hsubset hdense q hsize hsmall hε hmesh
        hδone b hη A hA htail test htest (fun rA y => hφone _ _ _)
  have hfirst := (kernel.norm_complexMean_sub_le source
    (fun x => residues.complexMean (reference x)) (fun _ => EA)
      (fun x _ => hfirst0 x)).trans_eq (kernel.mean_const EA)
  have hlast := (residues.norm_complexMean_sub_le
    (fun rA => kernel.complexMean (fun x => reference x rA))
    (fun rA => (FiniteProbabilityWeights.uniform (G → ZMod q)).complexMean (fun rG =>
      ∫ k, ∫ v, φ (fun g => (cG g : ZMod q) + (stepG : ZMod q) * rG g)
        (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j)
        (fixedSpatialKernelMap budget (S.value : ℝ) z
          (fun g => ((cG g : ℝ) + (stepG : ℝ) * ((HG g - 1 : ℕ) : ℝ) * k g) / S.value),
          allocatedOriginalSampleLiftMap B U basis S lower width sample v)
        ∂unitBoxMeasure Input ∂unitBoxMeasure G)) (fun _ => EG) (fun rA _ =>
      allocatedFixedPath_sliced_kernel_residue_riemann B U basis S z hz sample lower width
        HG hHG cG stepG hstepG hcontainedG q hsizeG hsmallG
        (fun rG => φ rG (fun j => (c j : ZMod q) + (step j : ZMod q) * rA j))
        (fun rG => hφ rG _) (fun rG y => hφone rG _ y))).trans_eq (residues.mean_const EG)
  rw [← FiniteProbabilityWeights.complexMean_commute kernel residues] at hlast
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hlast)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RationalInactiveLatticeContraction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I A Z O K : Type*} [Fintype I] [Fintype A] [Fintype O] [DecidableEq O]

theorem rationalInactiveForecast_lattice_tsum_test
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (G : K → ℂ) (sK : Finset K) (hG : ∀ k ∉ sK, G k = 0)
    (b : K → O → ZMod N) (test : Z → K → ℂ) :
    (∑' z, ∑' k, G k *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) =
      inactive.complexMean (fun i => ∑' k,
        G k * (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) *
          test (gridPoint i) k) := by
  let grid := Finset.univ.image gridPoint
  have hz (z : Z) (hz : z ∉ grid) (k : K) :
      rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) = 0 :=
    rationalInactiveForecast_zero_off_image inactive active gridPoint Y N gridVolume z hz (b k)
  rw [tsum_eq_sum (s := grid) (fun z h => by simp only [hz z h, zero_div,
    Complex.ofReal_zero, mul_zero, zero_mul, tsum_zero])]
  have hk (z : Z) : (∑' k, G k *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) =
      ∑ k ∈ sK, G k *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
          gridVolume : ℝ) : ℂ) * test z k :=
    tsum_eq_sum (fun k h => by rw [hG k h, zero_mul, zero_mul])
  simp_rw [hk]
  rw [Finset.sum_comm]
  have hzsum (k : K) :
      (∑ z ∈ grid, G k *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
          gridVolume : ℝ) : ℂ) * test z k) =
      G k * inactive.complexMean (fun i =>
        (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) * test (gridPoint i) k) := by
    rw [← rationalInactiveForecast_pointwise_tsum_test inactive active gridPoint Y N hV
      (b k) (fun z => test z k)]
    rw [tsum_eq_sum (s := grid) (fun z h => by simp only [hz z h k, zero_div,
      Complex.ofReal_zero, zero_mul])]
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [hzsum]
  have hi (i : I) : (∑' k, G k *
      (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) * test (gridPoint i) k) =
      ∑ k ∈ sK, G k *
        (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) * test (gridPoint i) k :=
    tsum_eq_sum (fun k h => by rw [hG k h, zero_mul, zero_mul])
  simp_rw [hi, FiniteProbabilityWeights.complexMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rationalInactiveForecast_lattice_tsum_test_div
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (G : K → ℂ) (sK : Finset K) (hG : ∀ k ∉ sK, G k = 0)
    (b : K → O → ZMod N) (test : Z → K → ℂ) (v : ℂ) :
    (∑' z, ∑' k, G k *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) / v =
      inactive.complexMean (fun i => (∑' k,
        G k * (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) *
          test (gridPoint i) k) / v) := by
  rw [rationalInactiveForecast_lattice_tsum_test inactive active gridPoint Y N hV G sK hG b test]
  simp only [FiniteProbabilityWeights.complexMean, Finset.sum_div, mul_div_assoc]

theorem rationalInactiveForecast_compactGrid_tsum_test_div {J : Type*} [Fintype J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → O → ℤ) (N : ℕ) [NeZero N]
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (g : (J → ℝ) → ℝ) (center scale : J → ℝ)
    (hscale : ∀ j, 0 < scale j) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0)
    (b : (J → ℤ) → O → ZMod N) (test : Z → (J → ℤ) → ℂ) :
    (∑' z, ∑' k : J → ℤ,
      (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (b k) /
        gridVolume : ℝ) : ℂ) * test z k) / ((∏ j, scale j : ℝ) : ℂ) =
      inactive.complexMean (fun i => (∑' k : J → ℤ,
        (g (fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
        (rationalOutputDensity (active i) (Y i) N (b k) : ℂ) *
          test (gridPoint i) k) / ((∏ j, scale j : ℝ) : ℂ)) := by
  apply rationalInactiveForecast_lattice_tsum_test_div inactive active gridPoint Y N hV
    _ (rectangularWeightIndices center scale R) _ b test
  intro k hk
  have h := rectangularWeight_zero_off_indices g center scale hscale hsupport k hk
  unfold rectangularWeight rectangularLatticePoint at h
  rw [h, Complex.ofReal_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalInactiveGridIntegralComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {I A Z Aux J V : Type*}
variable [Fintype I] [Fintype A] [Fintype Aux] [Fintype J] [Fintype V]
variable (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
variable (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
variable {gridVolume : ℝ} (hV : gridVolume ≠ 0)
variable {N : ℕ} [NeZero N] (qW : ℕ) (hW : qW ∣ N) (aux : Aux → ZMod N)
variable (g : ((V → ℝ) × (J → ℝ)) → ℝ)
variable (φ : Z → (J → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
variable (hg : Continuous g) (hφ : ∀ z b, Continuous (φ z b))
variable (center T : J → ℝ) (hT : ∀ j, 0 < T j)
variable (R : ℝ) (hsupport : ∀ x, R < ‖x‖ → g x = 0)

local notation "Domain" => (V → ℝ) × (J → ℝ)
local notation "rational" => rationalInactiveForecast inactive active gridPoint Y N gridVolume
local notation "normk" => (fun (k : J → ℤ) (j : J) => ((k j : ℝ) - center j) / T j)
local notation "raw" => (fun c : V → ℝ =>
  (∑' z, ∑' k : J → ℤ, (g (c, normk k) : ℂ) *
    ((rational z (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
      φ z (fun j => (k j : ZMod qW)) (c, normk k)) / ((∏ j, T j : ℝ) : ℂ))
local notation "reference" => (fun c : V → ℝ =>
  ∑' z, 𝔼 b : J → ZMod N,
    ((rational z (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
      ∫ x, (g (c, x) : ℂ) * φ z (zmodPiReduction hW b) (c, x))
local notation "fullReference" => (∑' z, 𝔼 b : J → ZMod N,
  ((rational z (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
    ∫ x : Domain, (g x : ℂ) * φ z (zmodPiReduction hW b) x
      ∂(Measure.prod (volume : Measure (V → ℝ)) (volume : Measure (J → ℝ))))
local notation "outGrid" => (fun (c : V → ℝ) (i : I) =>
  (∑' k : J → ℤ, (g (c, normk k) : ℂ) *
    (rationalOutputDensity (active i) (Y i) N (Sum.elim aux (fun j => (k j : ZMod N))) : ℂ) *
      φ (gridPoint i) (fun j => (k j : ZMod qW)) (c, normk k)) / ((∏ j, T j : ℝ) : ℂ))
local notation "outRef" => (fun (c : V → ℝ) (i : I) =>
  𝔼 b : J → ZMod N,
    (rationalOutputDensity (active i) (Y i) N (Sum.elim aux b) : ℂ) *
      ∫ x, (g (c, x) : ℂ) * φ (gridPoint i) (zmodPiReduction hW b) (c, x))

include hV hT hsupport in
theorem rationalInactive_partial_grid_conditional (c : V → ℝ) :
    raw c = inactive.complexMean (outGrid c) := by
  exact rationalInactiveForecast_compactGrid_tsum_test_div inactive active gridPoint Y N hV
    (fun x => g (c, x)) center T hT R
    (fun x hx => hsupport _ (hx.trans_le (norm_snd_le (c, x))))
    (fun k => Sum.elim aux (fun j => (k j : ZMod N)))
    (fun z k => φ z (fun j => (k j : ZMod qW)) (c, normk k))

omit [Fintype V] in
include hV in
theorem rationalInactive_partial_reference_conditional (c : V → ℝ) :
    reference c = inactive.complexMean (outRef c) :=
  rationalInactiveForecast_partial_reference inactive active gridPoint Y N hV
    (fun b : J → ZMod N => Sum.elim aux b)
    (fun z b => ∫ x, (g (c, x) : ℂ) * φ z (zmodPiReduction hW b) (c, x))

include hV hW hg hφ hT hsupport in
theorem rationalInactive_partial_grid_integrable : Integrable raw := by
  have he := rationalInactive_partial_grid_conditional inactive active gridPoint Y hV
    qW aux g φ center T hT R hsupport
  simp_rw [he]
  apply inactive.complexMean_integrable volume outGrid
  intro i
  exact rationalOutput_partial_grid_integrable (active i) (Y i) qW hW aux g
    (φ (gridPoint i)) hg (hφ (gridPoint i)) R hsupport center T hT

include hV hg hφ hsupport in
theorem rationalInactive_partial_reference_integrable : Integrable reference := by
  simp_rw [rationalInactive_partial_reference_conditional inactive active gridPoint Y hV
    qW hW aux g φ]
  apply inactive.complexMean_integrable volume outRef
  intro i
  exact rationalOutput_partial_reference_integrable (active i) (Y i) qW hW aux g
    (φ (gridPoint i)) hg (hφ (gridPoint i)) R hsupport

include hV hg hφ hsupport in
theorem rationalInactive_partial_reference_integral :
    (∫ c, reference c) = fullReference := by
  have hi (i : I) : Integrable (fun c => outRef c i) :=
    rationalOutput_partial_reference_integrable (active i) (Y i) qW hW aux g
      (φ (gridPoint i)) hg (hφ (gridPoint i)) R hsupport
  simp_rw [rationalInactive_partial_reference_conditional inactive active gridPoint Y hV
    qW hW aux g φ]
  rw [inactive.integral_complexMean volume outRef hi]
  have he (i : I) := rationalOutput_partial_reference_integral (active i) (Y i) qW hW aux g
    (φ (gridPoint i)) hg (hφ (gridPoint i)) R hsupport
  simp_rw [he]
  exact (rationalInactiveForecast_partial_reference inactive active gridPoint Y N hV
    (fun b : J → ZMod N => Sum.elim aux b)
    (fun z b => ∫ x : Domain, (g x : ℂ) * φ z (zmodPiReduction hW b) x
      ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))))).symm

include hV hg hφ hT hsupport in
theorem rationalInactive_partial_grid_sub_reference_integral :
    (∫ c, raw c - reference c) = (∫ c, raw c) - fullReference := by
  rw [integral_sub
    (rationalInactive_partial_grid_integrable inactive active gridPoint Y hV qW hW aux
      g φ hg hφ center T hT R hsupport)
    (rationalInactive_partial_reference_integrable inactive active gridPoint Y hV qW hW aux
      g φ hg hφ R hsupport),
    rationalInactive_partial_reference_integral inactive active gridPoint Y hV qW hW aux
      g φ hg hφ R hsupport]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {I A Z Aux J : Type*} [Fintype I] [Fintype A] [Fintype Aux] [Fintype J]

theorem rationalInactive_translated_grid_comparison
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : (J → ℝ) → ℝ) (φ : Z → (J → ZMod qW) → (J → ℝ) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ z b, LipschitzWith K (φ z b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ z b x, ‖φ z b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(∑' z, ∑' k : J → ℤ,
        (g (fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
        φ z (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      (∑' z, 𝔼 b : J → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
        ∫ x, (g x : ℂ) * φ z (zmodPiReduction hW b) x)‖ ≤
      (cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
      (D / cutoff) * (2 * (∫ x, g x) +
        (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) := by
  classical
  rw [rationalInactiveForecast_compactGrid_tsum_test_div inactive active gridPoint Y N hV
    g center T hT R hsupport (fun k => Sum.elim aux (fun j => (k j : ZMod N)))
    (fun z k => φ z (fun j => (k j : ZMod qW)) (fun j => ((k j : ℝ) - center j) / T j))]
  rw [rationalInactiveForecast_partial_reference inactive active gridPoint Y N hV
    (fun b : J → ZMod N => Sum.elim aux b)
    (fun z b => ∫ x, (g x : ℂ) * φ z (zmodPiReduction hW b) x)]
  apply (inactive.norm_complexMean_sub_le _ _
    (fun _ => (cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
      (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
      (D / cutoff) * (2 * (∫ x, g x) +
        (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) ?_).trans_eq (inactive.mean_const _)
  intro i _
  exact rationalOutput_translated_grid_comparison (active i) (Y i) qW hW aux cutoff hcutoff
    hD hP (hdecay i) g (φ (gridPoint i)) C L K hg hg0 (hφ _) hcap (hbound _)
    center T hT hR hδ hδ1 hmesh hsupport

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {I A Z Aux J V : Type*} [Fintype I] [Fintype A] [Fintype Aux] [Fintype J] [Fintype V]

theorem rationalInactive_partial_grid_integral_norm_comparison
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : ((V → ℝ) × (J → ℝ)) → ℝ) (φ : Z → (J → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ z b, LipschitzWith K (φ z b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ z b x, ‖φ z b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    (∫ c : V → ℝ,
      ‖(∑' z, ∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
        φ z (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ) -
      (∑' z, 𝔼 b : J → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
        ∫ x, (g (c, x) : ℂ) * φ z (zmodPiReduction hW b) (c, x))‖) ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
          (2 * R) ^ Fintype.card V +
        (2 * (D / cutoff)) * ∫ y, g y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  classical
  let err := fun c : V → ℝ =>
    (∑' z, ∑' k : J → ℤ,
      (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
      φ z (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
      ((∏ j, T j : ℝ) : ℂ) -
    (∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
        (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
      ∫ x, (g (c, x) : ℂ) * φ z (zmodPiReduction hW b) (c, x))
  have herr0 (c : V → ℝ) (hc : R < ‖c‖) : err c = 0 := by
    have hz (x : J → ℝ) : g (c, x) = 0 := hsupport _ (hc.trans_le (norm_fst_le (c, x)))
    simp only [err, hz, Complex.ofReal_zero, zero_mul, integral_zero, mul_zero,
      Finset.expect_const_zero, tsum_zero, zero_div, sub_self]
  have herr (c : V → ℝ) (_hc : ‖c‖ ≤ R) : ‖err c‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) +
          (2 * (D / cutoff)) * ∫ x, g (c, x) := by
    have hg' : LipschitzWith L (fun x : J → ℝ => g (c, x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_prod_same_left] using hg.dist_le_mul (c, x) (c, y)
    have hφ' (z : Z) (b : J → ZMod qW) : LipschitzWith K (fun x : J → ℝ => φ z b (c, x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_prod_same_left] using (hφ z b).dist_le_mul (c, x) (c, y)
    have he := rationalInactive_translated_grid_comparison inactive active gridPoint Y hV qW hW aux cutoff hcutoff hD hP hdecay
      (fun x => g (c, x)) (fun z b x => φ z b (c, x)) C L K hg' (fun x => hg0 _) hφ'
      (fun x => hcap _) (fun z b x => hbound _ _ _) center T hT hR hδ hδ1 hmesh
      (fun x hx => hsupport _ (hx.trans_le (norm_snd_le (c, x))))
    exact he.trans_eq (by ring)
  exact compactSliceError_integral_norm_le g hg.continuous hg0 hR
    (mul_nonneg (by norm_num) (div_nonneg hD (Nat.cast_nonneg _))) hsupport err herr0 herr

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {I A Z Aux J V : Type*} [Fintype I] [Fintype A] [Fintype Aux] [Fintype J] [Fintype V]

theorem rationalInactive_partial_grid_comparison
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (aux : Aux → ZMod N) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : ((V → ℝ) × (J → ℝ)) → ℝ) (φ : Z → (J → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ z b, LipschitzWith K (φ z b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ z b x, ‖φ z b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(∫ c : V → ℝ,
      (∑' z, ∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
        φ z (fun j => (k j : ZMod qW)) (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ)) -
      (∑' z, 𝔼 b : J → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
        ∫ x : ((V → ℝ) × (J → ℝ)), (g x : ℂ) * φ z (zmodPiReduction hW b) x
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))))‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
          (2 * R) ^ Fintype.card V +
        (2 * (D / cutoff)) * ∫ y, g y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  have h := rationalInactive_partial_grid_integral_norm_comparison inactive active gridPoint Y
    hV qW hW aux cutoff hcutoff hD hP hdecay g φ C L K hg hg0 hφ hcap hbound
    center T hT hR hδ hδ1 hmesh hsupport
  have hn := (norm_integral_le_integral_norm _).trans h
  rw [rationalInactive_partial_grid_sub_reference_integral inactive active gridPoint Y
    hV qW hW aux g φ hg.continuous (fun z b => (hφ z b).continuous)
    center T hT R hsupport] at hn
  exact hn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalInactiveJointComparisonInstances
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem rationalInactiveForecast_auxiliary_reference
    {I A Z Aux J : Type*} [Fintype I] [Fintype A]
    [Fintype Aux] [Fintype J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (test : Z → ((Aux ⊕ J) → ZMod N) → ℂ) :
    (𝔼 aux : Aux → ZMod N, ∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z (Sum.elim aux b) /
        gridVolume : ℝ) : ℂ) * test z (Sum.elim aux b)) =
    ∑' z, 𝔼 b : (Aux ⊕ J) → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
        gridVolume : ℝ) : ℂ) * test z b := by
  let f : Z → ((Aux ⊕ J) → ZMod N) → ℂ := fun z b =>
    ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
      gridVolume : ℝ) : ℂ) * test z b
  have hzero (z : Z) (hz : z ∉ Finset.univ.image gridPoint) (b) : f z b = 0 := by
    simp only [f, rationalInactiveForecast_zero_off_image inactive active gridPoint Y N
      gridVolume z hz, zero_div, Complex.ofReal_zero, zero_mul]
  have haux (aux : Aux → ZMod N) :
      (∑' z, 𝔼 b : J → ZMod N, f z (Sum.elim aux b)) =
        ∑ z ∈ Finset.univ.image gridPoint, 𝔼 b : J → ZMod N, f z (Sum.elim aux b) := by
    apply tsum_eq_sum
    intro z hz
    simp only [hzero z hz, Finset.expect_const_zero]
  have hfull : (∑' z, 𝔼 b : (Aux ⊕ J) → ZMod N, f z b) =
      ∑ z ∈ Finset.univ.image gridPoint, 𝔼 b : (Aux ⊕ J) → ZMod N, f z b := by
    apply tsum_eq_sum
    intro z hz
    simp only [hzero z hz, Finset.expect_const_zero]
  change (𝔼 aux : Aux → ZMod N, ∑' z, 𝔼 b : J → ZMod N, f z (Sum.elim aux b)) = _
  simp_rw [haux]
  rw [hfull, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simpa only [FiniteProbabilityWeights.uniform_complexMean] using
    FiniteProbabilityWeights.uniform_complexMean_sum_elim (f z)

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal

private theorem zmodPiReduction_sum_elim {Aux J : Type*} {N q : ℕ}
    (h : q ∣ N) (a : Aux → ZMod N) (b : J → ZMod N) :
    zmodPiReduction h (Sum.elim a b) =
      Sum.elim (zmodPiReduction h a) (zmodPiReduction h b) := by
  funext j
  cases j <;> rfl

variable {I A Z Aux J V : Type*} [Fintype I] [Fintype A] [Fintype Aux] [Fintype J] [Fintype V]

theorem rationalInactive_joint_grid_comparison
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : ((V → ℝ) × (J → ℝ)) → ℝ)
    (φ : Z → ((Aux ⊕ J) → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ z b, LipschitzWith K (φ z b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ z b x, ‖φ z b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(𝔼 aux : Aux → ZMod N, ∫ c : V → ℝ,
      (∑' z, ∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
        φ z (Sum.elim (zmodPiReduction hW aux) (fun j => (k j : ZMod qW)))
          (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ)) -
      (∑' z, 𝔼 b : (Aux ⊕ J) → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
          gridVolume : ℝ) : ℂ) *
        ∫ y, (g y : ℂ) * φ z (zmodPiReduction hW b) y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))))‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
          (2 * R) ^ Fintype.card V +
        (2 * (D / cutoff)) * ∫ y, g y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  classical
  let raw := fun aux : Aux → ZMod N => ∫ c : V → ℝ,
    (∑' z, ∑' k : J → ℤ,
      (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
        (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
      φ z (Sum.elim (zmodPiReduction hW aux) (fun j => (k j : ZMod qW)))
        (c, fun j => ((k j : ℝ) - center j) / T j)) / ((∏ j, T j : ℝ) : ℂ)
  let ref := fun aux : Aux → ZMod N =>
    ∑' z, 𝔼 b : J → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
        (Sum.elim aux b) / gridVolume : ℝ) : ℂ) *
      ∫ y, (g y : ℂ) * φ z (Sum.elim (zmodPiReduction hW aux) (zmodPiReduction hW b)) y
        ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ)))
  let err : ℝ :=
    ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
      (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
      (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
        (2 * R) ^ Fintype.card V +
      (2 * (D / cutoff)) * ∫ y, g y
        ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ)))
  have he (aux : Aux → ZMod N) : ‖raw aux - ref aux‖ ≤ err := by
    exact rationalInactive_partial_grid_comparison inactive active gridPoint Y hV qW hW
      aux cutoff hcutoff hD hP hdecay g
      (fun z b => φ z (Sum.elim (zmodPiReduction hW aux) b)) C L K hg hg0
      (fun z b => hφ z _) hcap (fun z b x => hbound z _ x)
      center T hT hR hδ hδ1 hmesh hsupport
  have havg := (FiniteProbabilityWeights.uniform (Aux → ZMod N)).norm_complexMean_sub_le
    raw ref (fun _ => err) (fun aux _ => he aux)
  rw [FiniteProbabilityWeights.uniform_complexMean,
    FiniteProbabilityWeights.uniform_complexMean, FiniteProbabilityWeights.mean_const] at havg
  have href : (𝔼 aux : Aux → ZMod N, ref aux) =
      ∑' z, 𝔼 b : (Aux ⊕ J) → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
          gridVolume : ℝ) : ℂ) *
        ∫ y, (g y : ℂ) * φ z (zmodPiReduction hW b) y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
    simpa only [ref, zmodPiReduction_sum_elim] using
      rationalInactiveForecast_auxiliary_reference inactive active gridPoint Y N gridVolume
        (fun z b => ∫ y, (g y : ℂ) * φ z (zmodPiReduction hW b) y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))))
  rw [href] at havg
  exact havg

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical NNReal
variable {I A Z Aux J V : Type*} [Fintype I] [Fintype A] [Fintype Aux] [Fintype J] [Fintype V]
variable [instAux : DecidableEq Aux] [instJ : DecidableEq J]

theorem rationalInactive_joint_grid_comparison_instances
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights A)
    (gridPoint : I → Z) (Y : I → A → (Aux ⊕ J) → ℤ)
    {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    {N : ℕ} [NeZero N] (qW : ℕ) [NeZero qW] (hW : qW ∣ N)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P : ℝ} (hD : 0 ≤ D) (hP : ((Fintype.card (Aux ⊕ J) + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar ((Aux ⊕ J) → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (g : ((V → ℝ) × (J → ℝ)) → ℝ)
    (φ : Z → ((Aux ⊕ J) → ZMod qW) → ((V → ℝ) × (J → ℝ)) → ℂ)
    (C L K : ℝ≥0) (hg : LipschitzWith L g) (hg0 : ∀ x, 0 ≤ g x)
    (hφ : ∀ z b, LipschitzWith K (φ z b))
    (hcap : ∀ x, |g x| ≤ C) (hbound : ∀ z b x, ‖φ z b x‖ ≤ 1)
    (center T : J → ℝ) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((qW * cutoff : ℕ) : ℝ) / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → g x = 0) :
    ‖(𝔼 aux : Aux → ZMod N, ∫ c : V → ℝ,
      (∑' z, ∑' k : J → ℤ,
        (g (c, fun j => ((k j : ℝ) - center j) / T j) : ℂ) *
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
        φ z (Sum.elim (zmodPiReduction hW aux) (fun j => (k j : ZMod qW)))
          (c, fun j => ((k j : ℝ) - center j) / T j)) /
        ((∏ j, T j : ℝ) : ℂ)) -
      (∑' z, 𝔼 b : (Aux ⊕ J) → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z b /
          gridVolume : ℝ) : ℂ) *
        ∫ y, (g y : ℂ) * φ z (zmodPiReduction hW b) y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))))‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card (Aux ⊕ J) + 1) *
        (2 * (2 * R + 2) ^ Fintype.card J * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ)) *
          (2 * R) ^ Fintype.card V +
        (2 * (D / cutoff)) * ∫ y, g y
          ∂((volume : Measure (V → ℝ)).prod (volume : Measure (J → ℝ))) := by
  cases Subsingleton.elim instAux (Classical.decEq Aux)
  cases Subsingleton.elim instJ (Classical.decEq J)
  exact rationalInactive_joint_grid_comparison inactive active gridPoint Y hV qW hW cutoff hcutoff
    hD hP hdecay g φ C L K hg hg0 hφ hcap hbound center T hT hR hδ hδ1 hmesh hsupport

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedCenteredForecastCramer
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {G X T : Type*} [Fintype X] [DecidableEq X]

theorem preparedCenteredForecast_cramer_bounds
    (e : G ≃ X ⊕ (X ⊕ T)) (W L : ℝ) (z : Option G × X → ℝ)
    {P B H κ0 κ1 : ℝ} (hP : 0 ≤ P) (hX : (Fintype.card X : ℝ) ≤ P)
    (hH : H ∈ Set.Icc (0 : ℝ) 1) (hκ0 : 0 < κ0) (hκ1 : 0 < κ1)
    (hi0 : κ0⁻¹ ≤ Real.exp B) (hi1 : κ1⁻¹ ≤ Real.exp B)
    (hentry : ∀ i j, |fixedSpatialKernelBlock e W L z false i j| ≤ H)
    (hdet0 : κ0 ≤ |(fixedSpatialKernelBlock e W L z false).det|)
    (hdet1 : κ1 ≤ |(fixedSpatialKernelBlock e W L z true).det|) :
    ∃ h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0,
    ∃ h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0,
      inverseJacobian (fixedSpatialKernelBlockEquiv e W L z true h1) ≤
        Real.exp (B + P ^ 2 + P) ∧
      ‖(fixedSpatialKernelBlockEquiv e W L z false h0).symm.toContinuousLinearMap‖ ≤
        Real.exp (B + P ^ 2 + P) := by
  have h0 : (fixedSpatialKernelBlock e W L z false).det ≠ 0 :=
    abs_pos.mp (hκ0.trans_le hdet0)
  have h1 : (fixedSpatialKernelBlock e W L z true).det ≠ 0 :=
    abs_pos.mp (hκ1.trans_le hdet1)
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [fixedSpatialKernelBlockEquiv_jacobian]
    exact ((inv_anti₀ hκ1 hdet1).trans hi1).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg P]))
  · have hnorm := (matrixSupCLM_inverse_norm_le (fixedSpatialKernelBlock e W L z false)
      hH.1 hentry hκ0 hdet0).2
    rw [← fixedSpatialKernelBlockEquiv_coe e W L z false h0,
      ContinuousLinearMap.inverse_equiv] at hnorm
    have hfac := factorial_le_exp_square (Fintype.card X) hP hX
    have hpow : H ^ (Fintype.card X - 1) ≤ 1 := pow_le_one₀ hH.1 hH.2
    have hXexp : (Fintype.card X : ℝ) ≤ Real.exp P :=
      hX.trans (by linarith [Real.add_one_le_exp P])
    have hinner : ((Fintype.card X).factorial : ℝ) * H ^ (Fintype.card X - 1) / κ0 ≤
        Real.exp (P ^ 2) * Real.exp B := by
      rw [div_eq_mul_inv]
      apply mul_le_mul _ hi0 (inv_nonneg.mpr hκ0.le) (Real.exp_nonneg _)
      exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
        (by simpa only [mul_one] using hfac)
    calc
      _ ≤ Fintype.card X * ((Fintype.card X).factorial * H ^ (Fintype.card X - 1) / κ0) :=
        hnorm
      _ ≤ Real.exp P * (Real.exp (P ^ 2) * Real.exp B) :=
        mul_le_mul hXexp hinner
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hH.1 _)) hκ0.le)
          (Real.exp_nonneg _)
      _ = Real.exp (B + P ^ 2 + P) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTupleParameterBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem normalizedSpatialShare_half_inv_le (E : ℝ) :
    (normalizedSpatialShare E / 2)⁻¹ ≤ Real.exp (E + 3) := by
  unfold normalizedSpatialShare
  rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  calc
    _ ≤ Real.exp 1 * Real.exp (E + 2) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem normalizedTupleEarlyParameters_bound {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] {q M : ℕ} (s : Fin q ↪ G)
    {p E l : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hMp : (M : ℝ) ≤ Real.exp p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hN : (Fintype.card N : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p) :
    let R := spatialPrimitiveEnvelope p E l
    (normalizedTupleTolerance X p E)⁻¹ ≤ Real.exp (spatialTupleToleranceLog R) ∧
      (normalizedTupleNarrowWidth X N s M p E)⁻¹ ≤
        Real.exp (2 * (R + spatialTupleToleranceLog R) + 4) := by
  obtain ⟨hR, hpR, hER, hcapR, hvolR, hdispR, _⟩ :=
    spatialPrimitiveEnvelope_bounds hp hE hl
  obtain ⟨he, hd, _⟩ := spatialAuxiliaryDimensions (N := N) s hG hN
  have hI : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  have hB := (smoothSpatialDisplacementCost_le_exp N s hp hMp).trans
    (Real.exp_le_exp.mpr ((spatialDisplacementLog_le_envelope _ _ _ _ hp hI hd he hN).trans hdispR))
  have hε : 0 < normalizedSpatialShare E / 2 := half_pos (Real.exp_pos _)
  have hεR := (normalizedSpatialShare_half_inv_le E).trans (Real.exp_le_exp.mpr hER)
  exact ⟨spatialTupleTolerance_inv_bound (Fintype.card X) (Real.exp_nonneg _) (Real.exp_nonneg _)
    hε hR (hX.trans hpR) (Real.exp_le_exp.mpr hcapR) (Real.exp_le_exp.mpr hvolR) hεR,
    spatialTupleEarlyWidth_inv_bound (Fintype.card X) (Real.exp_nonneg _) (Real.exp_nonneg _)
      (smoothSpatialDisplacementCost_nonneg N s M) hε hR (hX.trans hpR)
      (Real.exp_le_exp.mpr hcapR) (Real.exp_le_exp.mpr hvolR) hB hεR⟩

theorem normalizedTupleParameters_bound {G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X] {q M : ℕ} (s : Fin q ↪ G)
    {p E l C₀ W Cg Centry : ℝ} (hp : 0 ≤ p) (hE : 0 ≤ E) (hl : 0 ≤ l)
    (hM : 0 < M) (hMp : (M : ℝ) ≤ Real.exp p) (hq : ((q + 1 : ℕ) : ℝ) ≤ p)
    (hG : (Fintype.card G : ℝ) ≤ p) (hN : (Fintype.card N : ℝ) ≤ p)
    (hX : (Fintype.card X : ℝ) ≤ p)
    (hC₀ : 0 ≤ C₀) (hC₀l : C₀ ≤ Real.exp l) (hW : 0 ≤ W) (hWl : W ≤ Real.exp l)
    (hCg : 0 ≤ Cg) (hCgl : Cg ≤ Real.exp l)
    (hCentry : 0 ≤ Centry) (hCentryl : Centry ≤ Real.exp l) :
    let H := spatialParameterBudget p E l
    (normalizedTupleNarrowWidth X N s M p E)⁻¹ ≤ Real.exp H ∧
      (normalizedTupleRadius X s M p E W)⁻¹ ≤ Real.exp H ∧
      (normalizedTupleRadius X s M p E W / 4)⁻¹ ≤ Real.exp H ∧
      normalizedTupleResolution X N s M p E C₀ W Cg Centry ≤ Real.exp H := by
  obtain ⟨hR, _, hER, _, _, _, hAR, hKR, hTR, hQR, hDR⟩ :=
    spatialPrimitiveEnvelope_bounds hp hE hl
  obtain ⟨_, hBH, hRB, htB⟩ := spatialParameterBudget_bounds hp hE hl
  obtain ⟨ht, hξ⟩ := normalizedTupleEarlyParameters_bound s hp hE hl hMp hq hG hN hX
  have hI : (Fintype.card (Unit ⊕ Fin q) : ℝ) ≤ p := by
    simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using hq
  obtain ⟨hA, hK, hT, hQ, hD, _⟩ := spatialPrimitiveCost_bounds s hp hl hM hMp
    hI hG hN hX hC₀ hC₀l hW hWl hCg hCgl hCentry hCentryl
  have hε : 0 < normalizedSpatialShare E / 2 := half_pos (Real.exp_pos _)
  have ht0 : 0 < normalizedTupleTolerance X p E :=
    (spatialTupleTolerance_spec (Fintype.card X) (Real.exp_nonneg _) (Real.exp_nonneg _) hε).1
  have hK0 : 0 ≤ Real.exp (p ^ 3) *
      (anisotropicSpatialDensityLip s (1 / (M : ℝ)) * (1 + W)) := by
    have := anisotropicSpatialDensityLip_nonneg s (show 0 ≤ 1 / (M : ℝ) by positivity)
    positivity
  have hlate := spatialTupleLateParameters_bound
    (anisotropicSpatialDiscretizationCost_nonneg N s M hC₀) hK0 ht0 hε (hR.trans hRB)
    (hA.trans (Real.exp_le_exp.mpr (hAR.trans hRB)))
    (hK.trans (Real.exp_le_exp.mpr (hKR.trans hRB)))
    (hT.trans (Real.exp_le_exp.mpr (hTR.trans hRB)))
    (hQ.trans (Real.exp_le_exp.mpr (hQR.trans hRB)))
    (hD.trans (Real.exp_le_exp.mpr (hDR.trans hRB)))
    (ht.trans (Real.exp_le_exp.mpr htB))
    ((normalizedSpatialShare_half_inv_le E).trans (Real.exp_le_exp.mpr (hER.trans hRB)))
  exact ⟨hξ.trans (Real.exp_le_exp.mpr hBH), hlate⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowJetAmbientReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

variable {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def lowJetAmbientSites
    (z : JetAmbientIndex (fun j : Fin m => BoundedBooleanJet α (j.val + 1)) J → UnitAddCircle) :
    JetAmbientIndex (fun _ : Fin m => Finset α) J → UnitAddCircle :=
  fun t => ∑ r, boundedBooleanReconstructionMatrix α (t.1.val + 1) t.2.1 r • z ⟨t.1, r, t.2.2⟩

theorem lowJetAmbientSites_lipschitz :
    LipschitzWith (∑ j : Fin m, (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ≥0))
      (lowJetAmbientSites (α := α) (J := J)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨j, s, i⟩
  have hterm (r : BoundedBooleanJet α (j.val + 1)) :
      dist (boundedBooleanReconstructionMatrix α (j.val + 1) s r • z ⟨j,r,i⟩)
        (boundedBooleanReconstructionMatrix α (j.val + 1) s r • w ⟨j,r,i⟩) ≤ dist z w := by
    simp only [boundedBooleanReconstructionMatrix]
    split_ifs
    · simpa only [one_zsmul] using dist_le_pi_dist z w ⟨j,r,i⟩
    · simpa only [zero_zsmul, dist_self] using (dist_nonneg : 0 ≤ dist z w)
  have hc : (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ≥0) ≤
      ∑ j : Fin m, (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ≥0) :=
    Finset.single_le_sum
      (f := fun j : Fin m => (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ≥0))
      (fun _ _ => zero_le) (Finset.mem_univ j)
  calc
    _ ≤ ∑ _r : BoundedBooleanJet α (j.val + 1), dist z w :=
      (dist_sum_sum_le _ _ _).trans (Finset.sum_le_sum (fun r _ => hterm r))
    _ = (Fintype.card (BoundedBooleanJet α (j.val + 1)) : ℝ) * dist z w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) dist_nonneg

theorem lowJetAmbientSites_coefficient {K : Type*} [Fintype K]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (x : CoefficientTorus (K := K) U) :
    lowJetAmbientSites (coveredJetAmbientTorus U 1
      (euclideanCoefficientJetMap U root D (fun j =>
        (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) x)) =
      coefficientAmbientSiteEvaluation (integerAffineCube root D) (coefficientAmbientTorus U x) := by
  funext t
  rcases t with ⟨j, s, i⟩
  simp only [lowJetAmbientSites, coveredJetAmbientTorus_coefficient, Nat.cast_one, one_mul,
    coefficientAmbientSiteEvaluation, Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_smul]
  congr 1
  have h := boundedBooleanReconstruction_siteMatrix root D (j.val + 1)
  rw [Matrix.mul_assoc, booleanJetExtractionMatrix_mul_boundedSite] at h
  exact congrFun (congrFun h s) e

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedAmbientProjectedDensityMultiple
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_fixed_kernel_euclidean_ambient_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L C : ℝ≥0}
    (_hf : LipschitzWith L f) (_hcap : ∀ z, f z ∈ Set.Icc (0 : ℝ) C)
    (_hmass : (∫ x, f (coefficientAmbientTorus U x) ∂μ) = 1),
    let rows := fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ (g : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
      (F : (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) C) ∧
      Integrable g ξ ∧ (∫ y, g y ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x)))).map
        (euclideanCoefficientJetMap U root (Matrix.of difference) rows) = realDensityMeasure ξ g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith ((L * (Fintype.card (Finset (Fin q)) *
        Real.toNNReal (Real.exp ((P + A) ^ A)))) *
        ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)) F ∧
      (∀ y, g y = F (coveredJetAmbientTorus U 1 y)) ∧
      physicalDensityProjection U root difference d
        (fun x => f (coefficientAmbientTorus U x)) g := by
  obtain ⟨A, hA, hsource⟩ := exists_fixed_kernel_ambient_density m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite
  obtain ⟨d, hd, hdb, hsource⟩ := hsource root₀ difference₀ a ha hperiod hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ ν _ _ f L C hf hcap hmass rows cover ξ
  have hfull := hperiod.trans (integerPeriod_range_le_of_columns
    (Matrix.of difference₀) (Matrix.of difference) e hdifference)
  obtain ⟨g, F, hgc, hgb, _, hgm, hglaw, hFb, hFl, heq, hprojection⟩ :=
    hsource root difference e hroot hdifference U μ f hf hcap hmass
  obtain ⟨hfc, hfb, hfi, hfm, hvalue, hflaw⟩ :=
    siteImage_density_euclideanJet U root (Matrix.of difference) a ha hfull μ ν
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x))))
      g hgc hgb hgm hglaw
  refine ⟨_, fun z => F (lowJetAmbientSites z), hfc, hfb, hfi, hfm, hflaw,
    fun z => hFb _, hFl.comp lowJetAmbientSites_lipschitz, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := euclideanCoefficientJetMap_surjective U root (Matrix.of difference) a ha hfull
      rows (fun _ => Subtype.val_injective) (fun _ o => o.property) y
    exact (hvalue (Set.rangeFactorization
      (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference))) x)).trans
      ((heq x).trans (congrArg F (lowJetAmbientSites_coefficient U root (Matrix.of difference) x).symm))
  · intro X Index _ frequency coeff η happrox p hp hm z
    have he := hvalue (Set.rangeFactorization
      (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
      (affineCoefficientCoverSample U p hm d z))
    exact (congrArg (fun r : ℝ =>
      ‖affineCubeFourierProjection U root difference frequency p coeff z - (r : ℂ)‖) he).trans_le
      (hprojection frequency coeff happrox p hp hm z)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_ambient_projected_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let _ := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    ∃ (g : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
      (F : (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ z, g z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable g ξ ∧
      (∫ z, g z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U root dirs
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))) =
        realDensityMeasure ξ g ∧
      physicalDensityProjection U root dirs d density g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) cap) ∧
      LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
      ∀ z, g z = F (coveredJetAmbientTorus U 1 z) := by
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_euclidean_ambient_density m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨d, hd, hdb, hcover⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod
    (hP.trans hPQ) (hG.trans hPQ) (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
  refine ⟨d, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs unusedJetMap cover ξ densityLip sectionLip reconstructionLip
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hambient := allocatedCoefficientAmbientDensity_bounds B U b o S C V hC hV hR hσ
  have heq (z) := allocatedCoefficientAmbientDensity_eq B U b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall z
  have hm : (∫ z, allocatedCoefficientAmbientDensity B U b o S (coefficientAmbientTorus U z) ∂μ) = 1 := by
    simp_rw [heq]
    exact hs.2.2.2.1
  obtain ⟨g, F, hgc, hgb, hgi, hgm, hglaw, hFb, hFl, hvalue, hprojection⟩ :=
    hcover root dirs Sum.inl (fun _ => rfl) (fun _ _ => rfl) U μ ν
      (allocatedCoefficientAmbientDensity B U b o S) hambient.2
      (C := allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))
      (fun z => by simpa only [Set.mem_Icc, NNReal.coe_pow] using hambient.1 z) hm
  refine ⟨g, F, hgc, hgb, hgi, hgm, ?_, ?_, hFb, hFl, hvalue⟩
  · simp_rw [heq] at hglaw
    convert hglaw using 1
    rfl
  · intro X Index _ frequency coeff η happ p hp hm v
    apply hprojection frequency coeff ?_ p hp hm v
    intro z
    simpa only [heq] using happ z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel
open MeasureTheory VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_fixed_kernel_euclidean_ambient_density_multiple (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K₀ : Type*} [Fintype K₀]
    (root₀ : K₀ → ℤ) (difference₀ : Fin q → K₀ → ℤ)
    (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference₀).mulVecLin.range)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card K₀ : ℝ) ≤ P)
    (_hsite : ∀ (s : Finset (Fin q)) k,
      |((affineSite root₀ difference₀ s (some k) : ℤ) : ℝ)| ≤ Real.exp P),
    ∀ (period : ℕ), 0 < period → (period : ℝ) ≤ Real.exp P →
    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {K : Type*} [Fintype K] (root : K → ℤ) (difference : Fin q → K → ℤ)
    (e : K₀ → K) (_hroot : ∀ k, root (e k) = root₀ k)
    (_hdifference : ∀ i k, difference i (e k) = difference₀ i k)
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (f : (CoefficientAmbientIndex K J → UnitAddCircle) → ℝ) {L C : ℝ≥0}
    (_hf : LipschitzWith L f) (_hcap : ∀ z, f z ∈ Set.Icc (0 : ℝ) C)
    (_hmass : (∫ x, f (coefficientAmbientTorus U x) ∂μ) = 1),
    let rows := fun j : Fin m => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ (g : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
      (F : (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) C) ∧
      Integrable g ξ ∧ (∫ y, g y ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x)))).map
        (euclideanCoefficientJetMap U root (Matrix.of difference) rows) = realDensityMeasure ξ g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) C) ∧
      LipschitzWith ((L * (Fintype.card (Finset (Fin q)) *
        Real.toNNReal (Real.exp ((P + A) ^ A)))) *
        ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)) F ∧
      (∀ y, g y = F (coveredJetAmbientTorus U 1 y)) ∧
      physicalDensityProjection U root difference d
        (fun x => f (coefficientAmbientTorus U x)) g := by
  obtain ⟨A, hA, hsource⟩ := exists_fixed_kernel_ambient_density_multiple m q
  refine ⟨A, hA, ?_⟩
  intro K₀ _ root₀ difference₀ a ha hperiod P hP hK hsite period hp hpP
  obtain ⟨d, hdiv, hd, hdb, hsource⟩ := hsource root₀ difference₀ a ha hperiod hP hK hsite period hp hpP
  refine ⟨d, hdiv, hd, hdb, ?_⟩
  intro K _ root difference e hroot hdifference J _ U _ _ _ _ _ μ _ _ ν _ _ f L C hf hcap hmass rows cover ξ
  have hfull := hperiod.trans (integerPeriod_range_le_of_columns
    (Matrix.of difference₀) (Matrix.of difference) e hdifference)
  obtain ⟨g, F, hgc, hgb, _, hgm, hglaw, hFb, hFl, heq, hprojection⟩ :=
    hsource root difference e hroot hdifference U μ f hf hcap hmass
  obtain ⟨hfc, hfb, hfi, hfm, hvalue, hflaw⟩ :=
    siteImage_density_euclideanJet U root (Matrix.of difference) a ha hfull μ ν
      (realDensityMeasure μ (fun x => f (coefficientAmbientTorus U (cover x))))
      g hgc hgb hgm hglaw
  refine ⟨_, fun z => F (lowJetAmbientSites z), hfc, hfb, hfi, hfm, hflaw,
    fun z => hFb _, hFl.comp lowJetAmbientSites_lipschitz, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := euclideanCoefficientJetMap_surjective U root (Matrix.of difference) a ha hfull
      rows (fun _ => Subtype.val_injective) (fun _ o => o.property) y
    exact (hvalue (Set.rangeFactorization
      (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference))) x)).trans
      ((heq x).trans (congrArg F (lowJetAmbientSites_coefficient U root (Matrix.of difference) x).symm))
  · intro X Index _ frequency coeff η happrox p hp hm z
    have he := hvalue (Set.rangeFactorization
      (coefficientSiteTorusMap U (integerAffineCube root (Matrix.of difference)))
      (affineCoefficientCoverSample U p hm d z))
    exact (congrArg (fun r : ℝ =>
      ‖affineCubeFourierProjection U root difference frequency p coeff z - (r : ℂ)‖) he).trans_le
      (hprojection frequency coeff happrox p hp hm z)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_ambient_projected_density_multiple (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∀ (period : ℕ), 0 < period → (period : ℝ) ≤ Real.exp P →
    ∃ d : ℕ, period ∣ d ∧ 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + (q + 2 : ℕ) + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let _ := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    let densityLip := Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) *
      allocatedAmbientFactorLip (G := G) B R σ S.value (fun j => Fintype.card (J j)) C V *
      allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let sectionLip := (Fintype.card (Finset (Fin q)) : ℝ≥0) *
      Real.toNNReal (Real.exp ((P + (q + 2 : ℕ) + A) ^ A))
    let reconstructionLip := ∑ j : Fin m, (Fintype.card (BoundedBooleanJet (Fin q) (j.val + 1)) : ℝ≥0)
    ∃ (g : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
      (F : (JetAmbientIndex (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) J → UnitAddCircle) → ℝ),
      Continuous g ∧ (∀ z, g z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable g ξ ∧
      (∫ z, g z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map
        (euclideanCoefficientJetMap U root dirs
          (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))) =
        realDensityMeasure ξ g ∧
      physicalDensityProjection U root dirs d density g ∧
      (∀ z, F z ∈ Set.Icc (0 : ℝ) cap) ∧
      LipschitzWith (densityLip * sectionLip * reconstructionLip) F ∧
      ∀ z, g z = F (coveredJetAmbientTorus U 1 z) := by
  obtain ⟨A, hA, hcover⟩ := exists_fixed_kernel_euclidean_ambient_density_multiple m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod period hp hpP
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨d, hdiv, hd, hdb, hcover⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod
    (hP.trans hPQ) (hG.trans hPQ) (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
    period hp (hpP.trans (Real.exp_le_exp.mpr hPQ))
  refine ⟨d, hdiv, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs unusedJetMap cover ξ densityLip sectionLip reconstructionLip
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  have hambient := allocatedCoefficientAmbientDensity_bounds B U b o S C V hC hV hR hσ
  have heq (z) := allocatedCoefficientAmbientDensity_eq B U b hb o S hR hσ hσ1
    Cinv hCinv hchart hsmall z
  have hm : (∫ z, allocatedCoefficientAmbientDensity B U b o S (coefficientAmbientTorus U z) ∂μ) = 1 := by
    simp_rw [heq]
    exact hs.2.2.2.1
  obtain ⟨g, F, hgc, hgb, hgi, hgm, hglaw, hFb, hFl, hvalue, hprojection⟩ :=
    hcover root dirs Sum.inl (fun _ => rfl) (fun _ _ => rfl) U μ ν
      (allocatedCoefficientAmbientDensity B U b o S) hambient.2
      (C := allocatedAmbientFactorCap (G := G) B R σ S.value V ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))
      (fun z => by simpa only [Set.mem_Icc, NNReal.coe_pow] using hambient.1 z) hm
  refine ⟨g, F, hgc, hgb, hgi, hgm, ?_, ?_, hFb, hFl, hvalue⟩
  · simp_rw [heq] at hglaw
    convert hglaw using 1
    rfl
  · intro X Index _ frequency coeff η happ p hp hm v
    apply hprojection frequency coeff ?_ p hp hm v
    intro z
    simpa only [heq] using happ z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.DetectedCanonicalPhysicalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

private noncomputable def detectedPhysicalUpper {R : Type*} [Semiring R]
    (m : ℕ) (Q : R) : R := 4 * Q + (m + 1 : ℕ) + 8

private noncomputable def detectedPrecisionUpper {R : Type*} [Semiring R]
    (m : ℕ) (Q : R) : R := coefficientErrorSpatialLog (detectedPhysicalUpper m Q) + 8

private noncomputable def detectedWidthUpper {R : Type*} [Semiring R]
    (m : ℕ) (Q : R) : R :=
  let r := spatialPrimitiveEnvelope (detectedPhysicalUpper m Q) (Q + 32) 0
  2 * (r + spatialTupleToleranceLog r) + 4

private theorem detectedCoefficientErrorSpatialLog_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    coefficientErrorSpatialLog x ≤ coefficientErrorSpatialLog y := by
  dsimp only [coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog]
  gcongr; linarith

private theorem detectedWidth_mono {x y a b : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hxy : x ≤ y) (hab : a ≤ b) :
    let r := spatialPrimitiveEnvelope x a 0
    let R := spatialPrimitiveEnvelope y b 0
    2 * (r + spatialTupleToleranceLog r) + 4 ≤
      2 * (R + spatialTupleToleranceLog R) + 4 := by
  dsimp only [spatialPrimitiveEnvelope, spatialTupleToleranceLog,
    spatialDisplacementEnvelope, spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
    spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
    spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
    coefficientErrorVolumeLog, anisotropicSpatialCapLog]
  gcongr <;> linarith

theorem exists_detectedCanonicalPhysicalBudget (m A Cgeom : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P Pk Qstride gainLog : ℝ} (nX : ℕ),
      0 ≤ P → 0 ≤ Pk → 0 ≤ Qstride → 0 ≤ gainLog →
      let Q := (P + A) ^ A
      Pk ≤ Q → Qstride ≤ Q → gainLog ≤ Q → (nX : ℝ) ≤ Q →
      let Pphysical := Q + Pk + Qstride + nX + (m + 1 : ℕ) + 8
      let coarseTarget := gainLog + 32
      let Eextra := coefficientErrorSpatialLog Pphysical + 8
      let target := gainLog + 32 + Eextra
      let τ := Real.exp (-Pphysical)
      let R := spatialPrimitiveEnvelope Pphysical coarseTarget 0
      let ξLog := 2 * (R + spatialTupleToleranceLog R) + 4
      0 ≤ Eextra ∧ coarseTarget + coefficientErrorSpatialLog Pphysical + 8 = target ∧
      0 < τ ∧ τ ≤ 1 / 2 ∧ (nX : ℝ) * τ ≤ 1 / 2 ∧ 1 / τ = Real.exp Pphysical ∧
      Pphysical ≤ (P + C) ^ C ∧ coarseTarget ≤ (P + C) ^ C ∧
      Eextra ≤ (P + C) ^ C ∧ target ≤ (P + C) ^ C ∧
      ξLog ≤ (P + C) ^ C ∧ (P + Eextra + Cgeom) ^ Cgeom ≤ (P + C) ^ C := by
  let q : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A
  let f := detectedPhysicalUpper m q
  let e := detectedPrecisionUpper m q
  let w := detectedWidthUpper m q
  let total : Polynomial ℕ := f + (q + 32) + e + (q + 32 + e) + w +
    (Polynomial.X + e + Polynomial.C Cgeom) ^ Cgeom
  obtain ⟨C, hC, htotal⟩ := exists_natPolynomial_eval_budget total
  refine ⟨C, hC, ?_⟩
  intro P Pk Qstride gainLog nX hP hPk hQs hg Q hPkQ hQsQ hgQ hnQ
    Pphysical coarseTarget Eextra target τ R ξLog
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hp : 0 ≤ Pphysical := by dsimp only [Pphysical]; positivity
  have hc : 0 ≤ coarseTarget := by dsimp only [coarseTarget]; positivity
  have he : 0 ≤ Eextra := by
    dsimp only [Eextra]
    linarith [coefficientErrorSpatialLog_nonneg hp]
  have hphys : Pphysical ≤ detectedPhysicalUpper m Q := by
    dsimp only [Pphysical, detectedPhysicalUpper]
    linarith
  have hcoarse : coarseTarget ≤ Q + 32 := by dsimp only [coarseTarget]; linarith
  have hextra : Eextra ≤ detectedPrecisionUpper m Q := by
    dsimp only [Eextra, detectedPrecisionUpper]
    linarith [detectedCoefficientErrorSpatialLog_mono hp hphys]
  have htarget : target ≤ Q + 32 + detectedPrecisionUpper m Q :=
    add_le_add hcoarse hextra
  have hwidth : ξLog ≤ detectedWidthUpper m Q := detectedWidth_mono hp hc hphys hcoarse
  have hgeom : (P + Eextra + Cgeom) ^ Cgeom ≤
      (P + detectedPrecisionUpper m Q + Cgeom) ^ Cgeom := by gcongr
  have hf0 : 0 ≤ detectedPhysicalUpper m Q := by dsimp only [detectedPhysicalUpper]; positivity
  have he0 : 0 ≤ detectedPrecisionUpper m Q := by
    dsimp only [detectedPrecisionUpper]
    linarith [coefficientErrorSpatialLog_nonneg hf0]
  have hw0 : 0 ≤ detectedWidthUpper m Q := by
    have hr := (spatialPrimitiveEnvelope_bounds hf0 (show 0 ≤ Q + 32 by positivity) le_rfl).1
    have ht := spatialTupleToleranceLog_nonneg hr
    dsimp only [detectedWidthUpper]
    linarith
  have hb := htotal P hP
  have hsum : detectedPhysicalUpper m Q + (Q + 32) + detectedPrecisionUpper m Q +
      (Q + 32 + detectedPrecisionUpper m Q) + detectedWidthUpper m Q +
      (P + detectedPrecisionUpper m Q + Cgeom) ^ Cgeom ≤ (P + C) ^ C := by
    simpa [total, f, e, w, q, Q, detectedPhysicalUpper, detectedPrecisionUpper,
      detectedWidthUpper, spatialPrimitiveEnvelope, spatialTupleToleranceLog,
      spatialDisplacementEnvelope, spatialDiscretizationEnvelope, spatialLipschitzCostEnvelope,
      spatialThresholdEnvelope, spatialBoundaryEnvelope, spatialMovementEnvelope,
      spatialMeshEnvelope, spatialLipschitzEnvelope, spatialFixedProfileEnvelope,
      coefficientErrorSpatialLog, coefficientErrorVolumeLog, anisotropicSpatialCapLog,
      Polynomial.eval₂_pow] using hb
  have hgeom0 : 0 ≤ (P + detectedPrecisionUpper m Q + Cgeom) ^ Cgeom := by positivity
  have hp8 : 8 ≤ Pphysical := by
    dsimp only [Pphysical]
    have hm0 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    linarith [Nat.cast_nonneg (α := ℝ) nX]
  have hnphys : 2 * (nX : ℝ) ≤ Pphysical := by dsimp only [Pphysical]; linarith
  have hτ : 0 < τ := Real.exp_pos _
  have hτhalf : τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp Pphysical]
  have hnτ : (nX : ℝ) * τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp Pphysical]
  refine ⟨he, by dsimp only [coarseTarget, Eextra, target]; ring,
    hτ, hτhalf, hnτ, by simp [τ, Real.exp_neg], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedModularCanonicalDetectorSpatialBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ b, Fintype (B b)]

theorem preparedModularDetector_narrow_width {q Mk nX : ℕ} (selection : Fin q ↪ G)
    {Pphysical coarseTarget : ℝ} (hp : 0 ≤ Pphysical) (htarget : 0 ≤ coarseTarget)
    (hMk : (Mk : ℝ) ≤ Real.exp Pphysical) (hq : ((q + 1 : ℕ) : ℝ) ≤ Pphysical)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pphysical)
    (hnX : (nX : ℝ) ≤ Pphysical) :
    let R := spatialPrimitiveEnvelope Pphysical coarseTarget 0
    let ξLog := 2 * (R + spatialTupleToleranceLog R) + 4
    0 ≤ ξLog ∧
      (normalizedTupleNarrowWidth (Fin nX) (PrincipalTupleIndex B (layerSamplerDegree I n))
        selection Mk Pphysical coarseTarget)⁻¹ ≤ Real.exp ξLog := by
  intro R ξLog
  have hG := (Nat.cast_le.mpr (allocatedKernelVariables_card_le_variables (G := G) B)).trans hvars
  have hN := (Nat.cast_le.mpr (allocatedPrincipalIndex_card_le_variables (G := G) B)).trans hvars
  have hX : (Fintype.card (Fin nX) : ℝ) ≤ Pphysical := by simpa only [Fintype.card_fin] using hnX
  have hR : 0 ≤ R := (spatialPrimitiveEnvelope_bounds hp htarget (le_refl 0)).1
  have ht := spatialTupleToleranceLog_nonneg hR
  refine ⟨by dsimp only [ξLog]; positivity, ?_⟩
  exact (normalizedTupleEarlyParameters_bound
    (N := PrincipalTupleIndex B (layerSamplerDegree I n)) (X := Fin nX)
    selection hp htarget (le_refl 0) hMk hq hG hN hX).2

theorem preparedModularDetector_physical_root_of_variables
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    {P : ℝ} (_hP : 0 ≤ P)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hS : (S.value : ℝ) ≤ Real.exp P) :
    allocatedPhysicalRootBudget B U basis S (fun _ => 0) ≤ Real.exp (2 * P + 8) := by
  have hvarsExp : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Real.exp P :=
    hvars.trans (by linarith [Real.add_one_le_exp P])
  rw [allocatedPhysicalRootBudget_zero]
  calc
    _ ≤ Real.exp P * Real.exp P :=
      mul_le_mul hvarsExp hS (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (2 * P) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem preparedModularDetector_projection_budget
    {K : Type*} [Fintype K] {nX : ℕ} {P Pphysical ξLog W : ℝ}
    (hP : 0 ≤ P) (hphysical : Pphysical ≤ P) (hξLog : ξLog ≤ P)
    (hvars : (Fintype.card K : ℝ) ≤ P) (hnX : (nX : ℝ) ≤ P)
    (hroot : W ≤ Real.exp (2 * P + 8)) :
    let Pproj := 4 * (P + 8) ^ 2
    0 ≤ Pproj ∧ P ≤ Pproj ∧ Pphysical ≤ Pproj ∧ ξLog ≤ Pproj ∧
      2 * P + 8 ≤ Pproj ∧ (Fintype.card (Option K × Fin nX) : ℝ) ≤ Pproj ∧
      W ≤ Real.exp Pproj := by
  intro Pproj
  have hPQ : P ≤ Pproj := by dsimp only [Pproj]; nlinarith [sq_nonneg P]
  have hrootQ : 2 * P + 8 ≤ Pproj := by dsimp only [Pproj]; nlinarith [sq_nonneg P]
  have hcard : (Fintype.card (Option K × Fin nX) : ℝ) ≤ (P + 1) * P := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (add_le_add hvars (le_refl 1)) hnX (Nat.cast_nonneg _) (by linarith)
  have hprod : (P + 1) * P ≤ Pproj := by dsimp only [Pproj]; nlinarith [sq_nonneg P]
  exact ⟨hP.trans hPQ, hPQ, hphysical.trans hPQ, hξLog.trans hPQ,
    hrootQ, hcard.trans hprod, hroot.trans (Real.exp_le_exp.mpr hrootQ)⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SharedWidthPreparedChoice
noncomputable section
namespace OAI

section

namespace Erdos3

theorem sharedWidthPreparedChoice {T : Type*} (width : T → ℝ) (Plate : ℝ)
    (hpositive : ∀ t, 0 < width t)
    (hreciprocal : ∀ t, (width t)⁻¹ ≤ Real.exp Plate) :
    let ξ := Real.exp (-Plate)
    0 < ξ ∧ ξ⁻¹ = Real.exp Plate ∧ ∀ t, ξ ≤ width t := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · simp only [Real.exp_neg, inv_inv]
  · intro t
    have h := (inv_le_inv₀ (Real.exp_pos Plate) (inv_pos.mpr (hpositive t))).2
      (hreciprocal t)
    simpa only [Real.exp_neg, inv_inv] using h

theorem sharedWidthPreparedChoice_le_one {Plate : ℝ} (hPlate : 0 ≤ Plate) :
    Real.exp (-Plate) ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPlate)

theorem sharedWidthNormalizedTuplePreparedChoice {T G N X : Type*}
    [Fintype G] [Fintype N] [Fintype X]
    (q M : T → ℕ) (selection : ∀ t, Fin (q t) ↪ G) (p E : T → ℝ) (Plate : ℝ)
    (hreciprocal : ∀ t,
      (normalizedTupleNarrowWidth X N (selection t) (M t) (p t) (E t))⁻¹ ≤
        Real.exp Plate) :
    let ξ := Real.exp (-Plate)
    0 < ξ ∧ ξ⁻¹ = Real.exp Plate ∧ ∀ t,
      ξ ≤ normalizedTupleNarrowWidth X N (selection t) (M t) (p t) (E t) := by
  exact sharedWidthPreparedChoice
    (fun t => normalizedTupleNarrowWidth X N (selection t) (M t) (p t) (E t)) Plate
    (fun t => normalizedTupleNarrowWidth_pos X N (selection t) (M t) (p t) (E t))
    hreciprocal

end Erdos3

end

end OAI
end

