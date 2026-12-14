import Conjectures.Erdos.ProgressionsPort.G0147
import Conjectures.Erdos.ProgressionsPort.G0153
import Conjectures.Erdos.ProgressionsPort.G0169

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.PreparedSlicedForecastComparisonLogs
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedSlicedForecastPrimitiveCap : ℝ :=
  max 1 (scalarCubePrimitiveEnvelope Empty scalarSourceTransitionBound 1 0 1)

noncomputable def preparedSlicedForecastTailCap (cost : ℝ) : ℝ :=
  max preparedSlicedForecastPrimitiveCap (2 * Real.exp cost)

noncomputable def preparedSlicedForecastTailLog (cost : ℝ) : ℝ :=
  preparedSlicedForecastPrimitiveCap + cost + 1

noncomputable def preparedSlicedForecastDensity (cost : ℝ) : ℝ :=
  Real.exp (-cost)

def preparedSlicedForecastKernelLog (cost : ℝ) : ℝ := cost + 1

noncomputable def preparedSlicedForecastChildSize (childLog : ℝ) : ℕ :=
  ⌈Real.exp childLog⌉₊

theorem preparedSlicedForecastPrimitiveCap_one_le :
    1 ≤ preparedSlicedForecastPrimitiveCap := le_max_left _ _

theorem preparedSlicedForecastTailCap_primitive_le (cost : ℝ) :
    preparedSlicedForecastPrimitiveCap ≤ preparedSlicedForecastTailCap cost :=
  le_max_left _ _

theorem preparedSlicedForecastTailCap_stride_le (cost : ℝ) :
    2 * Real.exp cost ≤ preparedSlicedForecastTailCap cost := le_max_right _ _

theorem preparedSlicedForecastTailCap_one_le (cost : ℝ) :
    1 ≤ preparedSlicedForecastTailCap cost :=
  preparedSlicedForecastPrimitiveCap_one_le.trans
    (preparedSlicedForecastTailCap_primitive_le cost)

theorem preparedSlicedForecastTailLog_nonneg {cost : ℝ} (hcost : 0 ≤ cost) :
    0 ≤ preparedSlicedForecastTailLog cost := by
  unfold preparedSlicedForecastTailLog
  linarith only [hcost, preparedSlicedForecastPrimitiveCap_one_le]

theorem preparedSlicedForecastKernelLog_nonneg {cost : ℝ} (hcost : 0 ≤ cost) :
    0 ≤ preparedSlicedForecastKernelLog cost := by
  unfold preparedSlicedForecastKernelLog
  linarith

theorem preparedSlicedForecastDensity_pos (cost : ℝ) :
    0 < preparedSlicedForecastDensity cost := Real.exp_pos _

theorem preparedSlicedForecastDensity_inv (cost : ℝ) :
    (preparedSlicedForecastDensity cost)⁻¹ = Real.exp cost := by
  simp only [preparedSlicedForecastDensity, ← Real.exp_neg, neg_neg]

theorem preparedSlicedForecastTailCap_le_exp {cost : ℝ} (hcost : 0 ≤ cost) :
    preparedSlicedForecastTailCap cost ≤ Real.exp (preparedSlicedForecastTailLog cost) := by
  have hC := preparedSlicedForecastPrimitiveCap_one_le
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    norm_num at this ⊢
    exact this
  unfold preparedSlicedForecastTailCap preparedSlicedForecastTailLog
  refine max_le ?_ ?_
  · apply (le_trans (by linarith : preparedSlicedForecastPrimitiveCap ≤
      preparedSlicedForecastPrimitiveCap + 1)
      (Real.add_one_le_exp preparedSlicedForecastPrimitiveCap)).trans
    exact Real.exp_le_exp.mpr (by linarith)
  · calc
      2 * Real.exp cost ≤ Real.exp 1 * Real.exp cost :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp (1 + cost) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (preparedSlicedForecastPrimitiveCap + cost + 1) :=
        Real.exp_le_exp.mpr (by linarith)

theorem preparedSlicedForecastChildSize_one_le (childLog : ℝ) :
    1 ≤ preparedSlicedForecastChildSize childLog := one_le_ceil_exp _

theorem preparedSlicedForecastChildSize_pos (childLog : ℝ) :
    0 < preparedSlicedForecastChildSize childLog :=
  preparedSlicedForecastChildSize_one_le childLog

theorem preparedSlicedForecastChildSize_lower (childLog : ℝ) :
    Real.exp childLog ≤ (preparedSlicedForecastChildSize childLog : ℝ) :=
  Nat.le_ceil _

theorem preparedSlicedForecastChildSize_upper {childLog : ℝ} (hchildLog : 0 ≤ childLog) :
    (preparedSlicedForecastChildSize childLog : ℝ) ≤ Real.exp (childLog + 1) :=
  ceil_exp_le_exp_add_one hchildLog

theorem preparedSlicedForecastPrimitiveChoices {cost childLog : ℝ}
    (hcost : 0 ≤ cost) (hchildLog : 0 ≤ childLog) :
    let C := preparedSlicedForecastPrimitiveCap
    let Ptail := preparedSlicedForecastTailCap cost
    let p := preparedSlicedForecastTailLog cost
    let δ := preparedSlicedForecastDensity cost
    let kernelV := preparedSlicedForecastKernelLog cost
    let Hchild := preparedSlicedForecastChildSize childLog
    1 ≤ Ptail ∧ C ≤ Ptail ∧ 2 * Real.exp cost ≤ Ptail ∧
      0 ≤ p ∧ 0 ≤ cost ∧ 0 ≤ kernelV ∧ 0 < δ ∧ δ⁻¹ ≤ Real.exp cost ∧
      Ptail ≤ Real.exp p ∧ 0 ≤ childLog + 1 ∧ 0 < Hchild ∧
      Real.exp childLog ≤ (Hchild : ℝ) ∧ (Hchild : ℝ) ≤ Real.exp (childLog + 1) := by
  exact ⟨preparedSlicedForecastTailCap_one_le cost,
    preparedSlicedForecastTailCap_primitive_le cost,
    preparedSlicedForecastTailCap_stride_le cost,
    preparedSlicedForecastTailLog_nonneg hcost, hcost,
    preparedSlicedForecastKernelLog_nonneg hcost,
    preparedSlicedForecastDensity_pos cost, (preparedSlicedForecastDensity_inv cost).le,
    preparedSlicedForecastTailCap_le_exp hcost, by linarith,
    preparedSlicedForecastChildSize_pos childLog,
    preparedSlicedForecastChildSize_lower childLog,
    preparedSlicedForecastChildSize_upper hchildLog⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedSlicedForecastCommonFloorExponent
    (periodLog childLog cost comparisonLog : ℝ) : ℝ :=
  max 0 (max periodLog (max childLog (max (cost + 1) comparisonLog)))

noncomputable def preparedSlicedForecastCommonFloor
    (periodLog childLog cost comparisonLog : ℝ) : ℕ :=
  ⌈Real.exp (preparedSlicedForecastCommonFloorExponent
    periodLog childLog cost comparisonLog)⌉₊

theorem preparedSlicedForecastCommonFloor_bounds
    (periodLog childLog cost comparisonLog : ℝ) :
    let F := preparedSlicedForecastCommonFloorExponent periodLog childLog cost comparisonLog
    let Lmin := preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog
    0 ≤ F ∧ 0 < Lmin ∧ (Lmin : ℝ) ≤ Real.exp (F + 1) ∧
      preparedSlicedForecastChildSize childLog ≤ Lmin ∧
      2 * Real.exp cost ≤ (Lmin : ℝ) ∧
      (∀ T : ℕ, (T : ℝ) ≤ Real.exp periodLog → T ≤ Lmin) ∧
      (∀ Lcompare : ℕ, (Lcompare : ℝ) ≤ Real.exp comparisonLog → Lcompare ≤ Lmin) := by
  intro F Lmin
  have hF : 0 ≤ F := le_max_left _ _
  have hp : periodLog ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hc : childLog ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs : cost + 1 ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have ha : comparisonLog ≤ F :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hfloor : Real.exp F ≤ (Lmin : ℝ) := Nat.le_ceil _
  have hnat (a : ℝ) (haF : a ≤ F) (k : ℕ) (hk : (k : ℝ) ≤ Real.exp a) :
      k ≤ Lmin := by
    exact_mod_cast hk.trans ((Real.exp_le_exp.mpr haF).trans hfloor)
  refine ⟨hF, one_le_ceil_exp F, ceil_exp_le_exp_add_one hF, ?_, ?_, hnat _ hp, hnat _ ha⟩
  · exact Nat.ceil_mono (Real.exp_le_exp.mpr hc)
  · have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc
      2 * Real.exp cost ≤ Real.exp 1 * Real.exp cost :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg cost)
      _ = Real.exp (cost + 1) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp F := Real.exp_le_exp.mpr hs
      _ ≤ Lmin := hfloor

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem preparedSlicedForecastCommonFloorExponent_mono
    {periodLog childLog cost comparisonLog periodLog' childLog' cost' comparisonLog' : ℝ}
    (hperiod : periodLog ≤ periodLog') (hchild : childLog ≤ childLog')
    (hcost : cost ≤ cost') (hcomparison : comparisonLog ≤ comparisonLog') :
    preparedSlicedForecastCommonFloorExponent periodLog childLog cost comparisonLog ≤
      preparedSlicedForecastCommonFloorExponent periodLog' childLog' cost' comparisonLog' := by
  unfold preparedSlicedForecastCommonFloorExponent
  exact max_le_max le_rfl (max_le_max hperiod
    (max_le_max hchild (max_le_max (by linarith only [hcost]) hcomparison)))

theorem preparedSlicedForecastCommonFloor_mono
    {periodLog childLog cost comparisonLog periodLog' childLog' cost' comparisonLog' : ℝ}
    (hperiod : periodLog ≤ periodLog') (hchild : childLog ≤ childLog')
    (hcost : cost ≤ cost') (hcomparison : comparisonLog ≤ comparisonLog') :
    preparedSlicedForecastCommonFloor periodLog childLog cost comparisonLog ≤
      preparedSlicedForecastCommonFloor periodLog' childLog' cost' comparisonLog' := by
  unfold preparedSlicedForecastCommonFloor
  exact Nat.ceil_mono (Real.exp_le_exp.mpr
    (preparedSlicedForecastCommonFloorExponent_mono hperiod hchild hcost hcomparison))

theorem preparedSlicedForecastCommonFloor_mono_comparison
    (periodLog childLog cost : ℝ) {a b : ℝ} (hcomparison : a ≤ b) :
    preparedSlicedForecastCommonFloor periodLog childLog cost a ≤
      preparedSlicedForecastCommonFloor periodLog childLog cost b :=
  preparedSlicedForecastCommonFloor_mono le_rfl le_rfl le_rfl hcomparison

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem and_rec_projectionUnit0 {p q : Prop} {α : Sort*}
    (f : p → q → α) (h : p ∧ q) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

noncomputable def preparedSlicedForecastSourceLog (m M Jalloc : ℕ) (Ptest : ℝ) : ℝ :=
  2 + (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)) ^ 2 +
    preparedSlicedForecastPrimitiveCap + max 0 Ptest

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedActualSlicedForecastSetup_comparison_logs {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (Ptest : ℝ) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    s.pcap = preparedSlicedForecastPrimitiveCap ∧
      s.slicedComparisonSourceLog Ptest = preparedSlicedForecastSourceLog m M Jalloc Ptest := by
  simp only [ActualFixedSpatialForecastSetup.slicedComparisonSourceLog,
    preparedSlicedForecastSourceLog, preparedSlicedForecastPrimitiveCap, pow_two,
    preparedActualSlicedForecastSetup, preparedActualForecastSetup,
    and_rec_projectionUnit0, ActualFixedSpatialForecastSetup.enlargeP,
    ActualFixedSpatialForecastSetup.withSliceWidth]
  trivial

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedConcreteSlicedForecastPrecision
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem and_rec_projectionUnit1 {p q : Prop} {α : Sort*}
    (f : p → q → α) (h : p ∧ q) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedActualSlicedForecastSetup_scalar_values {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    s.P = preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ∧
    s.Pscale = allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ∧
    s.Pbad = preparedSlicedForecastBadLog m nX Qstride gainLog ∧
    s.Ppres = cost + 1 ∧
    s.Pκ = preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ∧
    s.κ = forecastGeometricJacobian (X := Fin nX) («I» := (PreparedSamplerContinuous L)) U b R S.value
      (preparedForecastGridVolume L Jalloc U b S) (Real.exp (-(gainLog + (nX : ℝ) + 8))) ∧
    s.Pcap = max 1 (scalarCubePrimitiveEnvelope Empty scalarSourceTransitionBound 1 0 1) := by
  simp only [preparedActualSlicedForecastSetup, preparedActualForecastSetup,
    and_rec_projectionUnit1, ActualFixedSpatialForecastSetup.enlargeP,
    ActualFixedSpatialForecastSetup.withSliceWidth, preparedSlicedForecastJacobianLog]
  trivial

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedActualSlicedForecastModelPrecision {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail p w vchild localCap : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : max 1 (scalarCubePrimitiveEnvelope Empty scalarSourceTransitionBound 1 0 1) ≤ Ptail)
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hvc : 0 ≤ vchild)
    (hPp : Ptail ≤ Real.exp p) (hδw : δ⁻¹ ≤ Real.exp w)
    (hchild : (Hchild : ℝ) ≤ Real.exp vchild) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    let capLog := preparedSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart kernelV p w vchild
    let pForecast := max 0 (max localCap capLog)
    0 ≤ pForecast ∧ localCap ≤ pForecast ∧
      ∀ {u : ℝ}, 0 ≤ u →
        let E := 2 * u + 4 * pForecast + 12
        0 ≤ E ∧ 0 ≤ u + 2 * pForecast + 1 ∧
        ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
          q.δ = δ ∧ q.Hchild = Hchild ∧ q.v = kernelV ∧ q.Ptail = Ptail ∧
          q.E = E ∧ q.capLog = capLog ∧ q.capLog ≤ pForecast ∧
          0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧
          Real.exp q.capLog ≤ Real.exp pForecast ∧
          (q.T : ℝ) ≤ Real.exp (actualSlicedForecastModelPeriodLog m (nX + m * M) nX
            (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost)
            (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
            (preparedSlicedForecastBadLog m nX Qstride gainLog) (cost + 1)
            (preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart)
            kernelV p w vchild E) := by
  intro s capLog pForecast
  obtain ⟨hP, hscale, hbad, hpres, hκ, _, hprimitiveEq⟩ :=
    preparedActualSlicedForecastSetup_scalar_values (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
  change s.P = _ at hP
  change s.Pscale = _ at hscale
  change s.Pbad = _ at hbad
  change s.Ppres = _ at hpres
  change s.Pκ = _ at hκ
  change s.Pcap = _ at hprimitiveEq
  have hprimitive' : s.Pcap ≤ Ptail := hprimitiveEq.trans_le hprimitive
  have hresult := actualSlicedForecastModelPrecision s δ Hchild kernelV Ptail p w vchild localCap
    hδ hk hPtail hprimitive' hp hw hvc hPp hδw hchild hR
  simpa only [hP, hscale, hbad, hpres, hκ, Fintype.card_fin,
    preparedSlicedForecastCapLog, capLog, pForecast] using hresult

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedConcreteSlicedForecastPrecision {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (childLog localCap : ℝ) (hchildLog : 0 ≤ childLog) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    let capLog := preparedSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart
      (cost + 1) (preparedSlicedForecastTailLog cost) cost (childLog + 1)
    let pForecast := max 0 (max localCap capLog)
    0 ≤ pForecast ∧ localCap ≤ pForecast ∧
      ∀ {u : ℝ}, 0 ≤ u →
        let E := 2 * u + 4 * pForecast + 12
        0 ≤ E ∧ 0 ≤ u + 2 * pForecast + 1 ∧
        ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
          q.δ = preparedSlicedForecastDensity cost ∧
          q.Hchild = preparedSlicedForecastChildSize childLog ∧ q.v = cost + 1 ∧
          q.Ptail = preparedSlicedForecastTailCap cost ∧
          q.E = E ∧ q.capLog = capLog ∧ q.capLog ≤ pForecast ∧
          0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧
          Real.exp q.capLog ≤ Real.exp pForecast ∧
          (q.T : ℝ) ≤ Real.exp (actualSlicedForecastModelPeriodLog m (nX + m * M) nX
            (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost)
            (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
            (preparedSlicedForecastBadLog m nX Qstride gainLog) (cost + 1)
            (preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart)
            (cost + 1) (preparedSlicedForecastTailLog cost) cost (childLog + 1) E) := by
  exact preparedActualSlicedForecastModelPrecision (nX := nX) L Jalloc U b o S bW hb
    hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
    hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
    inverse hinverse hchart hsourceBudget
    (preparedSlicedForecastDensity cost) (preparedSlicedForecastChildSize childLog)
    (cost + 1) (preparedSlicedForecastTailCap cost) (preparedSlicedForecastTailLog cost)
    cost (childLog + 1) localCap
    (preparedSlicedForecastDensity_pos cost)
    (preparedSlicedForecastKernelLog_nonneg hcost)
    (preparedSlicedForecastTailCap_one_le cost)
    (preparedSlicedForecastTailCap_primitive_le cost)
    (preparedSlicedForecastTailLog_nonneg hcost) hcost (by linarith)
    (preparedSlicedForecastTailCap_le_exp hcost)
    (preparedSlicedForecastDensity_inv cost).le
    (preparedSlicedForecastChildSize_upper hchildLog)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedConcreteSlicedForecastModelLogs
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem and_rec_projectionUnit2 {p q : Prop} {α : Sort*}
    (f : p → q → α) (h : p ∧ q) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

noncomputable def preparedConcreteSlicedForecastCapLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride Pchart childLog : ℝ) : ℝ :=
  preparedSlicedForecastCapLog m M nX Jalloc Pdim cost pRadius gainLog Qstride Pchart
    (cost + 1) (preparedSlicedForecastTailLog cost) cost (childLog + 1)

noncomputable def preparedConcreteSlicedForecastPeriodLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride Pchart childLog E : ℝ) : ℝ :=
  actualSlicedForecastModelPeriodLog m (nX + m * M) nX
    (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost)
    (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
    (preparedSlicedForecastBadLog m nX Qstride gainLog) (cost + 1)
    (preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart)
    (cost + 1) (preparedSlicedForecastTailLog cost) cost (childLog + 1) E

noncomputable def preparedConcreteSlicedForecastTailSiteLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius childLog : ℝ) : ℝ :=
  let P := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let v := P + (allocatedComparisonDimension m
    (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
  slicedFixedUniformSiteLog m
    (preparedSlicedForecastTailLog cost + slicedFixedZeroGeometryLog D v cost 0 (childLog + 1)) 0

noncomputable def preparedConcreteSlicedForecastOutputLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride Pchart childLog E : ℝ) : ℝ :=
  let P := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let v := P + (allocatedComparisonDimension m
    (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
  let Pκ := preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart
  let Psm := forecastOriginalSmoothBudget m (P + (nX + 1) * (cost + 1))
  let V := preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
    Pdim cost pRadius gainLog Qstride Pchart childLog E
  let Esite := E + Pκ + Psm + 1 + ((nX + m * M + 1 : ℕ) : ℝ) * V
  let pAll := preparedSlicedForecastTailLog cost + V +
    slicedFixedZeroGeometryLog D v cost V (childLog + 1)
  let Q := slicedFixedUniformSiteLog m pAll (slicedFixedUniformAccuracyLog m D pAll Esite)
  siteExponentialOutputLog 1 Q

noncomputable def preparedConcreteSlicedForecastNativeLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride PF Pchart childLog E : ℝ) : ℝ :=
  let Dbase := allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ)
  let P := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let Psm := forecastOriginalSmoothBudget m (P + (nX + 1) * (cost + 1))
  let V := preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
    Pdim cost pRadius gainLog Qstride Pchart childLog E
  let O := preparedConcreteSlicedForecastOutputLog m M nX Jalloc
    Pdim cost pRadius gainLog Qstride Pchart childLog E
  let Pspatial := (gainLog + nX + 8) + 8
  let Pcoord := pRadius + PF + Dbase
  let Pcut := pRadius + PF + 2 * Dbase + normalizedSiteCutoffBound + 1
  (V + D * O) + (Psm + D + O + 1 + Pspatial) + Pcoord + Pcut + 1

noncomputable def preparedConcreteSlicedForecastMassLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride Pchart childLog E : ℝ) : ℝ :=
  let P := preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let Psm := forecastOriginalSmoothBudget m (P + (nX + 1) * (cost + 1))
  let V := preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
    Pdim cost pRadius gainLog Qstride Pchart childLog E
  let O := preparedConcreteSlicedForecastOutputLog m M nX Jalloc
    Pdim cost pRadius gainLog Qstride Pchart childLog E
  preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart +
    (Psm + ((nX + m * M + 1 : ℕ) : ℝ) * V + D * O + 1)

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedActualSlicedForecastSetup_scalar_values_extended {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    s.Pτ = gainLog + nX + 8 ∧ s.PK = pRadius ∧ s.PF = PF ∧
      s.D = allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) := by
  simp only [preparedActualSlicedForecastSetup, preparedActualForecastSetup,
    and_rec_projectionUnit2, ActualFixedSpatialForecastSetup.enlargeP,
    ActualFixedSpatialForecastSetup.withSliceWidth]
  trivial

theorem preparedConcreteSlicedForecastEarlyLogs {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (childLog E : ℝ) (hchildLog : 0 ≤ childLog) (hE : 0 ≤ E) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
      q.δ = preparedSlicedForecastDensity cost ∧
      q.Hchild = preparedSlicedForecastChildSize childLog ∧ q.v = cost + 1 ∧
      q.Ptail = preparedSlicedForecastTailCap cost ∧ q.E = E ∧
      q.Pnative = preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog E ∧
      q.massLog = preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E ∧
      q.capLog = preparedConcreteSlicedForecastCapLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog ∧
      q.Ctail = Real.exp (preparedConcreteSlicedForecastTailSiteLog m M nX Jalloc
        Pdim cost pRadius childLog) ∧
      (q.T : ℝ) ≤ Real.exp (preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E) ∧
      0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧ 0 ≤ q.Pnative := by
  intro s
  obtain ⟨hP, hscale, hbad, hpres, hκ, _, hprimitiveEq⟩ :=
    preparedActualSlicedForecastSetup_scalar_values (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
  obtain ⟨hτ, hPK, hPF', hD⟩ :=
    preparedActualSlicedForecastSetup_scalar_values_extended (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
  change s.P = _ at hP
  change s.Pscale = _ at hscale
  change s.Pbad = _ at hbad
  change s.Ppres = _ at hpres
  change s.Pκ = _ at hκ
  change s.Pcap = _ at hprimitiveEq
  change s.Pτ = _ at hτ
  change s.PK = _ at hPK
  change s.PF = _ at hPF'
  change s.D = _ at hD
  have hprimitive : s.Pcap ≤ preparedSlicedForecastTailCap cost :=
    hprimitiveEq.trans_le (preparedSlicedForecastTailCap_primitive_le cost)
  obtain ⟨q, hq⟩ := exists_actualFixedSpatialSlicedForecastNumerics_from_setup s
    (preparedSlicedForecastDensity cost) (preparedSlicedForecastChildSize childLog)
    (cost + 1) (preparedSlicedForecastTailCap cost) (preparedSlicedForecastTailLog cost)
    cost (childLog + 1) E
    (preparedSlicedForecastDensity_pos cost)
    (preparedSlicedForecastKernelLog_nonneg hcost)
    (preparedSlicedForecastTailCap_one_le cost) hprimitive
    (preparedSlicedForecastTailLog_nonneg hcost) hcost (by linarith) hE
    (preparedSlicedForecastTailCap_le_exp hcost)
    (preparedSlicedForecastDensity_inv cost).le
    (preparedSlicedForecastChildSize_upper hchildLog) hR
  refine ⟨q, ?_⟩
  have hqall := And.intro hq q.hPnative
  simpa only [ActualFixedSpatialForecastSetup.slicedGeometryDimension,
    ActualFixedSpatialForecastSetup.slicedGeometryRadiusLog,
    hP, hscale, hbad, hpres, hκ, hτ, hPK, hPF', hD, Fintype.card_fin,
    preparedConcreteSlicedForecastNativeLog, preparedConcreteSlicedForecastMassLog,
    preparedConcreteSlicedForecastCapLog, preparedConcreteSlicedForecastTailSiteLog,
    preparedConcreteSlicedForecastOutputLog, preparedConcreteSlicedForecastPeriodLog,
    preparedSlicedForecastCapLog, actualSlicedForecastModelCapLog,
    actualSlicedForecastModelPeriodLog, and_assoc] using hqall

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedConcreteSlicedForecastCapLog_budget
    (m Ccontrol Cchild : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {b Pdim pRadius gainLog Qstride Pchart childLog : ℝ},
      0 ≤ b →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ b →
      ((nX + m * M : ℕ) : ℝ) ≤ b →
      Pdim ∈ Set.Icc 0 b → pRadius ∈ Set.Icc 0 b → gainLog ∈ Set.Icc 0 b →
      Qstride ∈ Set.Icc 0 b → Pchart ∈ Set.Icc 0 b →
      childLog ∈ Set.Icc 0 ((b + Cchild) ^ Cchild) →
      preparedConcreteSlicedForecastCapLog m M nX Jalloc
        Pdim ((b + Ccontrol) ^ Ccontrol) pRadius gainLog Qstride Pchart childLog ∈
          Set.Icc 0 ((b + C) ^ C) := by
  obtain ⟨Csp, _, hsp⟩ := exists_preparedCenteredForecastSpatialLog_budget
  obtain ⟨Cg, _, hgeneric⟩ := exists_actualSlicedForecastModelCapLog_budget m
  let Cprim : ℕ := ⌈preparedSlicedForecastPrimitiveCap⌉₊
  let X : Polynomial ℕ := Polynomial.X
  let W : Polynomial ℕ := (X + Polynomial.C Ccontrol) ^ Ccontrol
  let H : Polynomial ℕ := (X + Polynomial.C Cchild) ^ Cchild
  let S : Polynomial ℕ := 2 * X + 8 + (X + Polynomial.C Csp) ^ Csp + W + 1
  let Bad : Polynomial ℕ := 2 * X ^ 2 +
    Polynomial.C (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)) + X + 11
  let Jac : Polynomial ℕ := (X + Polynomial.C m) * (4 * X + 11)
  let Tail : Polynomial ℕ := Polynomial.C Cprim + W + 1
  let R : Polynomial ℕ := X + S + (2 * X + 1) + Bad + Jac + (W + 1) + Tail + W + (H + 1)
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C Cg) ^ Cg)
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc b Pdim pRadius gainLog Qstride Pchart childLog
    hb hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  let cost : ℝ := (b + Ccontrol) ^ Ccontrol
  let child : ℝ := (b + Cchild) ^ Cchild
  let spatial : ℝ := 2 * b + 8 + (b + Csp) ^ Csp + cost + 1
  let bad : ℝ := 2 * b ^ 2 +
    (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + b + 11
  let jac : ℝ := (b + m) * (4 * b + 11)
  let tail : ℝ := Cprim + cost + 1
  let r : ℝ := b + spatial + (2 * b + 1) + bad + jac + (cost + 1) + tail + cost + (child + 1)
  have hcost0 : 0 ≤ cost := by dsimp only [cost]; positivity
  have hchild0 : 0 ≤ child := by dsimp only [child]; positivity
  have hspatial0 : 0 ≤ spatial := by dsimp only [spatial]; positivity
  have hbad0 : 0 ≤ bad := by dsimp only [bad]; positivity
  have hjac0 : 0 ≤ jac := by dsimp only [jac]; positivity
  have htail0 : 0 ≤ tail := by dsimp only [tail]; positivity
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hbr : b ≤ r := by dsimp only [r]; linarith
  have hspatialr : spatial ≤ r := by dsimp only [r]; linarith
  have hscaler : 2 * b + 1 ≤ r := by dsimp only [r]; linarith
  have hbadr : bad ≤ r := by dsimp only [r]; linarith
  have hjacr : jac ≤ r := by dsimp only [r]; linarith
  have hcostr : cost + 1 ≤ r := by dsimp only [r]; linarith
  have htailr : tail ≤ r := by dsimp only [r]; linarith
  have hchildr : child + 1 ≤ r := by dsimp only [r]; linarith
  have hDbase0 := (allocatedComparisonDimension_bounds m
    (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M Jalloc))).1
  have hnX : (nX : ℝ) ≤ b := by
    have hnonneg : (0 : ℝ) ≤ m * M := by positivity
    have hdim : (nX : ℝ) + m * M ≤ b := by
      simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
    linarith only [hdim, hnonneg]
  have hcenter : preparedCenteredForecastSpatialLog Pdim ≤ (b + Csp) ^ Csp :=
    (hsp hPdim.1).trans (pow_le_pow_left₀ (add_nonneg hPdim.1 (Nat.cast_nonneg Csp))
      (add_le_add hPdim.2 (le_refl (Csp : ℝ))) Csp)
  have hP0 : 0 ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost := by
    apply le_trans _ (le_max_left _ _)
    positivity
  have hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ spatial := by
    unfold preparedSlicedForecastSpatialBudget
    apply max_le
    · dsimp only [spatial]
      have hpow : 0 ≤ (b + Csp) ^ Csp := by positivity
      linarith only [hDbase, hnX, hpow, hcost0]
    · apply max_le
      · dsimp only [spatial]
        linarith only [hcenter, hb, hcost0]
      · dsimp only [spatial]
        have hpow : 0 ≤ (b + Csp) ^ Csp := by positivity
        linarith only [hb, hpow]
  have hscale0 : 0 ≤ allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 := by
    linarith only [hDbase0, hRadius.1]
  have hscale : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ≤ r := by
    apply le_trans _ hscaler
    linarith only [hDbase, hRadius.2]
  have hbadInput0 : 0 ≤ preparedSlicedForecastBadLog m nX Qstride gainLog := by
    unfold preparedSlicedForecastBadLog
    have := hStride.1
    have := hGain.1
    positivity
  have hbadInput : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ r := by
    apply le_trans _ hbadr
    have hmul : 2 * (nX : ℝ) * Qstride ≤ 2 * b * b :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnX (by norm_num)) hStride.2 hStride.1
        (by positivity)
    dsimp only [preparedSlicedForecastBadLog, bad]
    nlinarith only [hmul, hGain.2]
  have hjacInput0 : 0 ≤ preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart := by
    unfold preparedSlicedForecastJacobianLog
    have := hRadius.1
    have := hGain.1
    have := hChart.1
    positivity
  have hjacInput : preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ≤ r := by
    apply le_trans _ hjacr
    have hleft : ((nX + m + m * M : ℕ) : ℝ) ≤ b + m := by
      have hdim : (nX : ℝ) + m * M ≤ b := by
        simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
      simp only [Nat.cast_add, Nat.cast_mul]
      linarith only [hdim]
    have hright : pRadius + gainLog + nX + Pchart + 11 ≤ 4 * b + 11 := by
      linarith only [hRadius.2, hGain.2, hnX, hChart.2]
    have hnX0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg nX
    exact mul_le_mul hleft hright
      (by linarith only [hRadius.1, hGain.1, hChart.1, hnX0]) (by positivity)
  have htailInput0 : 0 ≤ preparedSlicedForecastTailLog cost :=
    preparedSlicedForecastTailLog_nonneg hcost0
  have htailInput : preparedSlicedForecastTailLog cost ≤ r := by
    apply le_trans _ htailr
    have hprimitive : preparedSlicedForecastPrimitiveCap ≤ (Cprim : ℝ) := Nat.le_ceil _
    dsimp only [preparedSlicedForecastTailLog, tail]
    linarith only [hprimitive]
  have hcap := hgeneric (nX + m * M) nX hr0 (hDmod.trans hbr) (hnX.trans hbr)
    ⟨hP0, hP.trans hspatialr⟩ ⟨hscale0, hscale⟩ ⟨hbadInput0, hbadInput⟩
    ⟨by linarith only [hcost0], hcostr⟩ ⟨hjacInput0, hjacInput⟩
    ⟨by linarith only [hcost0], hcostr⟩ ⟨htailInput0, htailInput⟩
    ⟨hcost0, by linarith only [hcostr]⟩
    ⟨by linarith only [hChild.1], (add_le_add hChild.2 (le_refl (1 : ℝ))).trans hchildr⟩
  have hfinal : (r + Cg) ^ Cg ≤ (b + C) ^ C := by
    simpa [R, S, Bad, Jac, Tail, W, H, X, r, spatial, bad, jac, tail, cost, child,
      Polynomial.eval₂_pow] using hpoly b hb
  exact ⟨hcap.1, hcap.2.trans hfinal⟩

noncomputable def preparedConcreteSlicedForecastCapExponent
    (m Ccontrol Cchild : ℕ) : ℕ :=
  Classical.choose (exists_preparedConcreteSlicedForecastCapLog_budget m Ccontrol Cchild)

theorem preparedConcreteSlicedForecastCapExponent_two_le (m Ccontrol Cchild : ℕ) :
    2 ≤ preparedConcreteSlicedForecastCapExponent m Ccontrol Cchild :=
  (Classical.choose_spec (exists_preparedConcreteSlicedForecastCapLog_budget
    m Ccontrol Cchild)).1

theorem preparedConcreteSlicedForecastCapLog_le_work (m Ccontrol Cchild A : ℕ)
    (stageCountConstant : ℕ → ℕ) (stage M nX Jalloc : ℕ)
    {x Pdim pRadius gainLog Qstride Pchart childLog : ℝ}
    (hA : 2 ≤ A) (hC : preparedConcreteSlicedForecastCapExponent m Ccontrol Cchild ≤ A)
    (hx : 0 ≤ x) :
    let b := preparedFiniteForwardParameter A stageCountConstant stage x
    allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ b →
    ((nX + m * M : ℕ) : ℝ) ≤ b →
    Pdim ∈ Set.Icc 0 b → pRadius ∈ Set.Icc 0 b → gainLog ∈ Set.Icc 0 b →
    Qstride ∈ Set.Icc 0 b → Pchart ∈ Set.Icc 0 b →
    childLog ∈ Set.Icc 0 ((b + Cchild) ^ Cchild) →
    preparedConcreteSlicedForecastCapLog m M nX Jalloc
      Pdim ((b + Ccontrol) ^ Ccontrol) pRadius gainLog Qstride Pchart childLog ≤
        preparedFiniteForwardWork A stageCountConstant stage x := by
  intro b hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A stageCountConstant stage hx
  have hcap := (Classical.choose_spec
    (exists_preparedConcreteSlicedForecastCapLog_budget m Ccontrol Cchild)).2
      M nX Jalloc hb hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  apply hcap.2.trans
  have hshift := preparedFiniteForward_shiftedPower_le_work A
    (preparedConcreteSlicedForecastCapExponent m Ccontrol Cchild) stageCountConstant 0 hA hC hb
  simpa only [preparedFiniteForwardWork_eq, preparedFiniteForwardParameter_zero,
    b, preparedConcreteSlicedForecastCapExponent] using hshift

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedConcreteSlicedForecastLateLogs {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (childLog Ecompare : ℝ) (hchildLog : 0 ≤ childLog) (hEcompare : 0 ≤ Ecompare) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    ∀ qEarly : ActualFixedSpatialSlicedForecastNumerics s,
      qEarly.δ = preparedSlicedForecastDensity cost →
      qEarly.Hchild = preparedSlicedForecastChildSize childLog →
      qEarly.v = cost + 1 → qEarly.Ptail = preparedSlicedForecastTailCap cost →
      ∃ qLate : ActualFixedSpatialSlicedForecastNumerics s,
        qEarly.δ = qLate.δ ∧ qEarly.Hchild = qLate.Hchild ∧
        qEarly.v = qLate.v ∧ qEarly.Ptail = qLate.Ptail ∧
        qLate.E = Ecompare + 8 ∧
        qLate.Pnative = preparedConcreteSlicedForecastNativeLog m M nX Jalloc
          Pdim cost pRadius gainLog Qstride PF Pchart childLog (Ecompare + 8) ∧
        qLate.massLog = preparedConcreteSlicedForecastMassLog m M nX Jalloc
          Pdim cost pRadius gainLog Qstride Pchart childLog (Ecompare + 8) ∧
        qLate.capLog = preparedConcreteSlicedForecastCapLog m M nX Jalloc
          Pdim cost pRadius gainLog Qstride Pchart childLog ∧
        qLate.Ctail = Real.exp (preparedConcreteSlicedForecastTailSiteLog m M nX Jalloc
          Pdim cost pRadius childLog) ∧
        (qLate.T : ℝ) ≤ Real.exp (preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
          Pdim cost pRadius gainLog Qstride Pchart childLog (Ecompare + 8)) ∧
        0 ≤ qLate.massLog ∧ 0 ≤ qLate.capLog ∧ 0 ≤ qLate.Pnative ∧
        0 ≤ qLate.massLog + Ecompare + 8 := by
  intro s qEarly hδEarly hHEarly hvEarly hTailEarly
  obtain ⟨qLate, hδ, hH, hv, hTail, hE, hNative, hMass, hCap, hCtail,
      hT, hMass0, hCap0, hNative0⟩ :=
    preparedConcreteSlicedForecastEarlyLogs (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
      hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
      inverse hinverse hchart hsourceBudget childLog (Ecompare + 8) hchildLog (by linarith)
  exact ⟨qLate, hδEarly.trans hδ.symm, hHEarly.trans hH.symm,
    hvEarly.trans hv.symm, hTailEarly.trans hTail.symm, hE,
    hNative, hMass, hCap, hCtail, hT, hMass0, hCap0, hNative0, by linarith⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem preparedConcreteSlicedForecastModelLogs {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4)
    (childLog localCap : ℝ) (hchildLog : 0 ≤ childLog) :
    let s := preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
      hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound radius T hT hradius inverse hinverse hchart hsourceBudget
    let capLog := preparedConcreteSlicedForecastCapLog m M nX Jalloc
      Pdim cost pRadius gainLog Qstride Pchart childLog
    let pForecast := max 0 (max localCap capLog)
    0 ≤ pForecast ∧ localCap ≤ pForecast ∧ capLog ≤ pForecast ∧
      ∀ {u : ℝ}, 0 ≤ u →
        let E := 2 * u + 4 * pForecast + 12
        0 ≤ E ∧ 0 ≤ u + 2 * pForecast + 1 ∧
        ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
          q.δ = preparedSlicedForecastDensity cost ∧
          q.Hchild = preparedSlicedForecastChildSize childLog ∧ q.v = cost + 1 ∧
          q.Ptail = preparedSlicedForecastTailCap cost ∧ q.E = E ∧
          q.Pnative = preparedConcreteSlicedForecastNativeLog m M nX Jalloc
            Pdim cost pRadius gainLog Qstride PF Pchart childLog E ∧
          q.massLog = preparedConcreteSlicedForecastMassLog m M nX Jalloc
            Pdim cost pRadius gainLog Qstride Pchart childLog E ∧
          q.capLog = capLog ∧
          q.Ctail = Real.exp (preparedConcreteSlicedForecastTailSiteLog m M nX Jalloc
            Pdim cost pRadius childLog) ∧
          (q.T : ℝ) ≤ Real.exp (preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
            Pdim cost pRadius gainLog Qstride Pchart childLog E) ∧
          0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧ 0 ≤ q.Pnative ∧
          q.capLog ≤ pForecast ∧ Real.exp q.capLog ≤ Real.exp pForecast := by
  intro s capLog pForecast
  have hpf : 0 ≤ pForecast := le_max_left _ _
  have hlocal : localCap ≤ pForecast := (le_max_left _ _).trans (le_max_right _ _)
  have hcap : capLog ≤ pForecast := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hpf, hlocal, hcap, ?_⟩
  intro u hu E
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨hE, by positivity, ?_⟩
  obtain ⟨q, hδ, hH, hv, hTail, hqE, hNative, hMass, hCap, hCtail,
      hT, hMass0, hCap0, hNative0⟩ :=
    preparedConcreteSlicedForecastEarlyLogs (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio
      hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
      inverse hinverse hchart hsourceBudget childLog E hchildLog hE
  have hqCap : q.capLog = capLog := hCap
  have hqbound : q.capLog ≤ pForecast := hqCap.le.trans hcap
  exact ⟨q, hδ, hH, hv, hTail, hqE, hNative, hMass, hqCap, hCtail,
    hT, hMass0, hCap0, hNative0, hqbound, Real.exp_le_exp.mpr hqbound⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ActualFixedSpatialSlicedForecastFromResidueBox
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def reparameterize
    (δslice' Ppres' : ℝ)
    (commonTuple : G → IntegerScalarCubeBox Empty S.value)
    (prescribed : ℕ → ℕ)
    (origin : ∀ p : path.primes, LayerSamplerLongVariables
      (allocatedShortAxis (I := I) U b S.value) G B → ZMod (p.val ^ path.exponent p.val))
    (hpres : ((∏ p : path.primes, p.val ^ prescribed p.val : ℕ) : ℝ) ≤ Real.exp Ppres')
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, δslice' ≤ width a p)
    (hlower : ∀ a p, 0 ≤ lower a p)
    (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1) :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice' P Pbad Ppres' where
  base := path.base
  noise := path.noise
  sample := path.sample
  hs := path.hs
  read := path.read
  readNoise := path.readNoise
  readProjection := path.readProjection
  center := path.center
  commonTuple := commonTuple
  primes := path.primes
  prime := path.prime
  exponent := path.exponent
  prescribed := prescribed
  origin := origin
  Rbad := path.Rbad
  hbad := path.hbad
  RbadBound := path.RbadBound
  presBound := hpres
  lower := lower
  width := width
  hwidth := hwidth
  hlower := hlower
  hcontained := hcontained
  detFalse := path.detFalse
  detTrue := path.detTrue
  hjac := path.hjac
  hinverse := path.hinverse

variable {keep : G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n) → Prop} [DecidablePred keep]
variable {step : ℕ}
variable (box : ResidueBoxSlice
  (fun k : {k // keep k} => Sum.elim (fun _ : G => S.value)
    (allocatedPrincipalSides B U b S) k.val) step)
variable (hlen : ∀ k, 0 < box.length k)
variable (fixed : {k // ¬keep k} → ℤ)
variable (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k <
  ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U b S) k.val : ℕ) : ℤ))
variable (hkernel : ∀ g, keep (Sum.inl g))
variable (hactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
  ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), keep (Sum.inr ⟨a.val,p⟩))
variable (hstep : 0 < step)
variable (hkernelLength : ∀ g, 2 ≤ box.length ⟨Sum.inl g, hkernel g⟩)
variable (hprescribed : ∀ p, path.prescribed p = padicValNat p step)
variable (horigin : ∀ (p : path.primes) (v : LayerSamplerLongVariables
    (allocatedShortAxis (I := I) U b S.value) G B),
  path.origin p v = ((Sum.elim
    (fun g => (box.start ⟨Sum.inl g,hkernel g⟩ : ℤ))
    (fun a => box.fiberParameterStart fixed (Sum.inr ⟨a.1.val,a.2⟩)) v : ℤ) :
      ZMod (p.val ^ path.exponent p.val)))
variable (hlower : ∀ a p, path.lower a p =
  (box.fiberParameterStart fixed (Sum.inr ⟨a.val,p⟩) : ℝ) /
    allocatedPrincipalSides B U b S ⟨a.val,p⟩)
variable (hwidth : ∀ a p, path.width a p =
  (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := step) (Sum.inr ⟨a.val,p⟩) : ℝ) *
    (box.fiberParameterLength (Sum.inr ⟨a.val,p⟩) - 1 : ℕ) /
      allocatedPrincipalSides B U b S ⟨a.val,p⟩)

noncomputable def withResidueBoxSlice :
    ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres where
  path := path
  step := step
  step_pos := hstep
  kernelLength g := box.length ⟨Sum.inl g, hkernel g⟩
  kernelStart g := box.start ⟨Sum.inl g, hkernel g⟩
  kernelLength_two := hkernelLength
  kernelInside g t := by
    constructor
    · positivity
    · exact_mod_cast box.inside ⟨Sum.inl g, hkernel g⟩ t.val t.isLt
  principalLength j := box.fiberParameterLength (Sum.inr j)
  principalStep j := ResidueBoxSlice.fiberParameterStride (keep := keep) (q := step) (Sum.inr j)
  principalStart j := box.fiberParameterStart fixed (Sum.inr j)
  principalLength_pos j := box.fiberParameterLength_pos hlen (Sum.inr j)
  principalInside := box.fiberPrincipalParameter_inside hlen fixed hfixed
  principalStep_active a p := by
    simp only [ResidueBoxSlice.fiberParameterStride, ite_eq_left (hactive a p)]
  prescribed_eq := hprescribed
  origin_eq := horigin
  lower_eq := hlower
  width_eq := hwidth

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialCenteredForecastModel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem forecastJacobianScaledExpansion_identity
    {Term Ω : Type*} [Fintype Term] (κ : ℝ) (coefficient : Term → ℂ)
    (atom : Term → Ω → ℂ) (u : Ω) :
    (∑ t, ((κ : ℂ) * coefficient t) * atom t u) =
      (κ : ℂ) * ∑ t, coefficient t * atom t u := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_assoc _ _ _

theorem forecastJacobianScaledExpansion_mass
    {Term : Type*} [Fintype Term] {κ mass : ℝ} (hκ : 0 ≤ κ)
    (coefficient : Term → ℂ) (hmass : (∑ t, ‖coefficient t‖) ≤ mass) :
    (∑ t, ‖(κ : ℂ) * coefficient t‖) ≤ κ * mass := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hmass hκ

theorem forecastJacobianScaledExpansion_error
    {Term Ω : Type*} [Fintype Term] {κ ε : ℝ} (hκ : 0 ≤ κ)
    (coefficient : Term → ℂ) (atom : Term → Ω → ℂ) (target : Ω → ℂ)
    (herror : ∀ u, ‖target u - ∑ t, coefficient t * atom t u‖ ≤ ε) :
    ∀ u, ‖(κ : ℂ) * target u - ∑ t, ((κ : ℂ) * coefficient t) * atom t u‖ ≤ κ * ε := by
  intro u
  rw [forecastJacobianScaledExpansion_identity, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (herror u) hκ

theorem forecastJacobianScaledExpansion_cap
    {Ω : Type*} {κ cap : ℝ} (hκ : 0 ≤ κ) (target : Ω → ℂ)
    (hcap : ∀ u, ‖target u‖ ≤ cap) :
    ∀ u, ‖(κ : ℂ) * target u‖ ≤ κ * cap := by
  intro u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
  exact mul_le_mul_of_nonneg_left (hcap u) hκ

namespace VectorPolynomial

theorem forecastJacobianScaledNativeExpansion
    {m : ℕ} {X Term Ω : Type*} [Fintype X] [Fintype Term]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (twists : Term → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (coefficient : Term → ℂ) (N : X → ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (sample : Ω → X → ℤ)
    (target : Ω → ℂ) {κ Pκ Pmass Pcap E : ℝ}
    (hκ : 0 ≤ κ) (hκbound : κ ≤ Real.exp Pκ)
    (hmass : (∑ t, ‖coefficient t‖) ≤ Real.exp Pmass)
    (hcap : ∀ u, ‖target u‖ ≤ Real.exp Pcap)
    (herror : ∀ u, ‖target u - ∑ t, coefficient t *
      (twists t).eval N poly (sample u)‖ ≤ Real.exp (-(E + Pκ))) :
    (∑ t, ‖(κ : ℂ) * coefficient t‖) ≤ Real.exp (Pκ + Pmass) ∧
      (∀ u, ‖(κ : ℂ) * target u‖ ≤ Real.exp (Pκ + Pcap)) ∧
      ∀ u, ‖(κ : ℂ) * target u - ∑ t, ((κ : ℂ) * coefficient t) *
        (twists t).eval N poly (sample u)‖ ≤ Real.exp (-E) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (forecastJacobianScaledExpansion_mass hκ coefficient hmass).trans
      (forecastJacobian_mass_exp_bound hκ hκbound le_rfl)
  · intro u
    exact (forecastJacobianScaledExpansion_cap hκ target hcap u).trans
      (forecastJacobian_mass_exp_bound hκ hκbound le_rfl)
  · intro u
    exact (forecastJacobianScaledExpansion_error hκ coefficient
      (fun t u => (twists t).eval N poly (sample u)) target herror u).trans
        (forecastJacobian_error_exp_bound hκbound)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance fixedSpatialScaledNativeForecastSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)

variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))

local notation "pathCoefficients" => allocatedOriginalSampleInactiveCoefficients B selected sample

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall sample hs hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

variable {Tsp : Type*} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ : ℝ) (hτ : 0 < τ)
variable (hdet0 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) false).det ≠ 0)
variable (hdet1 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true).det ≠ 0)
variable (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U b S.value a},
  4 ≤ Fintype.card (B a.val))
variable (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U b S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
variable {δslice : ℝ} (hδslice : 0 < δslice)
variable (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
variable (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1)
include hτ hwidth hlower hcontained hdet0 hdet1

theorem exists_fixedSpatialKernel_scaled_native_forecast_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (radius : ℝ≥0) (hr : 0 < radius) (hr3 : (3 : ℝ) ≤ radius)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hbudget : ∀ j, inverse j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (radius : ℝ) * R j)) ≤ 1 / 4)
    (hexhaustive : ∀ a, allocatedShortAxis (I := I) U b S.value a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let density := fixedSpatialKernelOriginalForecastDensity B U b S
      spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) hdet0 hdet1 hBactive lower width sample
    let cap := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true hdet1) hδslice
    let lip := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) false hdet0)
      (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp (fun k : Option G × X => (noise (Option.map Sum.inl (Prod.fst k), Prod.snd k) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k) true hdet1) hδslice
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    let H : ℝ := (cap : ℝ) + 1
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) * Lspatial
    let Lcoord := K * ∑ j, forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * radius)) * Lcoord
    ∀ {Pnative : ℝ}, 0 ≤ Pnative → v + Fintype.card A * O ≤ Pnative →
      (Lfactor : ℝ) ≤ Real.exp Pnative → (Lcoord : ℝ) ≤ Real.exp Pnative →
      (Lcut : ℝ) ≤ Real.exp Pnative →
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * Pnative + 3)) (Real.exp (3 * Pnative + 3))
        ⟨Real.exp (3 * Pnative + 3), Real.exp_nonneg _⟩,
        (∀ t, (twists t).modulus = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2 ∧
          (twists t).cover = orderOf t.1.val * commonSitePeriod (e t.1 t.2.1) t.2.2) ∧
        (∑ t : Term, ‖(κ : ℂ) * ((2 : ℂ) * coeff t)‖) ≤
          κ * (2 * H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O))) ∧
        ∀ (x : G → IntegerScalarCubeBox Empty S.value)
          (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ),
          ‖(κ : ℂ) * forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
            (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
            N (∏ a, (scale a : ℝ)) base physicalN τ o hb bW physicalPoly hphysical u -
              ∑ t : Term, ((κ : ℂ) * ((2 : ℂ) * coeff t)) * (twists t).eval physicalN physicalPoly u‖ ≤
            κ * (H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ)) := by
  intro density cap lip law Ch Pos instPos scale W O Ig weight H Lspatial Lfactor Lcoord Lcut
    Pnative hPnative hperiod hfactor hcoord hcut
  obtain ⟨e, he, twists, hmod, hmass, herror⟩ :=
    exists_fixedSpatialKernel_native_forecast_source
      (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
      (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
      (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
      (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
      (selected := selected) (hselected := hselected) (T := T) (hT := hT)
      (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
      (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize) (hR1 := hR1) (hsmall := hsmall)
      (sample := sample) (hs := hs) (hσ1 := hσ1) (L := L) (hL := hL)
      (hprimitive := hprimitive) (hB := hB) (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp)
      (physicalN := physicalN) (τ := τ) (hτ := hτ) (hdet0 := hdet0) (hdet1 := hdet1)
      (hBactive := hBactive) (lower := lower) (width := width)
      (hδslice := hδslice) (hwidth := hwidth) (hlower := hlower) (hcontained := hcontained)
      hPcap hpcap hPcapp hprimitiveCap
      o bW hb forward hforward K hK radius hr hr3 hradius inverse hinverse hchart hbudget hexhaustive
      hPnative hperiod hfactor hcoord hcut
  let _ : ∀ χ : Ch, Fintype (Pos χ) := instPos
  let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
  let _ : Fintype Term := by dsimp only [Term]; infer_instance
  let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
  refine ⟨e, he, twists, hmod, ?_, ?_⟩
  · exact forecastJacobianScaledExpansion_mass hκ (fun t : Term => (2 : ℂ) * coeff t) hmass
  · intro x physicalPoly hphysical
    exact forecastJacobianScaledExpansion_error hκ
      (fun t : Term => (2 : ℂ) * coeff t)
      (fun t u => (twists t).eval physicalN physicalPoly u) _
      (herror x physicalPoly hphysical)

end RationalSite
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

variable {A : Type} [Fintype A]

theorem target_norm_le
    (hm : 0 < m)
    (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale Pκ : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    (hPscale : 0 ≤ Pscale) (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (hδslice : 0 < δslice) (hP : 1 ≤ P) (hδinv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκcap : κ ≤ Real.exp Pκ) (u : integerBox physicalN) :
    ‖path.target selected hBactive o bW hb originalpoly hmem κ u‖ ≤
      Real.exp (Pκ + forecastOriginalSmoothBudget m P +
        D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8)) +
        (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m + 1) := by
  let _ := path.primeNeZero
  exact fixedSpatialKernel_scaled_forecast_early_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := path.primes) (Aexp := path.exponent) (epres := path.prescribed)
    (hPr := path.prime) (Dmod := Dmod) (hDmod := hDmod) (noise := path.noise)
    (rdeck := allocatedReadDeck path.read)
    (projection := fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
    (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := path.Rbad) (hbad := path.hbad) (base := path.base) (origin := path.origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall path.sample path.hs
    L hL hprimitiveCap hB hRinv hslots hPscale hPbad hPpres
    path.RbadBound path.presBound path.commonTuple physicalN τ spatialEquiv Wsp Lsp
    path.detFalse path.detTrue hBactive path.lower path.width hδslice
    path.hwidth path.hlower hP hδinv hX haxes hblocks path.hjac path.hinverse
    κ hκ hκcap o bW hb (path.physicalPolynomial originalpoly)
    (path.physicalPolynomial_mem originalpoly hmem) u.val

end ActualFixedSpatialForecastPath

namespace ActualFixedSpatialForecastSetup

variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

theorem target_norm_le
    (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (E : ℝ)
    (u : integerBox physicalN) :
    ‖path.target selected s.hBactive o bW hb originalpoly hmem s.κ u‖ ≤
      Real.exp (s.Pκ + (s.logs E).cap) := by
  let _ := s.selectedNonempty
  have h := path.target_norm_le s.hm s.hDmod selected s.hselected s.hD
    s.hPcap s.hpcap s.hPcapp s.hR1 s.hsmall s.L s.hL s.hprimitiveCap
    s.hB s.hRinv s.hslots s.hPscale s.hPbad s.hPpres s.hBactive s.hδslice
    s.hP s.hδsliceInv s.hX (s.haxes.trans s.hDP) s.hblocks
    o bW hb originalpoly hmem s.κ s.hκ s.hκcap u
  apply h.trans_eq
  congr 1
  dsimp only [logs, actualFixedSpatialForecastLogs]
  ring

end ActualFixedSpatialForecastSetup

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_actualFixedSpatialForecastFamily_of_certificate {E : ℝ} (hE : 0 ≤ E)
    {T : ℕ} {δ : ℝ}
    (hcert : ActualFixedSpatialPreparedCertificate (X := X) (J := J) B s.hδslice
      s.forward s.K s.radius τ s.hτ Dmod (Dmod + 1) s.P s.D s.Pbad s.Ppres
      (E + s.Pκ) (s.logs E) T δ)
    (hsize : T ≤ S.value) :
    let q := s.logs E
    let Path := ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres
    ∃ data : Path → ActualForecastData physicalN originalpoly
      q.native (s.Pκ + q.mass) (s.Pκ + q.cap) E,
      ∀ path, (data path).target = path.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data path).centerConstant = fun j => (path.center j).val := by
  classical
  intro q Path
  let _ := s.selectedNonempty
  have hq := s.logs_nonneg hE
  have hT := hcert.hT
  have hTv := hcert.hTv
  have hδ := hcert.hδ
  have hδb := hcert.hδb
  have hprepared := hcert.bounds
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hPcT : 1 ≤ s.Pcap * T := by
    calc
      1 = (1 : ℝ) * 1 := by norm_num
      _ ≤ s.Pcap * T := mul_le_mul s.hPcap hT1 (by norm_num) (zero_le_one.trans s.hPcap)
  have hPcExp : s.Pcap * T ≤ Real.exp (s.pcap + q.V) := by
    rw [Real.exp_add]
    exact mul_le_mul s.hPcapp hTv (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have hprimitive : scalarCubePrimitiveEnvelope Empty s.L 1 0 T ≤ s.Pcap * T := by
    have hx := scalarCubePrimitiveEnvelope_le_scaled Empty s.L 1 0 (show 1 ≤ T from hT)
    simp only [Fintype.card_empty, zero_add, pow_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right s.hprimitiveCap (Nat.cast_nonneg _))
  have hcardA : (Fintype.card A : ℝ) ≤ s.D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected s.hselected)).trans
      (allocatedIntegerAxes_card_le B (fun _ => Finset.univ : Fin m → Finset (Finset Empty)) s.hD)
  have hperiod : q.V + Fintype.card A * q.O ≤ q.native :=
    actualFixedSpatialForecastLogs_period_le_native m Dmod (Dmod + 1)
      s.hP s.hD.nonneg s.hpcap s.hPscale s.hPbad s.hPpres (add_nonneg hE s.hPκ)
      s.hPτ s.hPK s.hPF (Fintype.card A) hcardA
  have hone : (1 : ℝ) ≤ Real.exp (q.V + Fintype.card A * q.O) :=
    Real.one_le_exp (add_nonneg hq.V (mul_nonneg (Nat.cast_nonneg _) hq.O))
  have hIg : Real.exp (Fintype.card A *
      (allocatedInactivePointCapLog m s.D s.pcap 0 + 4 * (s.Pscale + 8))) ≤ Real.exp q.Pin := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hcardA (add_nonneg
      (allocatedInactivePointCapLog_nonneg m s.hD.nonneg s.hpcap (le_refl 0)) hq.W)
  have hdata : ∀ path : Path, ∃ data : ActualForecastData physicalN originalpoly
      q.native (s.Pκ + q.mass) (s.Pκ + q.cap) E,
      data.target = path.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        data.centerConstant = fun j => (path.center j).val := by
    intro path
    let _ := path.primeNeZero
    let N := ∏ p : path.primes, p.val ^ path.exponent p.val
    let _ : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
      (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
    let Out := Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
    let _ (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
      ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩
    have hOut : Fintype.card Out + 1 ≤ Dmod + 1 := by
      apply Nat.add_le_add_right
      change Fintype.card (Sigma _) ≤ Dmod
      rw [Fintype.card_sigma]
      exact (allocatedCongruenceRankOutput_sum_card_le (X := X) (E := Eout)
        s.hm (allocatedShortAxis (I := I) U b S.value)).trans s.hDmod
    have hpow : (T : ℝ) ^ (Fintype.card Out + 1) ≤ (T : ℝ) ^ (Dmod + 1) :=
      pow_le_pow_right₀ hT1 hOut
    let A₀ := fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp path.normalizedNoise false path.detFalse
    let A₁ := fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp path.normalizedNoise true path.detTrue
    let H := (fixedSpatialOriginalForecastCap B A₁ s.hδslice : ℝ) + 1
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    obtain ⟨hHbound, hLbound, herrorBound, hmassBound, hfactorBound, hcoord, hcut⟩ :=
      hprepared A₀ A₁ path.hjac path.hinverse
    have hfactor := (hfactorBound (Fintype.card A) 1 hcardA (by simpa only [Nat.cast_one, q, ActualFixedSpatialForecastSetup.logs] using hone)).2
    obtain ⟨e, he, twists, hmod, hmass, herror⟩ :=
      exists_fixedSpatialKernel_scaled_native_forecast_source
        (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
        (hm := s.hm) (Pr := path.primes) (Aexp := path.exponent) (epres := path.prescribed)
        (hPr := path.prime) (Dmod := Dmod) (hDmod := s.hDmod)
        (noise := path.noise) (rdeck := allocatedReadDeck path.read)
        (projection := fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
        (spatial := spatial) (kernel := kernel) (block := block)
        (Rbad := path.Rbad) (hbad := path.hbad) (base := path.base) (origin := path.origin)
        (selected := selected) (hselected := s.hselected) (T := T) (hT := hT)
        (hD := s.hD) (hP := hPcT) (hp := add_nonneg s.hpcap hq.V)
        (hv := hq.V) (hPp := hPcExp) (hTv := hTv) (hδ := hδ)
        (hE := hq.Esite) (hδE := hδb) (hsize := hsize) (hR1 := s.hR1) (hsmall := s.hsmall)
        (sample := path.sample) (hs := path.hs) (hσ1 := s.hσ1) (L := s.L) (hL := s.hL)
        (hprimitive := hprimitive) (hB := s.hB) (hPscale := s.hPscale)
        (hRinv := s.hRinv) (hslots := s.hslots)
        (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
        (τ := τ) (hτ := s.hτ) (hdet0 := path.detFalse) (hdet1 := path.detTrue)
        (hBactive := s.hBactive) (lower := path.lower) (width := path.width)
        (hδslice := s.hδslice) (hwidth := path.hwidth) (hlower := path.hlower)
        (hcontained := path.hcontained)
        s.hPcap s.hpcap s.hPcapp s.hprimitiveCap o bW hb s.forward s.hforward s.K s.hK
        s.radius (by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) s.hr3)) s.hr3 s.hradius
        s.inverse s.hinverse s.hchart s.hbudget s.hexhaustive s.κ s.hκ
        hq.native hperiod hfactor hcoord hcut
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    let _ : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by dsimp only [Pos]; infer_instance
    let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
    let _ : Fintype Term := by dsimp only [Term]; infer_instance
    let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
      path.base path.noise (allocatedReadDeck path.read)
      (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
    let pRat := crtPolynomialInputLaw (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val) (fun p : path.primes => path.prescribed p.val)
      (primePower_crt_coprime (fun p : path.primes => p.val)
        (fun p : path.primes => path.exponent p.val)
        (fun p => path.prime p.val p.property) Subtype.val_injective) path.origin
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    let coefficient := fun t : Term => (s.κ : ℂ) * ((2 : ℂ) *
      ((H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2))
    have hmfinal := hmass.trans (forecastJacobian_mass_exp_bound s.hκ s.hκcap
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _))
        (mul_nonneg (by norm_num) hH)).trans (hmassBound (Fintype.card A) hcardA)))
    have hefinal : ∀ u : integerBox physicalN,
        ‖path.target selected s.hBactive o bW hb originalpoly hmem s.κ u -
          ∑ t : Term, coefficient t * (twists t).eval physicalN (path.physicalPolynomial originalpoly) u.val‖ ≤
        Real.exp (-E) := by
      intro u
      have hx := herror path.commonTuple (path.physicalPolynomial originalpoly)
        (path.physicalPolynomial_mem originalpoly hmem) u.val
      apply hx.trans
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hpow (le_of_lt hδ))) hH) s.hκ)
      exact (mul_le_mul_of_nonneg_left
        (herrorBound path.Rbad (∏ p : path.primes, p.val ^ path.prescribed p.val) _
          hIg path.RbadBound path.presBound) s.hκ).trans
          (forecastJacobian_error_exp_bound s.hκcap)
    refine ⟨{
      target := path.target selected s.hBactive o bW hb originalpoly hmem s.κ,
      centerConstant := fun j => (path.center j).val,
      Term := Term,
      coefficient := coefficient,
      twists := twists,
      cap := ?_,
      mass := hmfinal,
      approximation := hefinal }, rfl, rfl⟩
    intro u
    exact s.target_norm_le path o bW hb originalpoly hmem E u
  choose data hdataSpec using hdata
  exact ⟨data, hdataSpec⟩

theorem exists_actualFixedSpatialForecastFamily {E : ℝ} (hE : 0 ≤ E) :
    let q := s.logs E
    let Path := ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres
    ∃ (T : ℕ) (δ : ℝ), 0 < T ∧ (T : ℝ) ≤ Real.exp q.V ∧ 0 < δ ∧
      δ ≤ 1 ∧ δ⁻¹ ≤ Real.exp q.Esite ∧
      (T ≤ S.value → ∃ data : Path → ActualForecastData physicalN originalpoly
        q.native (s.Pκ + q.mass) (s.Pκ + q.cap) E,
        ∀ path, (data path).target = path.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
          (data path).centerConstant = fun j => (path.center j).val) := by
  intro q Path
  have hr : (1 : ℝ≥0) ≤ s.radius := by
    exact_mod_cast (le_trans (by norm_num : (1 : ℝ) ≤ 3) s.hr3)
  obtain ⟨T, δ, hcert⟩ := exists_actualFixedSpatialPreparedCertificate
    Dmod (Dmod + 1) B s.hP s.hδslice s.hδsliceInv s.hX s.hblocks
    s.forward s.K s.radius s.hD.nonneg s.hDP s.haxes s.hdim s.hpcap
    s.hPscale s.hPbad s.hPpres (add_nonneg hE s.hPκ) s.hPτ s.hPK s.hPF
    s.hτ s.hτinv s.hforwardBound s.hKBound hr
  refine ⟨T, δ, hcert.hT, hcert.hTv, hcert.hδ, hcert.hδ1, hcert.hδb, ?_⟩
  intro hsize
  exact exists_actualFixedSpatialForecastFamily_of_certificate selected s o bW hb
    originalpoly hmem hE hcert hsize

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

theorem exists_actualFixedSpatialForecastFamily_option_of_certificate
    {E : ℝ} (hE : 0 ≤ E) {T : ℕ} {δ : ℝ}
    (hcert : ActualFixedSpatialPreparedCertificate (X := X) (J := J)
      B s.hδslice s.forward s.K s.radius τ s.hτ Dmod (Dmod + 1)
      s.P s.D s.Pbad s.Ppres (E + s.Pκ) (s.logs E) T δ)
    (hsize : T ≤ S.value) :
    let q := s.logs E
    let Path := ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres
    ∃ data : Option Path → ActualForecastData physicalN originalpoly
        q.native (s.Pκ + q.mass) (s.Pκ + q.cap) E,
      (∀ path, (data (some path)).target =
          path.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data (some path)).centerConstant = fun j => (path.center j).val) ∧
      (data none).target = (fun _ => 0) ∧
      (data none).centerConstant = (fun _ _ => 0) ∧
      (∀ f v, ‖(data f).target v‖ ≤ Real.exp (s.Pκ + q.cap)) ∧
      (∀ f, (∑ i, ‖(data f).coefficient i‖) ≤ Real.exp (s.Pκ + q.mass)) ∧
      (∀ f v, ‖(data f).target v - ∑ i, (data f).coefficient i *
        ((data f).twists i).eval physicalN
          (fun j => subtractConstant ((data f).centerConstant j) (originalpoly j)) v.val‖ ≤
        Real.exp (-E)) := by
  intro q Path
  obtain ⟨data, hdata⟩ := exists_actualFixedSpatialForecastFamily_of_certificate
    (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
    (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
    selected s o bW hb originalpoly hmem hE hcert hsize
  refine ⟨actualForecastOptionFamily data, ?_, rfl, rfl, ?_⟩
  · intro path
    exact hdata path
  · exact actualForecastOptionFamily_bounds data

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}

variable {A : Type} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)

theorem exists_actualFixedSpatial_centered_forecast_model
    [∀ i, NeZero (physicalN i)]
    {Center Ω Site : Type*} [MeasurableSpace Center]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Site] [Nonempty Site]
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : Measure Center) [IsProbabilityMeasure μ]
    (law : Center → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Ω → Site → integerBox physicalN)
    (site : Ω → Site → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset Site)
    (tests : ∀ z, Tests z → Site → ℂ)
    {Eapprox : ℝ} {Tcert : ℕ} {δ : ℝ}
    (hcert : ActualFixedSpatialPreparedCertificate (X := X) (J := J)
      B s.hδslice s.forward s.K s.radius τ s.hτ Dmod (Dmod + 1)
      s.P s.D s.Pbad s.Ppres (Eapprox + s.Pκ) (s.logs Eapprox) Tcert δ)
    (hcertSize : Tcert ≤ S.value)
    {localBudget u p Pmodel K C εtail : ℝ}
    (hlocalBudget : 0 ≤ localBudget) (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hK : 0 ≤ K) (hC : 1 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (happroxPrecision : 2 * u + 4 * p + 12 ≤ Eapprox)
    (hcapLog : s.Pκ + (s.logs Eapprox).cap ≤ p)
    (hmodelPrecision : u + 2 * p +
      max (max localBudget (3 * (s.logs Eapprox).native + 3))
        (2 * u + 4 * p + (s.Pκ + (s.logs Eapprox).mass) + 20) + 32 ≤ Pmodel)
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsliceSize : ∀ z j, (Fintype.card Site : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ v, ‖signal v‖ ≤ 1) →
      (∀ v, v ∉ integerBox physicalN → signal v = 0) →
      forecastAugmentedUnitThreshold u p K C (Real.exp (s.Pκ + (s.logs Eapprox).cap)) ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp localBudget) (Real.exp localBudget)
          ⟨Real.exp localBudget, Real.exp_nonneg _⟩)
        (G : integerBox physicalN → ℂ),
        Nonempty (NativeSampleModel (1 : X → ℕ) 0 localBudget
          (fun v : integerBox physicalN => v.val) G) ∧
        Real.exp (-localBudget) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox physicalN)
          (integerBox_nonempty physicalN)).correlation (fun v => signal v.val)
          (fun v => star (W.eval physicalN originalpoly v.val) * G v)‖)
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox physicalN)
      (integerBox_nonempty physicalN)).excessMass
        ((centeredFiniteMarginal μ law hweight).siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy Pmodel)
    (input : integerBox physicalN → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let q := s.logs Eapprox
    let Path := ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres
    ∃ data : Option Path → ActualForecastData physicalN originalpoly
        q.native (s.Pκ + q.mass) (s.Pκ + q.cap) Eapprox,
      (∀ path, (data (some path)).target =
          path.target selected s.hBactive o bW hb originalpoly hmem s.κ ∧
        (data (some path)).centerConstant = fun j => (path.center j).val) ∧
      (data none).target = (fun _ => 0) ∧
      (data none).centerConstant = (fun _ _ => 0) ∧
    let commonBudget := max localBudget (3 * q.native + 3)
    let Q := max commonBudget (2 * u + 4 * p + (s.Pκ + q.mass) + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox physicalN → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox physicalN → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : X → ℕ) 0 commonBudget
        (fun v : integerBox physicalN => v.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (v : integerBox physicalN) => W.eval physicalN originalpoly v.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox physicalN)
        (integerBox_nonempty physicalN)).correlation err (data f).target‖ ≤ Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : Center × Ω → ℂ, Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ law) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤ Real.exp (-u) := by
  intro q Path
  have hEapprox : 0 ≤ Eapprox := by linarith
  have hq := s.logs_nonneg hEapprox
  obtain ⟨data, hdata, hzero, hzeroCenter, hcap, hmass, happrox⟩ :=
    exists_actualFixedSpatialForecastFamily_option_of_certificate
      (hR := hR) (hσ := hσ) (spatial := spatial) (kernel := kernel) (block := block)
      (spatialEquiv := spatialEquiv) (Wsp := Wsp) (Lsp := Lsp) (physicalN := physicalN)
      selected s o bW hb originalpoly hmem hEapprox hcert hcertSize
  refine ⟨data, hdata, hzero, hzeroCenter, ?_⟩
  exact exists_centered_forecast_twist_model physicalN originalpoly localBudget q.native
    hlocalBudget hq.native μ law hweight physical site hphysical slices tests
    (fun f => (data f).target) hu hp (add_nonneg s.hPκ hq.mass) hK hC
    (Real.exp_nonneg _) hKp hCp (Real.exp_le_exp.mpr hcapLog) hmodelPrecision
    hslices hsliceSize htests hcap hdetect (fun f => (data f).Term)
    (fun f => (data f).coefficient) (fun f => (data f).centerConstant)
    (fun f => (data f).twists) hmass
    (fun f v => (happrox f v).trans (Real.exp_le_exp.mpr (neg_le_neg happroxPrecision)))
    hexcess htail input hinput

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedRecoveredChartSlow
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {m : ℕ} {G : Type*} {X : Type} [Fintype G] {I E : Fin m → Type*} {J : Fin m → Type}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_pulled_slow
    [Fintype X]
    {L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (basis : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (basis '' {i | j ≤ ω i}))
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {budget : ℝ} (hcontrol : NilpotentLieFiltration.FullChartControlledFactors F basis ω hF J poly N left right budget)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)

    : F.SymbolSlowBound basis ω hF (fun _ : LayerSamplerVariables G I n B => 1)
      (layerSamplerBox B U b S)
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
      (F.realSymbolHomogeneousPullbackHom basis ω hF (fullTaggedVariableWeight (X := X) J)
        (fun _ : LayerSamplerVariables G I n B => 1)
        (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
          (integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) z))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _) left) := by
  apply NilpotentLieFiltration.FullChartControlledFactors.homogeneousPullback_slow
    F basis ω hF J poly N left right hcontrol
  · intro k
    exact lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  · have hdim : (1 : ℝ) ≤ ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    simpa only [one_mul] using
      mul_le_mul hm (one_le_pow₀ hdim (n := m)) (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  · exact h.integerFullChart_normalized_top_mass B U b hb o S hR hσ poly hm hp c a N hN
      hτ hτ1 hξ v hv sample read hσ1 C hC hchart hsmall

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_frozen_pulled_slow
    [Fintype X]
    {L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (basis : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (basis '' {i | j ≤ ω i}))
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {budget : ℝ} (hcontrol : NilpotentLieFiltration.FullChartControlledFactors F basis ω hF J poly N left right budget)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)

    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    : F.SymbolSlowBound basis ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
      (fun i : {i // keep i} => layerSamplerBox B U b S i.val)
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
      (F.realSymbolHomogeneousPullbackHom basis ω hF (fullTaggedVariableWeight (X := X) J)
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
          (integerSampledRealChart (fun z => freezePolynomial keep fixed
            (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) z))
        (fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _) left) := by
  apply NilpotentLieFiltration.FullChartControlledFactors.homogeneousPullback_slow
    F basis ω hF J poly N left right hcontrol
  · intro k
    exact lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k.val)
  · have hdim : (1 : ℝ) ≤ ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    simpa only [one_mul] using
      mul_le_mul hm (one_le_pow₀ hdim (n := m)) (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  · exact h.integerFullChart_frozen_normalized_top_mass B U b hb o S hR hσ poly hm hp c a N hN
      hτ hτ1 hξ v hv sample read hσ1 C hC hchart hsmall keep fixed

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedControlledFrozenPullbacks
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped TensorProduct Classical

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
variable {I Deck J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {Rad σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U btag Rad σ)
variable (hRad : ∀ j, 0 < Rad j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)
variable {L ι : Type} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
variable (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem FullChartControlledFactors.exists_allocated_frozen_pullbacks
    (left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (N : X → ℕ) (hN : ∀ i, 0 < N i) {budget allowance : ℝ}
    (hcontrol : FullChartControlledFactors F b ω hF J poly N left right budget)
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((m + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m) ^ s)
        ≤ allowance) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      ∀ (c : ∀ j, U j) (origin : X → ℤ)
        (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
        (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ),
      AllocatedCenteredFramedRecoveredSampleAt B U btag hbtag otag S hRad hσ
        poly hm c origin v sample read →
      ∀ (keep : LayerSamplerVariables G I n B → Prop)
        (fixed : {i // ¬keep i} → ℤ),
      let β := allocatedFrozenIntegerFullChart B U btag otag poly hm c origin v sample keep fixed
      let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
        (fun i => sampledTopPhase_coordinate_homogeneous (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
      (∀ l : ℕ, q ∣ l → F.SymbolRationalGrid b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) l (pull right)) ∧
      ∀ {τ ξ : ℝ}, 0 < τ → τ ≤ 1 → ξ ≤ 1 →
      v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths
          (allocatedPhysicalRootBudget B U btag S (fun _ => 0)) τ ξ N) 1 →
      (∀ j, σ j ≤ 1) →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      ∀ Cgeo : Fin m → ℝ, (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1) →
      F.SymbolSlowBound b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => ((Sum.elim (fun _ : G => S.value)
          (allocatedPrincipalSides B U btag S) i.val : ℕ) : ℝ)) allowance (pull left) := by
  have hc := hcontrol
  obtain ⟨q, hq, hqB, Echart, hchart, hbound, hgrid⟩ := hc
  refine ⟨q, hq, hqB, ?_⟩
  intro c origin v sample read hread keep fixed
  dsimp only
  constructor
  · intro l hql
    apply F.symbolRationalGrid_mono b ω hF _ hq hql
    exact F.symbolRationalGrid_integerTopPullback_of_coefficientGrid b ω hF
      (fullTaggedVariableWeight J) (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
      (allocatedFrozenIntegerFullChart B U btag otag poly hm c origin v sample keep fixed)
      q right hgrid
  · intro τ ξ hτ hτ1 hξ hv hσ1 hpoly Cgeo hCgeo hgeo hsmall
    have hs := hread.integerFullChart_frozen_pulled_slow B U btag hbtag otag S hRad hσ
      poly hm F b ω hF left right hpoly c origin N hN hcontrol hτ hτ1 hξ
      v hv sample read hσ1 Cgeo hCgeo hgeo hsmall keep fixed
    have hs' := F.symbolSlowBound_mono b ω hF
      (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
      (fun i : {i // keep i} => layerSamplerBox B U btag S i.val)
      (fun i => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U btag S i.val))
      hallowance _ hs
    simp_rw [allocatedParameterBox_side_eq] at hs'
    unfold allocatedFrozenIntegerFullChart
    exact hs'

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateAxisFreezingConclusion
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost shortCost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)

def keptInclusion (i : {i // keep i}) : C.Variables := ⟨i.val, hkeep i.val i.property⟩

noncomputable def axisSlice : ResidueBoxSlice
    (fun i : {i // keep i} => A.sides i.val) C.step :=
  C.slice.comap (C.keptInclusion keep hkeep)

variable (fixed : {i : C.Variables // ¬keep i.val} → ℤ)

noncomputable def axisPoint (u : {i // keep i} → ℤ) : C.Variables → ℤ :=
  fun i => if hi : keep i.val then u ⟨i.val, hi⟩ else fixed ⟨i, hi⟩

noncomputable def axisFixed : {i // ¬keep i} → ℤ :=
  fun i => if hi : C.keep i.val then fixed ⟨⟨i.val, hi⟩, i.property⟩ else C.fixed ⟨i.val, hi⟩

variable (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
    (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

noncomputable abbrev freezeAxes : AllocatedExternalLocalChart (E := E) A (max cost shortCost) where
  path := C.path
  path_supported := C.path_supported
  centerLift := C.centerLift
  center_eq := C.center_eq
  sample := C.sample
  read := C.read
  recovered := C.recovered
  keep := keep
  fixed := C.axisFixed keep fixed
  fixed_in_box i := by
    dsimp only [axisFixed]
    split_ifs with hi
    · exact Finset.mem_Ico.mp (C.slice.progression_inside ⟨i.val, hi⟩ (hfixed ⟨⟨i.val, hi⟩, i.property⟩))
    · exact C.fixed_in_box ⟨i.val, hi⟩
  step := C.step
  step_pos := C.step_pos
  slice := C.axisSlice keep hkeep
  dense := (C.slice.comap_isDenseCommonStrideBox C.step_pos C.dense
    (C.keptInclusion keep hkeep)).mono (le_max_left _ _)

@[simp] theorem freezeAxes_path :
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).path = C.path := rfl

@[simp] theorem freezeAxes_centerLift :
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).centerLift = C.centerLift := rfl

theorem freezeAxes_parameter (u : {i // keep i} → ℤ) :
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).parameter u =
      C.parameter (C.axisPoint keep fixed u) := by
  funext i
  by_cases hk : keep i
  · have hc := hkeep i hk
    simp [parameter, freezeAxes, axisPoint, finiteSplitPoint, hk, hc]
  · by_cases hc : C.keep i
    · simp [parameter, axisFixed, axisPoint, finiteSplitPoint, hk, hc]
    · simp [parameter, axisFixed, finiteSplitPoint, hk, hc]

theorem freezeAxes_physical (u : {i // keep i} → ℤ) :
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).physical u =
      C.physical (C.axisPoint keep fixed u) := by
  unfold physical
  rw [C.freezeAxes_parameter keep hkeep fixed hfixed]

theorem freezeAxes_chartValues (u : {i // keep i} → ℤ) :
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).chartValues u =
      C.chartValues (C.axisPoint keep fixed u) := by
  funext i
  change MvPolynomial.eval u (freezePolynomial keep (C.axisFixed keep fixed) _) =
    MvPolynomial.eval (C.axisPoint keep fixed u) (freezePolynomial C.keep C.fixed _)
  rw [freezePolynomial_eval, freezePolynomial_eval]
  apply congrArg (fun x => MvPolynomial.eval x _)
  exact C.freezeAxes_parameter (shortCost := shortCost) keep hkeep fixed hfixed u

noncomputable def axisPolynomial (i : C.Variables) : MvPolynomial {i // keep i} ℝ :=
  if hi : keep i.val then MvPolynomial.X ⟨i.val, hi⟩ else MvPolynomial.C (fixed ⟨i, hi⟩ : ℝ)

theorem axisPolynomial_support (i : C.Variables) :
    C.axisPolynomial keep fixed i ∈ weightedSupportLE (fun _ => 1) 1 := by
  by_cases hi : keep i.val
  · rw [axisPolynomial, dite_eq_left hi]
    exact weightedSupportLE_X (R := ℝ) (fun _ : {i // keep i} => 1) ⟨i.val, hi⟩
  · rw [axisPolynomial, dite_eq_right hi]
    exact weightedSupportLE_C (fun _ : {i // keep i} => 1) 1 (fixed ⟨i, hi⟩ : ℝ)

theorem axisPolynomial_eval (u : {i // keep i} → ℤ) (i : C.Variables) :
    MvPolynomial.eval (fun k => (u k : ℝ)) (C.axisPolynomial keep fixed i) =
      (C.axisPoint keep fixed u i : ℝ) := by
  by_cases hi : keep i.val <;> simp [axisPolynomial, axisPoint, hi]

include hfixed in

theorem axisPoint_mem {u : {i // keep i} → ℤ}
    (hu : u ∈ (C.axisSlice keep hkeep).integerPoints) :
    C.axisPoint keep fixed u ∈ C.slice.integerPoints := by
  apply (C.slice.mem_integerPoints_iff _).mpr
  have hu' := ((C.axisSlice keep hkeep).mem_integerPoints_iff _).mp hu
  intro i
  by_cases hi : keep i.val
  · simpa only [axisPoint, dite_eq_left hi, axisSlice, ResidueBoxSlice.comap, keptInclusion] using hu' ⟨i.val, hi⟩
  · simpa only [axisPoint, dite_eq_right hi] using hfixed ⟨i, hi⟩

def axisCoordinateEquiv : ({i // keep i} → ℤ) ≃
    ({i : C.Variables // keep i.val} → ℤ) where
  toFun u i := u ⟨i.val.val, i.property⟩
  invFun v i := v ⟨C.keptInclusion keep hkeep i, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem axisSlice_expect (f : (C.Variables → ℤ) → ℝ) :
    (𝔼 u ∈ (C.axisSlice keep hkeep).integerPoints, f (C.axisPoint keep fixed u)) =
      𝔼 u ∈ (C.slice.coordinateProjection (fun i : C.Variables => keep i.val)).integerPoints,
        f (finiteSplitPoint (fun i : C.Variables => keep i.val) u fixed) := by
  apply Finset.expect_equiv (C.axisCoordinateEquiv keep hkeep)
  · intro u
    rw [ResidueBoxSlice.mem_integerPoints_iff, ResidueBoxSlice.mem_integerPoints_iff]
    constructor
    · intro hu i
      exact hu ⟨i.val.val, i.property⟩
    · intro hu i
      exact hu ⟨C.keptInclusion keep hkeep i, i.property⟩
  · intro u _
    rfl

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable {cost shortCost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

noncomputable def axisOrbit : D.filtration.realification.PolynomialOrbit
    (fun _ : {i // keep i} => 1) :=
  D.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
    (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) candidate.orbit

theorem axisOrbit_eval (u : {i // keep i} → ℤ) :
    D.filtration.realification.polynomialOrbitEval (fun _ => 1) u
      (candidate.axisOrbit keep fixed) =
      D.filtration.realification.polynomialOrbitEval (fun _ => 1)
        (C.axisPoint keep fixed u) candidate.orbit := by
  simpa only [axisOrbit, C.axisPolynomial_eval, polynomialOrbitRealEval_integer] using
    D.filtration.polynomialOrbitRealChart_realEval (fun _ => 1) (fun _ => 1)
      (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed)
      candidate.orbit (fun i => (u i : ℝ))

noncomputable def freezeAxes : AllocatedExternalLocalCandidate
    (C.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed) D Fmark φ marked where
  orbit := candidate.axisOrbit keep fixed
  mark_on_slice u hu := by
    rw [candidate.axisOrbit_eval, C.freezeAxes_chartValues]
    exact candidate.mark_on_slice _ (C.axisPoint_mem keep hkeep fixed hfixed hu)

theorem freezeAxes_value (u : {i // keep i} → ℤ) :
    (candidate.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).value u =
      candidate.value (C.axisPoint keep fixed u) := by
  change QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ => 1) u (candidate.axisOrbit keep fixed)) = _
  rw [candidate.axisOrbit_eval]
  rfl

theorem freezeAxes_score (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ) :
    (candidate.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).score observable weight =
      𝔼 u ∈ (C.axisSlice keep hkeep).integerPoints,
        (weight (C.physical (C.axisPoint keep fixed u)) *
          observable (C.physical (C.axisPoint keep fixed u))
            (candidate.value (C.axisPoint keep fixed u))).re := by
  simp only [score, C.freezeAxes_physical, candidate.freezeAxes_value, Complex.re_expect]

noncomputable def freezeAxesScore (observable : (X → ℤ) → D.Space → ℂ)
    (weight : (X → ℤ) → ℂ) : ℝ :=
  (candidate.freezeAxes (shortCost := shortCost) keep hkeep fixed hfixed).score observable weight

theorem exists_freezeAxes (observable : (X → ℤ) → D.Space → ℂ)
    (weight : (X → ℤ) → ℂ) {a : ℝ} (hscore : a ≤ candidate.score observable weight) :
    ∃ fixed : {i : C.Variables // ¬keep i.val} → ℤ,
      (∀ i, fixed i ∈ integerProgressionSupport
        (C.slice.start i.val : ℤ) C.step (C.slice.length i.val)) ∧
      a ≤ 𝔼 u ∈ (C.axisSlice keep hkeep).integerPoints,
        (weight (C.physical (C.axisPoint keep fixed u)) *
          observable (C.physical (C.axisPoint keep fixed u))
            (candidate.value (C.axisPoint keep fixed u))).re := by
  let f : (C.Variables → ℤ) → ℝ := fun u =>
    (weight (C.physical u) * observable (C.physical u) (candidate.value u)).re
  have hmean : a ≤ 𝔼 u ∈ C.slice.integerPoints, f u := by
    simpa only [score, Complex.re_expect] using hscore
  obtain ⟨fixed, hfixed, _, hmean'⟩ := C.slice.exists_coordinate_fiber_score C.step_pos
    (C.slice.length_pos_of_dense C.dense) (fun i : C.Variables => keep i.val) f hmean
  refine ⟨fixed, hfixed, ?_⟩
  exact (C.axisSlice_expect keep hkeep fixed f).symm ▸ hmean'

end AllocatedExternalLocalCandidate

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] polynomialOrbitRealChart
  integerProgressionSupport IsDenseCommonStrideBox ResidueBoxSlice.integerPoints

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

noncomputable abbrev restrictAxes : AllocatedExternalLocalChart (E := E) A cost where
  path := C.path
  path_supported := C.path_supported
  centerLift := C.centerLift
  center_eq := C.center_eq
  sample := C.sample
  read := C.read
  recovered := C.recovered
  keep := keep
  fixed := C.axisFixed keep fixed
  fixed_in_box := (C.freezeAxes (shortCost := cost) keep hkeep fixed hfixed).fixed_in_box
  step := C.step
  step_pos := C.step_pos
  slice := C.axisSlice keep hkeep
  dense := C.slice.comap_isDenseCommonStrideBox C.step_pos C.dense
    (C.keptInclusion keep hkeep)

@[simp] theorem restrictAxes_path :
    (C.restrictAxes keep hkeep fixed hfixed).path = C.path := rfl

@[simp] theorem restrictAxes_centerLift :
    (C.restrictAxes keep hkeep fixed hfixed).centerLift = C.centerLift := rfl

theorem restrictAxes_parameter (u : {i // keep i} → ℤ) :
    (C.restrictAxes keep hkeep fixed hfixed).parameter u =
      C.parameter (C.axisPoint keep fixed u) :=
  C.freezeAxes_parameter (shortCost := cost) keep hkeep fixed hfixed u

theorem restrictAxes_physical (u : {i // keep i} → ℤ) :
    (C.restrictAxes keep hkeep fixed hfixed).physical u =
      C.physical (C.axisPoint keep fixed u) :=
  C.freezeAxes_physical (shortCost := cost) keep hkeep fixed hfixed u

theorem restrictAxes_chartValues (u : {i // keep i} → ℤ) :
    (C.restrictAxes keep hkeep fixed hfixed).chartValues u =
      C.chartValues (C.axisPoint keep fixed u) :=
  C.freezeAxes_chartValues (shortCost := cost) keep hkeep fixed hfixed u

theorem axisSlice_complexMean (f : (C.Variables → ℤ) → ℂ) :
    (𝔼 u ∈ (C.axisSlice keep hkeep).integerPoints, f (C.axisPoint keep fixed u)) =
      𝔼 u ∈ (C.slice.coordinateProjection (fun i : C.Variables => keep i.val)).integerPoints,
        f (finiteSplitPoint (fun i : C.Variables => keep i.val) u fixed) := by
  apply Finset.expect_equiv (C.axisCoordinateEquiv keep hkeep)
  · intro u
    rw [ResidueBoxSlice.mem_integerPoints_iff, ResidueBoxSlice.mem_integerPoints_iff]
    constructor
    · intro hu i
      exact hu ⟨i.val.val, i.property⟩
    · intro hu i
      exact hu ⟨C.keptInclusion keep hkeep i, i.property⟩
  · intro u _
    rfl

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

noncomputable def restrictAxes : AllocatedExternalLocalCandidate
    (C.restrictAxes keep hkeep fixed hfixed) D Fmark φ marked where
  orbit := candidate.axisOrbit keep fixed
  mark_on_slice u hu := by
    rw [candidate.axisOrbit_eval, C.restrictAxes_chartValues]
    exact candidate.mark_on_slice _ (C.axisPoint_mem keep hkeep fixed hfixed hu)

theorem restrictAxes_value (u : {i // keep i} → ℤ) :
    (candidate.restrictAxes keep hkeep fixed hfixed).value u =
      candidate.value (C.axisPoint keep fixed u) := by
  change QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval (fun _ => 1) u
    (candidate.axisOrbit keep fixed)) = _
  rw [candidate.axisOrbit_eval]
  rfl

theorem localLaw_complexMean_parameter_value
    (test : (LayerSamplerVariables G I n B → ℤ) → D.Space → ℂ) :
    C.localLaw.complexMean (fun site => test site.val (candidate.siteValue site)) =
      𝔼 u ∈ C.slice.integerPoints, test (C.parameter u) (candidate.value u) := by
  simpa only [siteValue, C.retainedParameter_parameter] using
    C.localLaw_complexMean_parameter
      (fun x => test x (candidate.value (C.retainedParameter x)))

theorem restrictAxes_complexMean
    (test : (LayerSamplerVariables G I n B → ℤ) → D.Space → ℂ) :
    (C.restrictAxes keep hkeep fixed hfixed).localLaw.complexMean (fun site =>
      test site.val ((candidate.restrictAxes keep hkeep fixed hfixed).siteValue site)) =
      𝔼 u ∈ (C.axisSlice keep hkeep).integerPoints,
        test (C.parameter (C.axisPoint keep fixed u))
          (candidate.value (C.axisPoint keep fixed u)) := by
  rw [(candidate.restrictAxes keep hkeep fixed hfixed).localLaw_complexMean_parameter_value]
  simp only [restrictAxes_value, C.restrictAxes_parameter]

theorem exists_restrictAxes_norm
    (test : (LayerSamplerVariables G I n B → ℤ) → D.Space → ℂ) :
    ∃ fixed : {i : C.Variables // ¬keep i.val} → ℤ,
      ∃ hfixed : ∀ i : {i : C.Variables // ¬keep i.val}, fixed i ∈ integerProgressionSupport
        (C.slice.start i.val : ℤ) C.step (C.slice.length i.val),
      ‖C.localLaw.complexMean (fun site => test site.val (candidate.siteValue site))‖ ≤
        ‖(C.restrictAxes keep hkeep fixed hfixed).localLaw.complexMean (fun site =>
          test site.val ((candidate.restrictAxes keep hkeep fixed hfixed).siteValue site))‖ := by
  let f : (C.Variables → ℤ) → ℂ :=
    fun u => test (C.parameter u) (candidate.value u)
  obtain ⟨fixed, hfixed, _, hnorm⟩ := C.slice.exists_coordinate_fiber_norm C.step_pos
    (C.slice.length_pos_of_dense C.dense) (fun i : C.Variables => keep i.val) f
  refine ⟨fixed, hfixed, ?_⟩
  rw [candidate.localLaw_complexMean_parameter_value,
    candidate.restrictAxes_complexMean keep hkeep fixed hfixed,
    C.axisSlice_complexMean keep hkeep fixed f]
  exact hnorm

theorem exists_restrictAxes_site_norm (test : A.Site → D.Space → ℂ) :
    ∃ fixed : {i : C.Variables // ¬keep i.val} → ℤ,
      ∃ hfixed : ∀ i : {i : C.Variables // ¬keep i.val}, fixed i ∈ integerProgressionSupport
        (C.slice.start i.val : ℤ) C.step (C.slice.length i.val),
      ‖C.localLaw.complexMean (fun site => test site (candidate.siteValue site))‖ ≤
        ‖(C.restrictAxes keep hkeep fixed hfixed).localLaw.complexMean (fun site =>
          test site ((candidate.restrictAxes keep hkeep fixed hfixed).siteValue site))‖ := by
  let extension : (LayerSamplerVariables G I n B → ℤ) → D.Space → ℂ :=
    fun x y => if hx : x ∈ integerBox A.sides then test ⟨x, hx⟩ y else 0
  obtain ⟨fixed, hfixed, hnorm⟩ := candidate.exists_restrictAxes_norm keep hkeep extension
  refine ⟨fixed, hfixed, ?_⟩
  have he (site : A.Site) (y : D.Space) : extension site.val y = test site y := by
    simp only [extension, dite_eq_left site.property]
  simpa only [he] using hnorm

end AllocatedExternalLocalCandidate

end Erdos3.VectorPolynomial

end

section

universe u

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I Deck J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {cost : ℝ}

namespace AllocatedExternalLocalChart

variable (C : AllocatedExternalLocalChart (E := Deck) A cost)
    (keep : LayerSamplerVariables G I n B → Prop)
    (fixed fixed' : {i : C.Variables // ¬keep i.val} → ℤ)

theorem axisPolynomial_top_independent (i : C.Variables) :
    weightedHomogeneousComponent (fun _ : {i // keep i} => 1) 1
      (C.axisPolynomial keep fixed i) =
    weightedHomogeneousComponent (fun _ : {i // keep i} => 1) 1
      (C.axisPolynomial keep fixed' i) := by
  by_cases hi : keep i.val
  · simp only [axisPolynomial, dite_eq_left hi]
  · simp only [axisPolynomial, dite_eq_right hi]
    rw [(isWeightedHomogeneous_C (fun _ : {i // keep i} => 1)
      (fixed ⟨i, hi⟩ : ℝ)).weightedHomogeneousComponent_ne 1 (by decide),
      (isWeightedHomogeneous_C (fun _ : {i // keep i} => 1)
      (fixed' ⟨i, hi⟩ : ℝ)).weightedHomogeneousComponent_ne 1 (by decide)]

end AllocatedExternalLocalChart

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
    {C : AllocatedExternalLocalChart (E := Deck) A cost}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)

namespace AllocatedExternalLocalChart

theorem pairOrbitSymbol_axisPolynomial_independent
    (C : AllocatedExternalLocalChart (E := Deck) A cost)
    (p : D.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))
    (q : E.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))
    (keep : LayerSamplerVariables G I n B → Prop)
    (fixed fixed' : {i : C.Variables // ¬keep i.val} → ℤ)
    {ι : Type*} (pairBasis : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (pairBasis '' {i | k ≤ ω i})) :
    pairOrbitSymbol D E
      (D.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) p)
      (E.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) q)
      pairBasis ω hF =
    pairOrbitSymbol D E
      (D.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed') (C.axisPolynomial_support keep fixed') p)
      (E.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed') (C.axisPolynomial_support keep fixed') q)
      pairBasis ω hF := by
  apply pairOrbitSymbol_chart_eq_of_homogeneous_eq D E p q pairBasis ω hF
    (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed)
    (C.axisPolynomial keep fixed') (C.axisPolynomial_support keep fixed')
  funext i
  exact C.axisPolynomial_top_independent keep fixed fixed' i

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

variable {D} {Target : Type*} [LieRing Target] [LieAlgebra ℚ Target] {t : ℕ}
    {Fmark : NilpotentLieFiltration Target t} {φ : L →ₗ⁅ℚ⁆ Target}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}

theorem pairOrbitSymbol_axisOrbit_independent
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (keep : LayerSamplerVariables G I n B → Prop)
    (fixed fixed' : {i : C.Variables // ¬keep i.val} → ℤ)
    (partnerOrbit : E.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))
    {ι : Type*} (pairBasis : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ k, (pi (pairModels D E)).filtration.layer k =
      Submodule.span ℚ (pairBasis '' {i | k ≤ ω i})) :
    pairOrbitSymbol D E (candidate.axisOrbit keep fixed)
      (E.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed) partnerOrbit)
      pairBasis ω hF =
    pairOrbitSymbol D E (candidate.axisOrbit keep fixed')
      (E.filtration.polynomialOrbitRealChart (fun _ => 1) (fun _ => 1)
        (C.axisPolynomial keep fixed') (C.axisPolynomial_support keep fixed') partnerOrbit)
      pairBasis ω hF :=
  C.pairOrbitSymbol_axisPolynomial_independent D E candidate.orbit partnerOrbit
    keep fixed fixed' pairBasis ω hF

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

structure AxisFreezing
    (keep : P.productive → LayerSamplerVariables G I n B → Prop) (shortCost : ℝ) where
  keep_subset : ∀ z i, keep z i → (P.chart z).keep i
  removed_side : ∀ z (i : (P.chart z).Variables),
    ¬keep z i.val → (A.sides i.val : ℝ) ≤ Real.exp shortCost
  fixed : ∀ z, {i : (P.chart z).Variables // ¬keep z i.val} → ℤ
  fixed_mem : ∀ z i, fixed z i ∈ integerProgressionSupport
    ((P.chart z).slice.start i.val : ℤ) (P.chart z).step ((P.chart z).slice.length i.val)
  score_mono : ∀ z, (P.candidate z).score observable weight ≤
    (P.candidate z).freezeAxesScore (shortCost := shortCost) (keep z) (keep_subset z)
      (fixed z) (fixed_mem z) observable weight

namespace AxisFreezing

variable {P} {keep : P.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P.AxisFreezing keep shortCost)

noncomputable abbrev problem :
    AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      (max cost shortCost) massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart z := (P.chart z).freezeAxes (shortCost := shortCost) (keep z)
    (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z)
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side z i := by
    by_cases hi : (P.chart z).keep i.val
    · exact (freezing.removed_side z ⟨i.val, hi⟩ i.property).trans
        (Real.exp_le_exp.mpr (le_max_right _ _))
    · exact (P.frozen_side z ⟨i.val, hi⟩).trans
        (Real.exp_le_exp.mpr (le_max_left _ _))
  candidate z := (P.candidate z).freezeAxes (shortCost := shortCost) (keep z)
    (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z)
  score z := by
    change scoreThreshold ≤ (P.candidate z).freezeAxesScore (shortCost := shortCost)
      (keep z) (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z)
      observable weight
    exact (P.score z).trans (freezing.score_mono z)

@[simp] theorem problem_productive : freezing.problem.productive = P.productive := rfl

@[simp] theorem problem_centerLift : freezing.problem.centerLift = P.centerLift := rfl

@[simp] theorem problem_chart (z : P.productive) :
    freezing.problem.chart z = (P.chart z).freezeAxes (shortCost := shortCost) (keep z)
      (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z) := rfl

@[simp] theorem problem_chart_keep (z : P.productive) :
    (freezing.problem.chart z).keep = keep z := rfl

theorem problem_slice_dense (z : P.productive) :
    IsDenseCommonStrideBox
      (fun i : (freezing.problem.chart z).Variables => A.sides i.val) cost
      (freezing.problem.chart z).slice.integerPoints :=
  (P.chart z).slice.comap_isDenseCommonStrideBox (P.chart z).step_pos (P.chart z).dense
    ((P.chart z).keptInclusion (keep z) (freezing.keep_subset z))

@[simp] theorem problem_slice_length (z : P.productive)
    (i : (freezing.problem.chart z).Variables) :
    (freezing.problem.chart z).slice.length i =
      (P.chart z).slice.length
        ((P.chart z).keptInclusion (keep z) (freezing.keep_subset z) i) := rfl

theorem problem_slice_length_lower (z : P.productive)
    (i : (freezing.problem.chart z).Variables) :
    Real.exp (-cost) * (A.sides i.val : ℝ) ≤
      ((freezing.problem.chart z).slice.length i : ℝ) :=
  (P.chart z).slice.length_lower_of_dense (P.chart z).step_pos (P.chart z).dense
    ((P.chart z).keptInclusion (keep z) (freezing.keep_subset z) i)

@[simp] theorem problem_candidate (z : P.productive) :
    freezing.problem.candidate z = (P.candidate z).freezeAxes (shortCost := shortCost) (keep z)
      (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z) := rfl

theorem problem_score_mono (z : P.productive) :
    (P.candidate z).score observable weight ≤
      (freezing.problem.candidate z).score observable weight :=
  freezing.score_mono z

theorem problem_slice_inside (z : P.productive)
    {u : {i // keep z i} → ℤ}
    (hu : u ∈ (freezing.problem.chart z).slice.integerPoints) :
    (P.chart z).axisPoint (keep z) (freezing.fixed z) u ∈
      (P.chart z).slice.integerPoints :=
  (P.chart z).axisPoint_mem (keep z) (freezing.keep_subset z)
    (freezing.fixed z) (freezing.fixed_mem z) hu

end AxisFreezing

theorem exists_axisFreezing
    (keep : P.productive → LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ z i, keep z i → (P.chart z).keep i) (shortCost : ℝ)
    (hremoved : ∀ z (i : (P.chart z).Variables),
      ¬keep z i.val → (A.sides i.val : ℝ) ≤ Real.exp shortCost) :
    Nonempty (P.AxisFreezing keep shortCost) := by
  have hex (z : P.productive) :=
    (P.candidate z).exists_freezeAxes (keep z) (hkeep z)
      observable weight (a := (P.candidate z).score observable weight) le_rfl
  choose fixed hfixed hscore using hex
  exact ⟨{ keep_subset := hkeep
           removed_side := hremoved
           fixed := fixed
           fixed_mem := hfixed
           score_mono := fun z => by
             rw [AllocatedExternalLocalCandidate.freezeAxesScore,
               AllocatedExternalLocalCandidate.freezeAxes_score]
             exact hscore z }⟩

def thresholdKeep (H : ℕ) (z : P.productive) (i : LayerSamplerVariables G I n B) : Prop :=
  (P.chart z).keep i ∧ H ≤ A.sides i

theorem exists_thresholdAxisFreezing (H : ℕ) :
    Nonempty (P.AxisFreezing (P.thresholdKeep H) (Real.log ((max H 1 : ℕ) : ℝ))) := by
  apply P.exists_axisFreezing (P.thresholdKeep H) (fun _ _ hi => hi.1)
  intro z i hi
  have hlt : A.sides i.val < H := by
    have hnot : ¬ H ≤ A.sides i.val := fun h => hi ⟨i.property, h⟩
    exact Nat.lt_of_not_ge hnot
  have hpos : (0 : ℝ) < ((max H 1 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right H 1))
  rw [Real.exp_log hpos]
  exact_mod_cast (hlt.le.trans (le_max_left H 1))

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem ResidueBoxSlice.integerPoints_classical_eq {V : Type*} [Finite V]
    {N : V → ℕ} {q : ℕ} (t : Fintype V) (d : DecidableEq V) (slice : ResidueBoxSlice N q) :
    @ResidueBoxSlice.integerPoints V N q t d slice =
      @ResidueBoxSlice.integerPoints V N q (Fintype.ofFinite V) (Classical.decEq V) slice := by
  cases Subsingleton.elim t (Fintype.ofFinite V)
  cases Subsingleton.elim d (Classical.decEq V)
  rfl

theorem isDenseCommonStrideBox_classical_iff {V : Type*} [Finite V]
    (t : Fintype V) (d : DecidableEq V) (N : V → ℕ) (cost : ℝ) (points : Finset (V → ℤ)) :
    @IsDenseCommonStrideBox V t d N cost points ↔
      @IsDenseCommonStrideBox V (Fintype.ofFinite V) (Classical.decEq V) N cost points := by
  cases Subsingleton.elim t (Fintype.ofFinite V)
  cases Subsingleton.elim d (Classical.decEq V)
  rfl

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

attribute [local irreducible] integerProgressionSupport IsDenseCommonStrideBox ResidueBoxSlice.integerPoints

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace AxisFreezing

variable {P} {keep : P.productive → LayerSamplerVariables G I n B → Prop}
    {shortCost : ℝ} (freezing : P.AxisFreezing keep shortCost)

noncomputable def extendSlice (z : P.productive) {step : ℕ}
    (slice : ResidueBoxSlice (fun i : {i // keep z i} => A.sides i.val) step) :
    ResidueBoxSlice (fun i : (P.chart z).Variables => A.sides i.val) step :=
  slice.extendAxes (N := A.sides) (oldKeep := (P.chart z).keep) (keep := keep z) (P.chart z).slice (freezing.fixed z) (freezing.fixed_mem z)

theorem ambientScore_extendSlice
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) {step : ℕ}
    (slice : ResidueBoxSlice (fun i : {i // keep z i} => A.sides i.val) step) :
    P.ambientScore ambient z (freezing.extendSlice z slice).integerPoints =
      freezing.problem.ambientScore ambient z slice.integerPoints := by
  let f : ((P.chart z).Variables → ℤ) → ℂ := fun u =>
    weight ((P.chart z).physical u) * observable ((P.chart z).physical u)
      (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
        (fullTaggedVariableWeight J) ((P.chart z).chartValues u) ambient))
  have hexpect := slice.expect_extendAxes (N := A.sides)
    (oldKeep := (P.chart z).keep) (keep := keep z)
    (P.chart z).slice (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z) f
  have haxis : ResidueBoxSlice.axisInsertion (P.chart z).keep (keep z) (freezing.fixed z) =
      (P.chart z).axisPoint (keep z) (freezing.fixed z) := rfl
  rw [haxis] at hexpect
  calc
    _ = (𝔼 u ∈ slice.integerPoints,
        f ((P.chart z).axisPoint (keep z) (freezing.fixed z) u)).re :=
      congrArg Complex.re (by
        simpa only [ResidueBoxSlice.integerPoints_classical_eq, extendSlice, f] using hexpect)
    _ = _ := by
      unfold ambientScore
      dsimp only [problem]
      simp only [AllocatedExternalLocalChart.freezeAxes_physical,
        AllocatedExternalLocalChart.freezeAxes_chartValues]
      rfl

theorem extendSlice_dense (z : P.productive) {step : ℕ}
    (slice : ResidueBoxSlice (fun i : {i // keep z i} => A.sides i.val) step)
    (hstep : 0 < step) {outputCost : ℝ}
    (hdense : IsDenseCommonStrideBox (fun i : {i // keep z i} => A.sides i.val)
      outputCost slice.integerPoints) :
    IsDenseCommonStrideBox (fun i : (P.chart z).Variables => A.sides i.val)
      (max outputCost shortCost) (freezing.extendSlice z slice).integerPoints :=
by
  have h := slice.extendAxes_dense (N := A.sides)
    (oldKeep := (P.chart z).keep) (keep := keep z)
    (P.chart z).slice (freezing.fixed z) (freezing.fixed_mem z) hstep
    (outCost := outputCost) (by
      simpa only [isDenseCommonStrideBox_classical_iff,
        ResidueBoxSlice.integerPoints_classical_eq] using hdense)
    (freezing.removed_side z)
  simpa only [isDenseCommonStrideBox_classical_iff,
    ResidueBoxSlice.integerPoints_classical_eq, extendSlice] using h

theorem extendSlice_inside (z : P.productive) {step : ℕ}
    (slice : ResidueBoxSlice (fun i : {i // keep z i} => A.sides i.val) step)
    (hinside : slice.integerPoints ⊆ (freezing.problem.chart z).slice.integerPoints) :
    (freezing.extendSlice z slice).integerPoints ⊆ (P.chart z).slice.integerPoints :=
by
  intro x hx
  have hx' : x ∈ (slice.extendAxes (N := A.sides)
      (oldKeep := (P.chart z).keep) (keep := keep z)
      (P.chart z).slice (freezing.fixed z) (freezing.fixed_mem z)).integerPoints := by
    simpa only [ResidueBoxSlice.integerPoints_classical_eq, extendSlice] using hx
  have haxis : ResidueBoxSlice.axisInsertion (P.chart z).keep (keep z) (freezing.fixed z) =
      (P.chart z).axisPoint (keep z) (freezing.fixed z) := rfl
  have himage := slice.extendAxes_integerPoints (N := A.sides)
    (oldKeep := (P.chart z).keep) (keep := keep z)
    (P.chart z).slice (freezing.keep_subset z) (freezing.fixed z) (freezing.fixed_mem z)
  simp only [ResidueBoxSlice.integerPoints_classical_eq, haxis] at himage
  simp only [ResidueBoxSlice.integerPoints_classical_eq] at hx'
  rw [himage] at hx'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
  apply freezing.problem_slice_inside z
  apply hinside
  simpa only [ResidueBoxSlice.integerPoints_classical_eq] using hu

theorem conclusion_subset {outputCost outputMass outputScore : ℝ}
    (out : freezing.problem.Conclusion outputCost outputMass outputScore) :
    out.retained ⊆ P.productive := out.subset

noncomputable def conclusion {outputCost outputMass outputScore : ℝ}
    (out : freezing.problem.Conclusion outputCost outputMass outputScore) :
    P.Conclusion (max outputCost shortCost) outputMass outputScore where
  ambient := out.ambient
  marked := out.marked
  retained := out.retained
  subset := freezing.conclusion_subset out
  mass := out.mass
  step := out.step
  step_pos := out.step_pos
  slice z := freezing.extendSlice ⟨z.val, freezing.conclusion_subset out z.property⟩ (out.slice z)
  dense z := freezing.extendSlice_dense ⟨z.val, freezing.conclusion_subset out z.property⟩
    (out.slice z) (out.step_pos z) (out.dense z)
  inside z := freezing.extendSlice_inside ⟨z.val, freezing.conclusion_subset out z.property⟩
    (out.slice z) (out.inside z)
  score z := (out.score z).trans_eq
    (freezing.ambientScore_extendSlice out.ambient
      ⟨z.val, freezing.conclusion_subset out z.property⟩ (out.slice z)).symm

end AxisFreezing
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateRealThreshold
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

noncomputable def candidateSideCutoff (bound : ℝ) : ℕ := Nat.ceil bound + 1

theorem candidateSideCutoff_pos (bound : ℝ) : 0 < candidateSideCutoff bound :=
  Nat.succ_pos _

theorem lt_candidateSideCutoff (bound : ℝ) : bound < (candidateSideCutoff bound : ℝ) := by
  have hceil := Nat.le_ceil bound
  simp only [candidateSideCutoff, Nat.cast_add, Nat.cast_one]
  linarith

theorem candidateSideCutoff_lt_max_add_two (bound : ℝ) :
    (candidateSideCutoff bound : ℝ) < max bound 0 + 2 := by
  have hmono : (Nat.ceil bound : ℝ) ≤ Nat.ceil (max bound 0) := by
    exact_mod_cast Nat.ceil_mono (le_max_left bound 0)
  have hceil := Nat.ceil_lt_add_one (le_max_right bound 0)
  simp only [candidateSideCutoff, Nat.cast_add, Nat.cast_one]
  linarith

noncomputable def candidateSideCutoffCost (bound : ℝ) : ℝ :=
  Real.log ((max (candidateSideCutoff bound) 1 : ℕ) : ℝ)

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def realThresholdKeep (bound : ℝ) :
    P.productive → LayerSamplerVariables G I n B → Prop :=
  P.thresholdKeep (candidateSideCutoff bound)

namespace AxisFreezing

variable {P} {bound : ℝ}
    (freezing : P.AxisFreezing (P.realThresholdKeep bound) (candidateSideCutoffCost bound))

theorem realThreshold_long (z : P.productive) (i : LayerSamplerVariables G I n B)
    (hi : (freezing.problem.chart z).keep i) :
    (candidateSideCutoff bound : ℝ) ≤ layerSamplerBox B U b S i := by
  have hs : candidateSideCutoff bound ≤ A.sides i := hi.2
  have he : layerSamplerBox B U b S i = (A.sides i : ℝ) := by
    cases i <;> rfl
  rw [he]
  exact_mod_cast hs

theorem realThreshold_strict_long (z : P.productive) (i : LayerSamplerVariables G I n B)
    (hi : (freezing.problem.chart z).keep i) :
    bound < layerSamplerBox B U b S i :=
  (lt_candidateSideCutoff bound).trans_le (freezing.realThreshold_long z i hi)

end AxisFreezing

theorem exists_realThresholdAxisFreezing (bound : ℝ) :
    ∃ freezing : P.AxisFreezing (P.realThresholdKeep bound) (candidateSideCutoffCost bound),
      (∀ z : P.productive, ∀ i, (freezing.problem.chart z).keep i →
        (candidateSideCutoff bound : ℝ) ≤ layerSamplerBox B U b S i) ∧
      (∀ z : P.productive, ∀ i, (freezing.problem.chart z).keep i →
        bound < layerSamplerBox B U b S i) := by
  obtain ⟨freezing⟩ := P.exists_thresholdAxisFreezing (candidateSideCutoff bound)
  exact ⟨freezing, freezing.realThreshold_long, freezing.realThreshold_strict_long⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalCandidateAxisChartOrbit
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

attribute [local irreducible] polynomialOrbitRealChart realChartSubstitute

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (keep : LayerSamplerVariables G I n B → Prop)
    (hkeep : ∀ i, keep i → C.keep i)
    (fixed : {i : C.Variables // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (C.slice.start i.val : ℤ) C.step (C.slice.length i.val))

include hkeep in

theorem axisPolynomial_freeze (p : MvPolynomial (LayerSamplerVariables G I n B) ℝ) :
    freezePolynomial keep (fun i => (C.axisFixed keep fixed i : ℝ)) p =
      MvPolynomial.aeval (C.axisPolynomial keep fixed)
        (freezePolynomial C.keep (fun i => (C.fixed i : ℝ)) p) := by
  unfold freezePolynomial
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f => MvPolynomial.aeval f p)
  funext i
  by_cases hk : keep i
  · have hc := hkeep i hk
    simp [frozenCoordinate, axisPolynomial, hk, hc]
  · by_cases hc : C.keep i
    · simp [frozenCoordinate, axisPolynomial, axisFixed, hk, hc]
    · simp [frozenCoordinate, axisFixed, hk, hc]

theorem restrictAxes_integerSampledRealChart :
    integerSampledRealChart (C.restrictAxes keep hkeep fixed hfixed).integerChart =
      fun i => MvPolynomial.aeval (C.axisPolynomial keep fixed)
        (integerSampledRealChart C.integerChart i) := by
  funext i
  change integerSampledRealChart
      (fun z => freezePolynomial keep (C.axisFixed keep fixed)
        (allocatedRecoveredIntegerFullChart B U b o poly hm C.centerLift
          C.path.1.val C.path.2.val C.sample z)) i =
    MvPolynomial.aeval (C.axisPolynomial keep fixed)
      (integerSampledRealChart
        (fun z => freezePolynomial C.keep C.fixed
          (allocatedRecoveredIntegerFullChart B U b o poly hm C.centerLift
            C.path.1.val C.path.2.val C.sample z)) i)
  rw [integerSampledRealChart_freeze, integerSampledRealChart_freeze]
  exact C.axisPolynomial_freeze keep hkeep fixed _

theorem restrictAxes_polynomialOrbitRealChart
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)
    (g : F.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)) :
    F.polynomialOrbitRealChart (fullTaggedVariableWeight J) (fun _ => 1)
      (integerSampledRealChart (C.restrictAxes keep hkeep fixed hfixed).integerChart)
      (C.restrictAxes keep hkeep fixed hfixed).integerChart_support g =
    F.polynomialOrbitRealChart (fun _ : C.Variables => 1) (fun _ => 1)
      (C.axisPolynomial keep fixed) (C.axisPolynomial_support keep fixed)
      (F.polynomialOrbitRealChart (fullTaggedVariableWeight J) (fun _ => 1)
        (integerSampledRealChart C.integerChart) C.integerChart_support g) := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (F.polynomialOrbitRealChart _ _ _ _ g).log =
    (F.polynomialOrbitRealChart _ _ _ _ (F.polynomialOrbitRealChart _ _ _ _ g)).log
  simp only [polynomialOrbitRealChart_log]
  rw [C.restrictAxes_integerSampledRealChart keep hkeep fixed hfixed]
  exact (realChartSubstitute_comp (integerSampledRealChart C.integerChart)
    (C.axisPolynomial keep fixed) g.log).symm

end AllocatedExternalLocalChart

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ActualSlicedNumericsRecoveredBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A]
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

omit [DecidableEq X] [Fintype A] in
theorem actualSlicedForecastDensityBudget_ge_one (v : ℝ) :
    1 ≤ actualSlicedForecastDensityBudget s v := by
  apply Real.one_le_exp_iff.mpr
  unfold forecastOriginalSmoothBudget
  positivity

namespace ActualFixedSpatialSlicedForecastNumerics

variable (qnum : ActualFixedSpatialSlicedForecastNumerics s)

omit [DecidableEq X] in

theorem joint_density_grid_cap_le_exp :
    s.κ * actualSlicedForecastDensityBudget s qnum.v * qnum.Ctail ^ Fintype.card A ≤
      Real.exp qnum.capLog := by
  have hbase : 0 ≤ s.κ * actualSlicedForecastDensityBudget s qnum.v *
      qnum.Ctail ^ Fintype.card A :=
    mul_nonneg (mul_nonneg s.hκ (Real.exp_nonneg _)) (pow_nonneg qnum.hCtail _)
  have hdecay : 0 ≤ actualSlicedForecastDecayBudget s := Real.exp_nonneg _
  apply le_trans _ qnum.hcap
  nlinarith

omit [DecidableEq X] in

theorem spatial_inverse_factor_le_exp : 8 / τ ≤ Real.exp qnum.Pnative := by
  have hD := actualSlicedForecastDensityBudget_ge_one s qnum.v
  have htail : 0 ≤ (Fintype.card A : ℝ) * (qnum.Lt : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) qnum.Lt.coe_nonneg
  have hmax : 0 ≤ max (8 / τ) 1 := zero_le_one.trans (le_max_right _ _)
  calc
    _ ≤ max (8 / τ) 1 := le_max_left _ _
    _ ≤ (actualSlicedForecastDensityBudget s qnum.v +
        (Fintype.card A : ℝ) * (qnum.Lt : ℝ)) * max (8 / τ) 1 := by nlinarith
    _ ≤ _ := qnum.hfactor

end ActualFixedSpatialSlicedForecastNumerics
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedSlicedForecastScalarEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators

theorem exists_preparedSlicedForecastScalarEnvelope (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {t Pdim cost pRadius gainLog Qstride Pchart PF childCost : ℝ},
      0 ≤ t →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ t →
      ((nX + m * M : ℕ) : ℝ) ≤ t →
      Pdim ∈ Set.Icc 0 t → cost ∈ Set.Icc 0 t → pRadius ∈ Set.Icc 0 t →
      gainLog ∈ Set.Icc 0 t → Qstride ∈ Set.Icc 0 t → Pchart ∈ Set.Icc 0 t →
      PF ∈ Set.Icc 0 t → childCost ∈ Set.Icc 0 t →
      let cap := (t + C) ^ C
      preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ∈ Set.Icc 0 cap ∧
      preparedSlicedForecastBadLog m nX Qstride gainLog ∈ Set.Icc 0 cap ∧
      cost + 1 ∈ Set.Icc 0 cap ∧
      gainLog + nX + 8 ∈ Set.Icc 0 cap ∧
      pRadius ∈ Set.Icc 0 cap ∧
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ∈ Set.Icc 0 cap ∧
      preparedSlicedForecastPrimitiveCap ∈ Set.Icc 0 cap ∧
      (m : ℝ) ≤ cap ∧ ((nX + m * M : ℕ) : ℝ) ≤ cap ∧ (nX : ℝ) ≤ cap ∧
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ∈ Set.Icc 0 cap ∧
      preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ∈ Set.Icc 0 cap ∧
      PF ∈ Set.Icc 0 cap ∧ childCost + 1 ∈ Set.Icc 0 cap := by
  obtain ⟨Cs, _, hsp⟩ := exists_preparedCenteredForecastSpatialLog_budget
  let Cprim : ℕ := ⌈preparedSlicedForecastPrimitiveCap⌉₊
  let X : Polynomial ℕ := Polynomial.X
  let Sp := 3 * X + 9 + (X + Polynomial.C Cs) ^ Cs
  let Bad := 2 * X ^ 2 +
    Polynomial.C (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)) + X + 11
  let Jac := (X + Polynomial.C m) * (4 * X + 11)
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget
    (Sp + Bad + Jac + 4 * X + 20 + Polynomial.C Cprim + Polynomial.C m)
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc t Pdim cost pRadius gainLog Qstride Pchart PF childCost
    ht hDbase hDmod hPdim hcost hRadius hGain hStride hChart hPF hChild cap
  let spatial := 3 * t + 9 + (t + Cs) ^ Cs
  let bad := 2 * t ^ 2 +
    (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + t + 11
  let jac := (t + m) * (4 * t + 11)
  let total := spatial + bad + jac + 4 * t + 20 + Cprim + m
  have hs0 : 0 ≤ spatial := by dsimp [spatial]; positivity
  have hb0 : 0 ≤ bad := by dsimp [bad]; positivity
  have hj0 : 0 ≤ jac := by dsimp [jac]; positivity
  have hprim0 : (0 : ℝ) ≤ Cprim := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have htotal : total ≤ cap := by
    simpa [Sp, Bad, Jac, X, total, spatial, bad, jac, cap, Polynomial.eval₂_pow] using hpoly t ht
  have hsCap : spatial ≤ cap := (by dsimp [total]; linarith : spatial ≤ total).trans htotal
  have hbCap : bad ≤ cap := (by dsimp [total]; linarith : bad ≤ total).trans htotal
  have hjCap : jac ≤ cap := (by dsimp [total]; linarith : jac ≤ total).trans htotal
  have hlinear : 4 * t + 20 ≤ cap := (by dsimp [total]; linarith : 4 * t + 20 ≤ total).trans htotal
  have hprimCap : (Cprim : ℝ) ≤ cap := (by dsimp [total]; linarith : (Cprim : ℝ) ≤ total).trans htotal
  have hmCap : (m : ℝ) ≤ cap := (by dsimp [total]; linarith : (m : ℝ) ≤ total).trans htotal
  have htCap : t ≤ cap := by linarith
  have hDbase0 := (allocatedComparisonDimension_bounds m
    (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M Jalloc))).1
  have hnX : (nX : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_add_right nX (m * M))).trans hDmod
  have hnX0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
  have hcenter : preparedCenteredForecastSpatialLog Pdim ≤ (t + Cs) ^ Cs :=
    (hsp hPdim.1).trans (pow_le_pow_left₀ (add_nonneg hPdim.1 (Nat.cast_nonneg Cs))
      (add_le_add hPdim.2 le_rfl) Cs)
  have hP0 : 0 ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost := by
    apply le_trans _ (le_max_left _ _)
    positivity
  have hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ spatial := by
    unfold preparedSlicedForecastSpatialBudget
    have hpow : 0 ≤ (t + Cs) ^ Cs := by positivity
    dsimp only [spatial]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith only [hDbase, hnX, hcenter, hcost.2, ht, hpow]
  have hBad0 : 0 ≤ preparedSlicedForecastBadLog m nX Qstride gainLog := by
    unfold preparedSlicedForecastBadLog
    have := hStride.1
    have := hGain.1
    positivity
  have hBad : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ bad := by
    have hmul : 2 * (nX : ℝ) * Qstride ≤ 2 * t * t :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnX (by norm_num)) hStride.2 hStride.1 (by positivity)
    dsimp only [preparedSlicedForecastBadLog, bad]
    nlinarith only [hmul, hGain.2]
  have hJac0 : 0 ≤ preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart := by
    unfold preparedSlicedForecastJacobianLog
    have := hRadius.1
    have := hGain.1
    have := hChart.1
    positivity
  have hJac : preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ≤ jac := by
    have hleft : ((nX + m + m * M : ℕ) : ℝ) ≤ t + m := by
      have hdim : (nX : ℝ) + m * M ≤ t := by simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
      simp only [Nat.cast_add, Nat.cast_mul]
      linarith only [hdim]
    have hright : pRadius + gainLog + nX + Pchart + 11 ≤ 4 * t + 11 := by
      linarith only [hRadius.2, hGain.2, hnX, hChart.2]
    exact mul_le_mul hleft hright
      (by linarith only [hRadius.1, hGain.1, hChart.1, hnX0]) (by positivity)
  exact ⟨⟨hP0, hP.trans hsCap⟩, ⟨hBad0, hBad.trans hbCap⟩,
    ⟨by linarith [hcost.1], by linarith [hcost.2]⟩,
    ⟨by linarith [hGain.1], by linarith [hGain.2]⟩,
    ⟨hRadius.1, hRadius.2.trans htCap⟩, ⟨hDbase0, hDbase.trans htCap⟩,
    ⟨zero_le_one.trans preparedSlicedForecastPrimitiveCap_one_le,
      (Nat.le_ceil _).trans hprimCap⟩,
    hmCap, hDmod.trans htCap, hnX.trans htCap,
    ⟨by linarith [hRadius.1], by linarith [hRadius.2]⟩,
    ⟨hJac0, hJac.trans hjCap⟩, ⟨hPF.1, hPF.2.trans htCap⟩,
    ⟨by linarith [hChild.1], by linarith [hChild.2]⟩⟩

theorem preparedContinuous_card_le_modular_dimension
    {X₀ J₀ : Type} {m M nX : ℕ} (prep : RankPreparationFamily X₀ J₀ m)
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M) :
    Fintype.card (Σ j, PreparedSamplerContinuous prep j) ≤ m * M ∧
      nX + Fintype.card (Σ j, PreparedSamplerContinuous prep j) ≤ nX + m * M := by
  have hcard : Fintype.card (Σ j, PreparedSamplerContinuous prep j) ≤ m * M := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ =>
        (Nat.le_add_right _ _).trans ((preparedSampler_axis_card prep j).le.trans (hCoord j)))
      _ = m * M := by simp
  exact ⟨hcard, Nat.add_le_add_left hcard nX⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedConcreteSlicedForecastPrimitiveCapBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedConcreteSlicedForecastPrimitiveCapLog_budget
    (m Ccontrol Cchild Cprimitive : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (M nX Jalloc : ℕ)
      {b Pdim pRadius gainLog Qstride Pchart childLog : ℝ},
      0 ≤ b →
      allocatedComparisonDimension m
        (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ b →
      ((nX + m * M : ℕ) : ℝ) ≤ b →
      Pdim ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      pRadius ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      gainLog ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      Qstride ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      Pchart ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      childLog ∈ Set.Icc 0 ((b + Cchild) ^ Cchild) →
      preparedConcreteSlicedForecastCapLog m M nX Jalloc
        Pdim ((b + Ccontrol) ^ Ccontrol) pRadius gainLog Qstride Pchart childLog ∈
          Set.Icc 0 ((b + C) ^ C) := by
  obtain ⟨Csp, _, hsp⟩ := exists_preparedCenteredForecastSpatialLog_budget
  obtain ⟨Cg, _, hgeneric⟩ := exists_actualSlicedForecastModelCapLog_budget m
  let Cprim : ℕ := ⌈preparedSlicedForecastPrimitiveCap⌉₊
  let X : Polynomial ℕ := Polynomial.X
  let Pr : Polynomial ℕ := (X + Polynomial.C Cprimitive) ^ Cprimitive
  let W : Polynomial ℕ := (X + Polynomial.C Ccontrol) ^ Ccontrol
  let H : Polynomial ℕ := (X + Polynomial.C Cchild) ^ Cchild
  let S : Polynomial ℕ := 2 * X + 8 + (Pr + Polynomial.C Csp) ^ Csp + W + 1
  let Bad : Polynomial ℕ := 2 * X * Pr +
    Polynomial.C (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)) + Pr + 11
  let Jac : Polynomial ℕ := (X + Polynomial.C m) * (3 * Pr + X + 11)
  let Tail : Polynomial ℕ := Polynomial.C Cprim + W + 1
  let R : Polynomial ℕ := X + S + (X + Pr + 1) + Bad + Jac + (W + 1) + Tail + W + (H + 1)
  obtain ⟨C, hC, hpoly⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C Cg) ^ Cg)
  refine ⟨C, hC, ?_⟩
  intro M nX Jalloc b Pdim pRadius gainLog Qstride Pchart childLog
    hb hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  let primitive : ℝ := (b + Cprimitive) ^ Cprimitive
  let cost : ℝ := (b + Ccontrol) ^ Ccontrol
  let child : ℝ := (b + Cchild) ^ Cchild
  let spatial : ℝ := 2 * b + 8 + (primitive + Csp) ^ Csp + cost + 1
  let bad : ℝ := 2 * b * primitive +
    (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + primitive + 11
  let jac : ℝ := (b + m) * (3 * primitive + b + 11)
  let tail : ℝ := Cprim + cost + 1
  let r : ℝ := b + spatial + (b + primitive + 1) + bad + jac + (cost + 1) + tail + cost + (child + 1)
  have hprimitive0 : 0 ≤ primitive := by dsimp only [primitive]; positivity
  have hcost0 : 0 ≤ cost := by dsimp only [cost]; positivity
  have hchild0 : 0 ≤ child := by dsimp only [child]; positivity
  have hspatial0 : 0 ≤ spatial := by dsimp only [spatial]; positivity
  have hbad0 : 0 ≤ bad := by dsimp only [bad]; positivity
  have hjac0 : 0 ≤ jac := by dsimp only [jac]; positivity
  have htail0 : 0 ≤ tail := by dsimp only [tail]; positivity
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hbr : b ≤ r := by dsimp only [r]; linarith
  have hspatialr : spatial ≤ r := by dsimp only [r]; linarith
  have hscaler : b + primitive + 1 ≤ r := by dsimp only [r]; linarith
  have hbadr : bad ≤ r := by dsimp only [r]; linarith
  have hjacr : jac ≤ r := by dsimp only [r]; linarith
  have hcostr : cost + 1 ≤ r := by dsimp only [r]; linarith
  have htailr : tail ≤ r := by dsimp only [r]; linarith
  have hchildr : child + 1 ≤ r := by dsimp only [r]; linarith
  have hDbase0 := (allocatedComparisonDimension_bounds m
    (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M Jalloc))).1
  have hnX : (nX : ℝ) ≤ b := by
    have hnonneg : (0 : ℝ) ≤ m * M := by positivity
    have hdim : (nX : ℝ) + m * M ≤ b := by
      simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
    linarith only [hdim, hnonneg]
  have hcenter : preparedCenteredForecastSpatialLog Pdim ≤ (primitive + Csp) ^ Csp :=
    (hsp hPdim.1).trans (pow_le_pow_left₀ (add_nonneg hPdim.1 (Nat.cast_nonneg Csp))
      (add_le_add hPdim.2 (le_refl (Csp : ℝ))) Csp)
  have hP0 : 0 ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost := by
    apply le_trans _ (le_max_left _ _)
    positivity
  have hP : preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ≤ spatial := by
    unfold preparedSlicedForecastSpatialBudget
    apply max_le
    · dsimp only [spatial]
      have hpow : 0 ≤ (primitive + Csp) ^ Csp := by positivity
      linarith only [hDbase, hnX, hpow, hcost0]
    · apply max_le
      · dsimp only [spatial]
        linarith only [hcenter, hb, hcost0]
      · dsimp only [spatial]
        have hpow : 0 ≤ (primitive + Csp) ^ Csp := by positivity
        linarith only [hb, hpow]
  have hscale0 : 0 ≤ allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 := by
    linarith only [hDbase0, hRadius.1]
  have hscale : allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ≤ r := by
    apply le_trans _ hscaler
    linarith only [hDbase, hRadius.2]
  have hbadInput0 : 0 ≤ preparedSlicedForecastBadLog m nX Qstride gainLog := by
    unfold preparedSlicedForecastBadLog
    have := hStride.1
    have := hGain.1
    positivity
  have hbadInput : preparedSlicedForecastBadLog m nX Qstride gainLog ≤ r := by
    apply le_trans _ hbadr
    have hmul : 2 * (nX : ℝ) * Qstride ≤ 2 * b * primitive :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnX (by norm_num)) hStride.2 hStride.1
        (by positivity)
    dsimp only [preparedSlicedForecastBadLog, bad]
    nlinarith only [hmul, hGain.2]
  have hjacInput0 : 0 ≤ preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart := by
    unfold preparedSlicedForecastJacobianLog
    have := hRadius.1
    have := hGain.1
    have := hChart.1
    positivity
  have hjacInput : preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ≤ r := by
    apply le_trans _ hjacr
    have hleft : ((nX + m + m * M : ℕ) : ℝ) ≤ b + m := by
      have hdim : (nX : ℝ) + m * M ≤ b := by
        simpa only [Nat.cast_add, Nat.cast_mul] using hDmod
      simp only [Nat.cast_add, Nat.cast_mul]
      linarith only [hdim]
    have hright : pRadius + gainLog + nX + Pchart + 11 ≤ 3 * primitive + b + 11 := by
      linarith only [hRadius.2, hGain.2, hnX, hChart.2]
    have hnX0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg nX
    exact mul_le_mul hleft hright
      (by linarith only [hRadius.1, hGain.1, hChart.1, hnX0]) (by positivity)
  have htailInput0 : 0 ≤ preparedSlicedForecastTailLog cost :=
    preparedSlicedForecastTailLog_nonneg hcost0
  have htailInput : preparedSlicedForecastTailLog cost ≤ r := by
    apply le_trans _ htailr
    have hprimitive : preparedSlicedForecastPrimitiveCap ≤ (Cprim : ℝ) := Nat.le_ceil _
    dsimp only [preparedSlicedForecastTailLog, tail]
    linarith only [hprimitive]
  have hcap := hgeneric (nX + m * M) nX hr0 (hDmod.trans hbr) (hnX.trans hbr)
    ⟨hP0, hP.trans hspatialr⟩ ⟨hscale0, hscale⟩ ⟨hbadInput0, hbadInput⟩
    ⟨by linarith only [hcost0], hcostr⟩ ⟨hjacInput0, hjacInput⟩
    ⟨by linarith only [hcost0], hcostr⟩ ⟨htailInput0, htailInput⟩
    ⟨hcost0, by linarith only [hcostr]⟩
    ⟨by linarith only [hChild.1], (add_le_add hChild.2 (le_refl (1 : ℝ))).trans hchildr⟩
  have hfinal : (r + Cg) ^ Cg ≤ (b + C) ^ C := by
    simpa [R, S, Bad, Jac, Tail, W, H, Pr, X, r, spatial, bad, jac, tail, cost, child, primitive,
      Polynomial.eval₂_pow] using hpoly b hb
  exact ⟨hcap.1, hcap.2.trans hfinal⟩

noncomputable def preparedConcreteSlicedForecastPrimitiveCapExponent
    (m Ccontrol Cchild Cprimitive : ℕ) : ℕ :=
  Classical.choose (exists_preparedConcreteSlicedForecastPrimitiveCapLog_budget m Ccontrol Cchild Cprimitive)

theorem preparedConcreteSlicedForecastPrimitiveCapExponent_two_le (m Ccontrol Cchild Cprimitive : ℕ) :
    2 ≤ preparedConcreteSlicedForecastPrimitiveCapExponent m Ccontrol Cchild Cprimitive :=
  (Classical.choose_spec (exists_preparedConcreteSlicedForecastPrimitiveCapLog_budget
    m Ccontrol Cchild Cprimitive)).1

theorem preparedConcreteSlicedForecastPrimitiveCapLog_le_work (m Ccontrol Cchild Cprimitive A : ℕ)
    (stageCountConstant : ℕ → ℕ) (stage M nX Jalloc : ℕ)
    {x Pdim pRadius gainLog Qstride Pchart childLog : ℝ}
    (hA : 2 ≤ A) (hC : preparedConcreteSlicedForecastPrimitiveCapExponent m Ccontrol Cchild Cprimitive ≤ A)
    (hx : 0 ≤ x) :
    let b := preparedFiniteForwardParameter A stageCountConstant stage x
    allocatedComparisonDimension m
      (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ b →
    ((nX + m * M : ℕ) : ℝ) ≤ b →
    Pdim ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      pRadius ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      gainLog ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
    Qstride ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
      Pchart ∈ Set.Icc 0 ((b + Cprimitive) ^ Cprimitive) →
    childLog ∈ Set.Icc 0 ((b + Cchild) ^ Cchild) →
    preparedConcreteSlicedForecastCapLog m M nX Jalloc
      Pdim ((b + Ccontrol) ^ Ccontrol) pRadius gainLog Qstride Pchart childLog ≤
        preparedFiniteForwardWork A stageCountConstant stage x := by
  intro b hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  have hb : 0 ≤ b := preparedFiniteForwardParameter_nonneg A stageCountConstant stage hx
  have hcap := (Classical.choose_spec
    (exists_preparedConcreteSlicedForecastPrimitiveCapLog_budget m Ccontrol Cchild Cprimitive)).2
      M nX Jalloc hb hDbase hDmod hPdim hRadius hGain hStride hChart hChild
  apply hcap.2.trans
  have hshift := preparedFiniteForward_shiftedPower_le_work A
    (preparedConcreteSlicedForecastPrimitiveCapExponent m Ccontrol Cchild Cprimitive) stageCountConstant 0 hA hC hb
  simpa only [preparedFiniteForwardWork_eq, preparedFiniteForwardParameter_zero,
    b, preparedConcreteSlicedForecastPrimitiveCapExponent] using hshift

end Erdos3.VectorPolynomial

end

end OAI
end

