import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate01ArcRadiusPos
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate02ArcRadiusSmall
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate03GainPos
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate04ArcOrder
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate05ArcOuter
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate06ArcInner
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate07JetSize
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate08EntrySize
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate09VariablesSize
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate10RatioBound
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate11IndexPositive
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate12BaseSize
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate13IndexStrict
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate14CountComparison
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate15JetError
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate16CoreError
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate17TotalError
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate18OuterSize
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate19TestSizeBound
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate20HeightPositive
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate21HeightBound
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate22TransferError
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate23DepthSmall
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate24TransferBound
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate25FactorialLower
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate26TinyUpper
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate27NormUpper
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate28BudgetPowerLower
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate29BudgetPowerUpper
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Estimate30PrecisionSmall

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param
open OAI.NumberTheory.Transcendence.Arith.LiftBounds

private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z,m)) :
    ∀ᶠ p in large, P p := h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem ArcEstimates.assemblyStep : ArcEstimates := by
  apply iterated
  filter_upwards [
      @Asym.natTop true (@Asym.costOf 1048576 2) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 1) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 32 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with z ev0_156 ev1_270 ev2_138 ev3_482 ev4_368 ev5_434
  filter_upwards [
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)))) (@Asym.envelope (@Asym.costOf 1048576 (10 ^ 6 * ((((Nat.cast (z ^ 40) : ℝ))⁻¹ ^ 2) ^ 7)⁻¹)) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((((Nat.cast (z ^ 40) : ℝ))⁻¹ ^ 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 32 1)))) (@Asym.costOf 1048576 (20 * ((Nat.cast (z ^ 40) : ℝ))⁻¹⁻¹))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with m ev2_218 ev3_455 ev4_1056 ev5_480
  refine ⟨Real.sqrt z * (z:ℝ)^2 * k (z,m), ?_⟩
  constructor <;> dsimp only [y, depth, k, L, d, total]
  · exact bound_arcRadiusPos z ev0_156
  · exact bound_arcRadiusSmall z ev1_270
  · exact bound_gainPos z m ev2_138 ev2_218
  · exact bound_arcOrder z m ev3_455 ev3_482
  · exact bound_arcOuter z m ev4_368 ev4_1056
  · exact bound_arcInner z m ev5_434 ev5_480

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem counts (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk+1 : ℝ) * p.budget)) := by
  apply iterated
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast dk : ℝ) + 1))))) (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹))))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)) (@Asym.costOf 1048576 (@Rules.Scale.K false 15625 1))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 1) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 1) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 25 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L true ((Nat.cast (da * dk) : ℝ)))) (@Asym.costOf 1048576 (@Rules.Scale.K true 100 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with z ev6_1181 ev7_737 ev8_139 ev8_759 ev9_237 ev9_525 ev11_348 ev13_510
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false A))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast dk : ℝ) + 1))))) (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹))))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)) (@Asym.costOf 1048576 (@Rules.Scale.K false 15625 1)))))) (@Asym.envelope (@Asym.costOf 1048576 (((Nat.cast (8 * z ^ 53) : ℝ) + 1) ^ (8 * z ^ 53))) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 53) : ℝ)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 25 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop true (@Asym.costOf 1048576 (@Asym.costOf 1048576 1)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with m ev6_843 ev7_781 ev8_181 ev8_776 ev9_330 ev9_1513 ev10_179 ev12_144
  let p : Param := (z,m)
  let K := Real.exp ((dk+1 : ℝ) * p.budget)
  have hjet : 0 < p.jetBound A ∧ p.jetBound A ≤ p.size := by
    dsimp only [p, jetBound, src, H, tests, D, total, d, depth, size, k, L]
    exact bound_jetSize A hA z m ev6_843 ev6_1181
  have he : 0 < p.entryBound A K ∧
      p.entryBound A K ≤ Real.exp ((z:ℝ)^5 * p.k) := by
    dsimp only [entryBound, K, p, outer, M, D, total, d, budget, size, k, L] at hjet ⊢
    exact bound_entrySize dk hk A hA z m hjet ev7_737 ev7_781
  change p.CountCondition da dk A K
  have nv : 0 < p.nvar ∧ p.nvar ≤ p.size := by
    dsimp only [p, nvar, ncol, d, size, k, L]
    exact bound_variablesSize z m ev8_139 ev8_181 ev8_759 ev8_776
  have ratio : 0 < p.nrow ∧ (p.nrow : ℝ) * (z:ℝ)^5 ≤ 100 * p.nvar := by
    dsimp only [p, nrow, src, H, tests, depth, M, D, total, nvar, ncol, d, k, L]
    exact bound_ratioBound z m ev9_237 ev9_330 ev9_525 ev9_1513
  have base :
      0 ≤ 4 * (p.nvar * (p.entryBound A K * p.size)) + 1 ∧
      4 * (p.nvar * (p.entryBound A K * p.size)) + 1 ≤
        Real.exp (2 * (z:ℝ)^5 * p.k) := by
    have kh : 1 ≤ p.k := by dsimp only [p, k, L]; exact bound_indexPositive m ev10_179
    dsimp only [size, p] at he nv kh ⊢
    exact bound_baseSize A z m K he nv kh ev11_348
  unfold CountCondition
  refine lt_of_le_of_lt (pow_le_pow_left₀ base.1 base.2 _) ?_
  dsimp only [size]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
  have nv' := nv.1
  have kh : 0 < p.k := by dsimp only [p, k, L]; exact bound_indexStrict m ev12_144
  dsimp only [p] at kh nv' ratio ⊢
  exact bound_countComparison da dk ha hk z m ratio nv' kh ev13_510

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem jet_est (a0 : ℝ) (ha : 1 ≤ a0) :
    ∀ᶠ p : Param in large,
      let E := jetErr (a0 * (p.D+1 : ℝ)) p.precision p.H p.D p.tests p.L
      0 < E ∧ E ≤ p.goal ^ 2 := by
  apply iterated
  filter_upwards [
      @Asym.natTop false (@Asym.costOf 1048576 1) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with z ev14_290 ev14_579 ev15_847 ev16_426
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.envelope (@Asym.costOf 1048576 (Real.exp (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1))))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.costOf 1048576 (2 ^ (8 * z ^ 53)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1) * (Nat.cast (z ^ 40) : ℝ))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with m ev14_646 ev15_629 ev16_498
  let p : Param := (z,m)
  let A := a0 * (p.D+1 : ℝ)
  let err := Real.exp A * (A^p.H * (Real.exp p.H / (p.H:ℝ)^p.H) * 2)
  have he : 0 < err ∧ err ≤ p.goal ^ 4 := by
    dsimp only [err, A, p, D, total, d, goal, H, k, L]
    exact bound_jetError a0 ha z m ev14_290 ev14_579 ev14_646
  let core := 2^p.D * (p.precision + err)
  have hc : 0 < core ∧ core ≤ p.goal ^ 3 := by
    dsimp only [core, p, precision, goal, D, total, d, k, L] at he ⊢
    exact bound_coreError z m err he ev15_629 ev15_847
  change
    let E := (p.L+1 : ℝ)^p.L * ((p.D+1 : ℝ)^p.tests * core)
    0 < E ∧ E ≤ p.goal ^ 2
  dsimp only [p, D, total, d, tests, depth, goal, k, L] at hc ⊢
  exact bound_totalError z m core hc ev16_426 ev16_498

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem AuxEstimates.assemblyStep : AuxEstimates where
  count := counts
  transfer c hc V hv a := by
    obtain ⟨a0, ha, h0⟩ : ∃ a0 : ℝ, 1 ≤ a0 ∧ ‖a‖ ≤ a0 := ⟨_, le_max_left .., le_max_right ..⟩
    refine (jet_est a0 ha).mp (iterated ?_)
    filter_upwards [
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹)))) (@Asym.costOf 1048576 (@Rules.Scale.K false 1000000 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop true (@Asym.costOf 1048576 1) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop true (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
        with z ev17_454 ev18_972 ev19_162 ev20_405 ev21_306 ev22_295 ev23_291
    have hz := hv z
    filter_upwards [
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (V z)) (@Asym.envelope (@Asym.costOf 1048576 (V z ^ (8 * z ^ 53))) (@Asym.costOf 1048576 (Rules.L false (10 ^ 6 * ((1 - 1 / 2) ^ 7)⁻¹) * (Nat.cast (8 * z ^ 53) : ℝ))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K false 8 1)))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop true (@Asym.envelope (@Asym.costOf 1048576 (2 * (a0 * ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 (@Rules.Scale.K true 8 1)))) (@Asym.costOf 1048576 ((Nat.cast (8 * z ^ 53) : ℝ) + 1)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 53) : ℝ) * (Nat.cast z : ℝ) ^ 53))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
        @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (-c)))))) (@Asym.costOf 1048576 ((Nat.cast (z ^ 40) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast z : ℝ) ^ 53))) (@Asym.costOf 1048576 (Rules.L false (Real.exp (-c * (Nat.cast (z ^ 40) : ℝ)) * (1 / 2)⁻¹) * (Nat.cast (z ^ 4) : ℝ))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
        with m ev17_664 ev18_633 ev20_430 ev21_354 ev23_808
    let p : Param := (z,m)
    intro he
    refine ⟨a0 * (p.D+1 : ℝ),
      mul_le_mul_of_nonneg_right h0 (by positivity), ?_⟩
    have ho : 0 < p.outer (V z) ∧ p.outer (V z) ≤ p.size := by
      dsimp only [outer, p, D, total, d, size, k, L]
      exact bound_outerSize V z hz m ev17_454 ev17_664
    constructor
    · dsimp only [size, testSize, D, total, d, tests, depth, k, L]
      exact bound_testSizeBound z m ev18_633 ev18_972
    · dsimp only [H, L]; exact bound_heightPositive z m ev19_162
    · dsimp only [p, D, total, d, H, L]; exact bound_heightBound a0 z m ev20_405 ev20_430
    · dsimp only [p, ncol, d, size, goal, k, L] at ho he ⊢
      exact bound_transferError V a0 z m he ho ev21_306 ev21_354
    · dsimp only [depth]; exact bound_depthSmall c hc z ev22_295
    · dsimp only [p, ncol, d, testSize, size, goal, depth, M, k, L] at ho ⊢
      exact bound_transferBound c hc V z m ho ev23_291 ev23_808

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2)))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (Real.exp R * R))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast D : ℝ) * (2 * R))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ))))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with z ev24_932 ev25_321 ev26_421
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false 2))))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ) ^ 43))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 (@Rules.L false (Real.exp R * R))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast D : ℝ) * (2 * R))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false (@Rules.L false ((Nat.cast D : ℝ) * (2 * R))))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast (j + 1) : ℝ)))))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ)))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with m ev24_373 ev25_508 ev26_470
  let p : Param := (z,m)
  have hf : Real.exp ((p.k : ℝ) / 4) ≤ (p.L.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp p.L (by positivity) p.L
    have hp := p.L.factorial_pos
    dsimp only [p, k, L] at hp he ⊢
    exact bound_factorialLower z m ((2 ^ m : ℕ).factorial) he hp ev24_373 ev24_932
  intro T tiny hT hT' ht ht'
  dsimp only [LW.Small, LW.cost]
  apply lt_of_lt_of_le _ hf
  rw [← add_halves (Real.exp ((p.k : ℝ) / 4))]
  apply add_lt_add
  · dsimp only [p, goal, k, L] at ht' ⊢
    exact bound_tinyUpper j D hj hd R hr z m tiny ht ht' ev25_321 ev25_508
  · dsimp only [p, k, L] at hT' ⊢
    exact bound_normUpper j D hj hd R hr z m T hT hT' ev26_421 ev26_470

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + K*B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i^K) D (by positivity) hD _ hr).mp (iterated ?_)
  filter_upwards [
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast i : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast d : ℝ) + 1))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast K : ℝ) - (Nat.cast 0 : ℝ))))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 ((Nat.cast i : ℝ))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast K : ℝ))) (@Asym.envelope (@Asym.costOf 1048576 B) (@Asym.costOf 1048576 ((Nat.cast d : ℝ) + 1))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with z ev28_401 ev29_599
  filter_upwards [
      @Asym.natTop false (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.costOf 1048576 2)) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast i : ℝ)))) (@Asym.envelope (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast d : ℝ) + 1))) (@Asym.costOf 1048576 (@Rules.L false ((Nat.cast K : ℝ) - (Nat.cast 0 : ℝ)))))))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop),
      @Asym.natTop false (@Asym.envelope (@Asym.costOf 1048576 (@Asym.envelope (@Asym.envelope (@Asym.costOf 1048576 1) (@Asym.envelope (@Asym.costOf 1048576 2) (@Asym.costOf 1048576 ((Nat.cast i : ℝ))))) (@Asym.envelope (@Asym.costOf 1048576 ((Nat.cast K : ℝ))) (@Asym.envelope (@Asym.costOf 1048576 B) (@Asym.costOf 1048576 ((Nat.cast d : ℝ) + 1)))))) (@Asym.costOf 1048576 ((Nat.cast z : ℝ) ^ 54))) 3 ℕ atTop (fun x => x) (@Asym.idTendsto ℕ atTop)]
      with m ev28_443 ev29_622
  intro h
  unfold LW.Inequality
  apply h
  · dsimp only [budget, k, L]
    exact bound_budgetPowerLower i K d hi hk z m
  · dsimp only [budget, k, L]
    exact bound_budgetPowerUpper i K d hi hk z m ev28_401 ev28_443
  · unfold precision LW.crude
    positivity
  · dsimp only [budget, precision, LW.crude, goal, k, L]
    exact bound_precisionSmall i K d hi hk hd B hb z m ev29_599 ev29_622

end OAI.NumberTheory.Transcendence.Exponential.ME
