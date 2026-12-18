import Conjectures.Goldbach.AlreadFieldsDiscriminant.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.DenseGeometryEstimates

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M39876 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 整理多项式得对数恒等式。 -/
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 由sum_le_sum推出属于Real.log。 -/
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤
    φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 改写后证明E1Core。 -/
theorem unfoldLogRel : E1Core := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 化简后证明EuPl。 -/
theorem logRelSumAddDistrib : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BoundCond
end
end
end

/- P.M63555 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub
/-- 用外延性验证C2Core。 -/
theorem matrixDet_16 : C2Core := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt : oneMat g = ((s : ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.E.ValMvP
end
end

/- P.M71543 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 改写后证明T.subA恒等式。 -/
theorem appEq_62 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]
/-- 改写后证明relOver5恒等式。 -/
theorem cardPosEq_3 (A : AGG) (ℓ : Nat.Primes) (g : renamingGroup MAI) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (cardPos2 A g U) (cardPos2 A g U') = AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U').1.1
  have hW : (A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold CSys.subA
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 cardPos2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appEq_62 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ hU _ hW]
/-- 改写后证明SubgroupEquivSubCond。 -/
theorem unfoldBoundCond : SubgroupEquivSubCond := by
  intro A g m φ U U'
  unfold BoundCond.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosEq_3]
end Arithmetic.E.ValMvP
end
end

/- P.M10183 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 由线性关系推出boundCondPrimesLog非负。 -/
theorem valueNonneg_120 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.StepGen S)
    (hT : A.StepGen T) : 0 ≤ boundCondPrimesLog A q S T := by
  have h : Real.log q * A.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ S T := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundCondPrimesLog BoundCond.primesLog_3
  linarith
/-- 由线性关系推出该结论。 -/
theorem valueNonnegDegBound : ArithActionSpanBoundCond := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := AGG.addBd86 q d hS hT n
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diffExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold poly2 boundCondPrimesLog BoundCond.primesLog_3
  linarith [hb', hdegAux]
end Arithmetic.E.ValMvP
end
end

/- P.M56936 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 要求E1Core等条件同时成立。 -/
def LieSubringCond_2 : Prop :=
  E1Core ∧ EuPl ∧ SubDegCond ∧ uniformPointsIffValRing ∧ lieAux ∧ PrimesLogCond ∧ AlgebraicNumbersIsCMCond ∧ R1A ∧ R2Core ∧ NumberFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
end Arithmetic.E.BoundCond
end
end
end

/- P.M08232 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
/-- 逐点定义valuationBoundDep。 -/
def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (psIdl K fun _ : Fin d => n) :=
  Pt.valBd3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (aevalId p (fun _ : Fin d => n) K) (Ξ l)
/-- 要求赋值恒等式。 -/
def PrimeCharPCond_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) =
      ev K dep (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l)) R
/-- 要求属于smDep。 -/
def PrimeCharPCond_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : psIdl K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ smDep p dep K 1 N →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep p (fun _ : Fin d => n) K 1 (e₀ * N)
/-- 要求属于smDep4。 -/
def PrimeCharPCond_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : psIdl K dep),
    (∀ l, dep l ≤ n) → R ∈ smDep4 dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ smDep4 (fun _ : Fin d => n) K y 1 θ
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
namespace EndImageCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqEval_4 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : psIdl K (fun _ : Fin d => n) →+* K)
        (aevalId p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]
/-- 逐点验证求值恒等式。 -/
theorem wittVectorEq_112 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i
end EndImageCond
open EndImageCond in
/-- 用外延性验证PrimeCharPCond_89。 -/
theorem depSubfieldEq : PrimeCharPCond_89 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [sfE]
  refine DFunLike.congr_fun (evalId5L fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [wittVectorEqEval_4]
    exact wittVectorEq_112 (fun i => wittVecE2 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.valBd3,
      WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, valuationBoundDep, Pt.valBd3, WittVector.iterate_frobenius_coeff, map_pow, hj]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP MvPolynomial
namespace ArakDeg
open APF.PPM.WCP.ArFm
variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WVD.MulSubgroups S} {m : ℕ}
  {σ : Type}
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem mvPolyEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ s : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  have hc : WVD.AnalyticAtH Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
omit [Fact p.Prime] in
/-- 化简后证明Finsupp.weight恒等式。 -/
theorem finsuppEq_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : ProjH dep) :
    Finsupp.weight (fun v => (dep3 p n T v : ℤ)) a = (Finsupp.weight (dep3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
end ArakDeg
open ArakDeg ArFm in
/-- 改写后证明PrimeCharPCond_111。 -/
theorem depOut_2 : PrimeCharPCond_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (dep4 p (fun _ : Fin d => n) K n Finset.univ).F := WVD.monotoneMvP _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈
      (dep4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMem7 _ hm (fun c => WVD.mvPMem _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolyEval_10 hm (fun c => WVD.mvPMem _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMem3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupp.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [finsuppEq_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
open APF APF.PPM.WCP APF.PPM.WCP.ArFm MvPolynomial WVD
namespace CardCarrier
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : MulSubgroups S} {m : ℕ}
  {σ : Type}
/-- 用归纳法证明AnalyticAtH。 -/
theorem mvPolyEval_10 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ofeqA (add_zero 0)
/-- 用归纳法证明AnalyticAtH。 -/
theorem mvPolySubm (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, AnalyticAtH Φ 0 m (c i)) (hu : ∀ i, AnalyticAtH Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    AnalyticAtH Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add
        (((mvPolyEval_10 hf hc P).mul (hu i)).ofeqA (zero_add γ))
end surjectiveEqCoeff
/-- 逐点验证Pt.valBd3恒等式。 -/
theorem valuationBoundEq_42 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.valBd3 k (Pt.map f z) =
        Pt.map f (Pt.valBd3 k z) := by
  funext l
  ext j
  simp only [coeff22, Pt.map, WittVector.map_coeff, map_pow]
/-- 改写后证明eval₂恒等式。 -/
theorem evalEqWittVector {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl
end CardCarrier
open CardCarrier in
/-- 逐点验证PrimeCharPCond_90。 -/
theorem depOut : PrimeCharPCond_90 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := dep10 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotoneMvP _ hxy hQ
  have hK : ∀ c : K, algebraMap K (psIdl K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change algIndepEqZero _ K y (algebraMap K _ c) ∈ (mvP14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPMem _ c
  have hC : ∀ c : K, (C c : psIdl K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (psIdl K fun _ : Fin d => n) := Pt.valBd3 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aevalId p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) =
      Pt.map (algebraMap K (psIdl K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [evalEqWittVector]
    rfl
  have e : valuationBoundDep p n K dep Ξ =
      Pt.map (algebraMap K _) (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, subE75, e1, valuationBoundEq_42, add_sub_cancel]
    rfl
  have h : ev K dep η (algIndepEqZero dep K (Pt.valBd3 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine depMem7 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffPow (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine mvPolySubm hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := depMem9 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupp5.1 hR a ha) (by positivity)
  rw [dep13, ← e] at h
  refine depIffSupp5.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  have h2 : Finsupp.weight (fun v => -(dep3 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (dep3 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      finsuppEqPow3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion.DepMapCoeff
end
section
open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP ConstTuple
/-- 由线性关系推出PrimeDepCond_8。 -/
theorem depSubfield_3 (h₁ : DepMapCoeff.PrimeCharPCond_89) (h₂ : DepMapCoeff.PrimeCharPCond_111) (h₃ : DepMapCoeff.PrimeCharPCond_90)
    {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ smDep p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ smDep4 _ _ (wittVec2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCond_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero2.2 fun I _ => ?_
  have hdegAux : D p (ResGeo.PFC p) I Q ∈ smDep p dep (ResGeo.PFC p) 1 N := depIffSupp.2 fun a ha =>
    (depIffSupp.1 (depMem I hQ) a ha).trans (sub_le_self _ (degNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (ResGeo.PFC p) I Q ∈ smDep4 dep (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - dep l) fun l => eval (wittVec2 p (ResGeo.PFC p) ω) (Ξ l)) 1 θ :=
    fun ω h => depIffSupp5.2 fun a ha => by
      have h1 := depIffSupp5.1 (depMem14 I (hω ω h)) a ha
      have h2 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
          suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegAux)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVec2 p (ResGeo.PFC p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM.WCP in
/-- 改写后证明PrimeDepCond_8。 -/
theorem minGt_2 : PrimeDepCond_8 fun d n M =>
    min (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) := by
  refine depSubfield_3 DepMapCoeff.depSubfieldEq DepMapCoeff.depOut_2 DepMapCoeff.depOut fun d n M p _ => ?_
  rcases le_total (WittVan.arIneq d n M) (ConstTuple.arTuple2 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => WittVan.arithAux_132 d n M p hp _ θ Q hθ
      (depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstTuple.qEqZero_4 d n M p hp _
end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end

/- P.M47644 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 要求map恒等式。 -/
def MvPolyMvPolyCond_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R)
      (s₀ n₀ M : R) (i : Fin 5),
    map f (mvPolyAux_33 r K G s₀ n₀ M i) = mvPolyAux_33 r K (map f G) (f s₀) (f n₀) (f M) i
/-- 要求mvPolyAux_33的上界。 -/
def NumberFieldMvPolyCond_84 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
      (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, localHeight (G.coeff c) ≤ o) → r * localHeight s₀ ≤ o → localHeight n₀ ≤ o → localHeight M ≤ o →
    ∀ i, (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, localHeight ((mvPolyAux_33 r K G s₀ n₀ M i).coeff c) ≤ 2 * o
/-- 要求乘积的上界。 -/
def NumberFieldExpCond_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), localHeight (x * y) ≤ localHeight x + localHeight y ∧ normFinrank x ≤ localHeight x
/-- 要求幂非零。 -/
def PrimeIsUnitCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → WittField p) (a : ι) (E : ℕ), 0 < n →
      IsUnit (z a) →
    ev (ResGeo.PFC p) (fun _ : ι => n) z (grpOver p (fun _ : ι => n) (ResGeo.PFC p) (X a ^ E)) ≠ 0
/-- 要求存在性。 -/
def NumberFieldMvPolyCond_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q →
      G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (mvPolyAux_46 j G) ≠ 0 → 0 ≤ B →
    (∀ i, localHeight ((mvPolyAux_46 j G).coeff i) ≤ B) →
    ∃ (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), wittVectorSubfield_16 ≠ 0 ∧
      u * polynomialAux_7 (mvPolyAux_46 j G) + w * Polynomial.derivative (polynomialAux_7 (mvPolyAux_46 j G)) =
          Polynomial.C wittVectorSubfield_16 ∧
      localHeight wittVectorSubfield_16 ≤ 8 * q ^ 2 * (B + 1)
/-- 要求所需的θ存在。 -/
def NumberFieldPrimeCond_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittField p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (wittVectorSubfield_16 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
        G.IsHomogeneous q →
    u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
        IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ wittVectorSubfield_16) → ∃ θ : Fin q → WittField p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = mvPolyAux_67 (σ (eval ![0, 1] G)) θ
/-- 由kf构造arithAllDegreesForm_5。 -/
def arithAllDegreesForm_5 (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  arithAbelianHeights_8 s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n
/-- 用幂运算定义maxCandidateOrder_2。 -/
def maxCandidateOrder_2 (B : ℕ → ℕ) (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxCandidateOrder q n) ^ 5 * (3 * submMaxBeta q s (cardMaxCandidateOrder s q n) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) + 9 + B
      (arithAllDegreesForm_5 s memSupportIffCoeffSum kf q n)) +
    B (arithAllDegreesForm_5 s memSupportIffCoeffSum kf q n)
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M16624 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open Arithmetic.HomogSquarefreeCond Arithmetic.HomogSquarefreeCond.MonicCond
/-- 由maxCandidateOrder_2构造factorialAux_48。 -/
def factorialAux_48 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  maxCandidateOrder_2 B (arithMonicCond q) (sizeDepthFactorial q) (arithMonicCond_5 q) q n
end Arithmetic.AllDegreesForm.FpDual
end
end

/- P.M96667 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual
open APF MvPolynomial NumberField Arithmetic.modularCard
open Arithmetic.HomogSquarefreeCond.NumberFieldMvPolyCond_56 (mulLeAdd_3 houseCanonicalEmbeddingEq endAux_5 valueEqZero_33 powLeMul)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
namespace NumberFieldMvPolyCond_84
section Degree
variable {R : Type} [CommRing R]
/-- 取xPowEqMonomial为![.inl 0, .inl 1]。 -/
abbrev xPowEqMonomial (r : ℕ) : Fin 2 → ArithAllDegreesFormCarrier r := ![.inl 0, .inl 1]
/-- 由prod推出inr。 -/
theorem inrMvPoly (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (ArithAllDegreesFormCarrier r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _
/-- 由isHomogeneous_X推出乘积的上界。 -/
theorem mvPolyBound_6 {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le
/-- 由整数约束推出mvPolyAux_33的上界。 -/
theorem mvPolyLePow_7 {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (mvPolyAux_33 r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := HomogSquarefreeCond.PrimeCharPCond_16.logBound_66 hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_one]
    have hC : (C n₀ * rename (xPowEqMonomial r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((inrMvPoly r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (ArithAllDegreesFormCarrier r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (inrMvPoly r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (mvPolyBound_6 _ _).trans (by omega)
    · exact (mvPolyBound_6 _ _).trans (by omega)
end Degree
section MvPolyAlgebraicIndependent
variable {R : Type} [CommRing R] {r : ℕ}
/-- 由fin_cases推出Function.Injective。 -/
theorem injectiveAux_80 : Function.Injective (xPowEqMonomial r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
/-- 分情形证明系数恒等式。 -/
theorem renameEq_23 (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    (rename (xPowEqMonomial r) G).coeff c = 0 ∨ ∃ u, (rename (xPowEqMonomial r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (xPowEqMonomial r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ injectiveAux_80 G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)
/-- 由hu推出系数为零。 -/
theorem renameEqZero (G : MvPolynomial (Fin 2) R) (c : ArithAllDegreesFormCarrier r →₀ ℕ)
    (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hc : c x ≠ 0) :
        (rename (xPowEqMonomial r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc
/-- 由hi推出不属于Set.range。 -/
theorem inlNotMemRange {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : ArithAllDegreesFormCarrier r) ∉ Set.range (xPowEqMonomial r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all
/-- 由定义得MvPolynomial恒等式。 -/
theorem mvPolyEqMonomial_8 {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl
/-- 改写后证明属于MvPolynomial。 -/
theorem mvPolyEqMonomial_10 {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]
end MvPolyAlgebraicIndependent
section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
/-- 由线性关系推出系数的上界。 -/
theorem renameLeAdd_2 (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, localHeight (G.coeff c) ≤ o) (α : 𝓞 F) (m : ArithAllDegreesFormCarrier r →₀ ℕ) (x : ArithAllDegreesFormCarrier r)
    (hx : x ∉ Set.range (xPowEqMonomial r)) (hm : m x ≠ 0) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((C α * rename (xPowEqMonomial r) G - monomial m 1).coeff c) ≤ localHeight α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [renameEqZero G m x hx hm, mul_zero, zero_sub, houseCanonicalEmbeddingEq, endAux_5]
    linarith [valueNonneg_7 α]
  · rw [sub_zero]
    refine (mulLeAdd_3 _ _).trans (add_le_add le_rfl ?_)
    rcases renameEq_23 G c with h | ⟨u, h⟩
    · rw [h, valueEqZero_33]
      exact ho
    · rw [h]
      exact hG u
/-- 改写后证明系数非正。 -/
theorem monomialNonpos (m₁ m₂ c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]
/-- 改写后证明系数的上界。 -/
theorem monomialBound {m₁ m₂ : ArithAllDegreesFormCarrier r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤
             localHeight k := by
  have hk := valueNonneg_7 k
  have haddAux (p p' : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, haddAux, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [endAux_5, valueEqZero_33, houseCanonicalEmbeddingEq]
/-- 化简后证明系数的上界。 -/
theorem mvPolyBound_23 {x y z w : ArithAllDegreesFormCarrier r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : ArithAllDegreesFormCarrier r →₀ ℕ) :
    localHeight ((X x * X y + X z * X w - C k : MvPolynomial (ArithAllDegreesFormCarrier r) (𝓞 F)).coeff c) ≤ localHeight k := by
  simp only [mvPolyEqMonomial_8, monomial_mul_monomial, one_mul]
  refine monomialBound (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this
end Coeff
end NumberFieldMvPolyCond_84
open NumberFieldMvPolyCond_84 in
/-- 由多项式不等式推出该结论。 -/
theorem systemAux_3 : NumberFieldMvPolyCond_84 := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨mvPolyLePow_7 hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : localHeight s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [valueNonneg_7 s₀]
  have hsr : localHeight (s₀ ^ r) ≤ o := (powLeMul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [mvPolyAux_33, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 3)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvPolyEqMonomial_10, ← pow_one (X (Sum.inl 6 : ArithAllDegreesFormCarrier r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (renameLeAdd_2 G ho hG' _ _ (Sum.inl 6)
        (inlNotMemRange (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [mvPolyAux_33, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [mvPolyEqMonomial_10, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        mvPolyEqMonomial_8]
    exact (monomialNonpos _ _ c).trans (by linarith)
  · simp only [mvPolyAux_33, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (mvPolyBound_23 (by simp) (by simp) M c).trans ?_
    linarith
end Arithmetic.AllDegreesForm.FpDual
end
end
