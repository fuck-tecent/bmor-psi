import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits2
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M20071 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsLtOne
structure MetDep (A : AGG) : Type 1 where
  P : Type
  [end4 : MetricSpace P]
  [countablePolynomial : CAT0 P]
  [depAux_5 : MulAction sgEquiv P]
  [hEvalDistinctEqPull : IsIsometricSMul sgEquiv P]
  o : P
  hOEq : ∀ g : sgEquiv, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
private abbrev fieldProjectionType20071 {T : Sort*} (_ : T) := T
instance fieldProjection20071Aux1Part0 : fieldProjectionType20071 @MetDep.end4 := @MetDep.end4
instance fieldProjection20071Aux1Part1 : fieldProjectionType20071 @MetDep.countablePolynomial := @MetDep.countablePolynomial
instance fieldProjection20071Aux1Part2 : fieldProjectionType20071 @MetDep.depAux_5 := @MetDep.depAux_5
instance fieldProjection20071Aux1Part3 : fieldProjectionType20071 @MetDep.hEvalDistinctEqPull := @MetDep.hEvalDistinctEqPull
structure MetDep.ColumnAxioms {A : AGG} (T : MetDep A) : Prop where
  subgroupEquiv_5 : ∀ (g : sgEquiv) y, T.ν (g • y) = g • T.ν y
  hDistBound : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  hDistEq_3 : ∀ y, dist (T.ν y) T.o = RMA.radius y.negShift
  distZero : ∀ y, CAT0.IsGeodesicallyConcave (T.b y)
  valueEqZero_54 : ∀ y, T.b y T.o = 0
  natAbsEqMul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  subgroupEquiv_6 : ∀ (g : sgEquiv) y p, T.b (g • y) (g • p) = T.b y p
  subLeDist_3 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  matrixBound_9 : ∀ y z, RMA.cPair y.negShift z.negShift ≤ T.b y (T.ν z)
  hDistBound_4 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + RMA.radius y ^ 2 - 2 * T.b y p
namespace MetDep.ColumnAxioms
variable {A : AGG} {T : MetDep A} (h : T.ColumnAxioms)
include h
theorem distEqZeroEq : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.hDistEq_3, L2F.valEqZero42, RMA.valEqZero8])
theorem boundedDegreeMvPoly_7 (p : T.P) : T.b 0 p = 0 := by simpa using h.natAbsEqMul 0 0 p
theorem distDistComm (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.subLeDist_3 y y' p T.o
  have h₂ := h.subLeDist_3 y' y p T.o
  have h₃ := h.subLeDist_3 y' 0 p q
  have h₄ := h.subLeDist_3 y' 0 q p
  simp only [h.valueEqZero_54, h.boundedDegreeMvPoly_7] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem distBd13 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.boundedDegreeMvPoly_7] using h.distDistComm y 0 p p
end MetDep.ColumnAxioms
variable {R : UFTopUnif} (S : IndepH R) (T : ℕ → MetDep S.A)
abbrev lamSubmod_3 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev sm22 := UltrafilterMetricSpaceBddData R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev sf3 := separationQuotientUltrafilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
variable {S T}
theorem sm22.filterLeC_4 (g : ProjVarsAux) (p : sm22 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).hOEq (g i), dist_smul]
def sm22.valStrictBd (g : ProjVarsAux) (p : sm22 S T) : sm22 S T := ⟨fun i => g i • p.val i, p.filterLeC_4 g⟩
def sm22.algMap : sm22 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩
theorem subfieldEq_25 (g : ProjVarsAux) : ∃ F : sf3 S T → sf3 S T, ∀ p : sm22 S T, F (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (sm22.algMap.filterLeC_4 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def sf8 (g : ProjVarsAux) : sf3 S T → sf3 S T := (subfieldEq_25 g).choose
theorem subfieldEq_18 (g : ProjVarsAux) (p : sm22 S T) : sf8 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) := (subfieldEq_25 g).choose_spec p
theorem subfieldEqP (p : sf3 S T) : sf8 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  exact (subfieldEq_18 1 p).trans (separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => one_smul _ (p.val i)))
theorem subfieldEq_28 (g h : ProjVarsAux) (p : sf3 S T) : sf8 (g * h) p = sf8 g (sf8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEq_18, subfieldEq_18, subfieldEq_18]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem isometrySubfield (g : ProjVarsAux) : Isometry (sf8 g : sf3 S T → sf3 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  rw [subfieldEq_18, subfieldEq_18, separationQuotientUltrafilter.dist35, separationQuotientUltrafilter.dist35]
  simp only [sm22.valStrictBd, dist_smul]
instance : MulAction ProjVarsAux (sf3 S T) where
  smul := sf8
  one_smul := subfieldEqP
  mul_smul := subfieldEq_28
instance : IsIsometricSMul ProjVarsAux (sf3 S T) := ⟨isometrySubfield⟩
theorem subfieldEqEq (g : ProjVarsAux) (p : sm22 S T) : g • separationQuotientUltrafilter.mk p = separationQuotientUltrafilter.mk (p.valStrictBd g) := subfieldEq_18 g p
def lamAux_26 (x : S.filterAux_6) (p : sf3 S T) : ℝ := ultralimit R.U fun i =>
  (T i).b ((separationQuotientUltrafilter.surjectiveAux_2 x).choose.val i) ((separationQuotientUltrafilter.surjectiveAux_2 p).choose.val i) / (S.lam i : ℝ) ^ 2
private theorem lamBound_68 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [lamEq_14, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
theorem subfieldEq_4 : ∃ F : S.filterAux_6 → sf3 S T, LipschitzWith 1 F ∧
    (∀ y : lamSubmod_3 S, ∃ p : sm22 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : lamSubmod_3 S) (p : sm22 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk p :=
  separationQuotientUltrafilter.lipschitzWithEq (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.hDistBound a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.distEqZeroEq, dist_self, mul_zero]⟩
def subfieldAux_6 : S.filterAux_6 → sf3 S T := (subfieldEq_4 H).choose
theorem filterLeC_6 (y : lamSubmod_3 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (subfieldEq_4 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def submodAux_208 (y : lamSubmod_3 S) : sm22 S T := ⟨fun i => (T i).ν (y.val i), filterLeC_6 H y⟩
theorem subfieldEqSubmod (y : lamSubmod_3 S) : subfieldAux_6 H (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk (submodAux_208 H y) :=
  (subfieldEq_4 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem subfieldEqSubmod_2 : subfieldAux_6 H 0 = separationQuotientUltrafilter.mk sm22.algMap :=
  (subfieldEq_4 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.distEqZeroEq.symm)
theorem tendstoGtLam_12 (y : lamSubmod_3 S) (q : sm22 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (lamAux_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
  set y' := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk y)).choose
  set q' := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk q)).choose
  have eyA : separationQuotientUltrafilter.mk y' = separationQuotientUltrafilter.mk y := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk y)).choose_spec
  have eq : separationQuotientUltrafilter.mk q' = separationQuotientUltrafilter.mk q := (separationQuotientUltrafilter.surjectiveAux_2 (separationQuotientUltrafilter.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (lamAux_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
    refine tendstoTendstoGt R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (lamBound_68 i (hi.distBd13 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((separationQuotientUltrafilter.mk_eq_mkCore.1 eyA).mul (separationQuotientUltrafilter.tendstoGtDist q' sm22.algMap)).add
    ((separationQuotientUltrafilter.tendstoGtLam y).mul (separationQuotientUltrafilter.mk_eq_mkCore.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.distDistComm _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (lamBound_68 i le_rfl) (lamBound_68 i le_rfl)
def subfieldLam : S.MetricSpaceBotGtMulActionRepData := { B := sf3 S T, ν := fun x => subfieldAux_6 H x.1, limTop := fun x => lamAux_26 x.1 }
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end
/- P.M60457 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfBoundTransIsLittleOTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
private theorem inlCondEq_4 (x : S.X) : {r | ∃ y, S.InlH y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.inlCondRep x, rfl⟩
private theorem inlCondEq_5 (x : S.X) : ∀ r ∈ {r | ∃ y, S.InlH y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (IntLog.tendstoBound_3 h.1).2
theorem csInfLeInlCondLe {x : S.X} {y} (h : S.InlH y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.inlCondEq_5 x⟩ ⟨y, h, rfl⟩
theorem inlCondEq (x : S.X) : ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.inlCondEq_4 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.csInfLeInlCondLe rep)⟩
theorem inlCondEqSupportMonom {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, lab⟩ := existsLabRange rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TransIsLtOne.addEqFilter (fun i => by positivity) ((TransIsLtOne.lamEqFilter S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', coeffEqAeval, (le.trans_eq least).antisymm (S.csInfLeInlCondLe coeffEqAeval), lab⟩
theorem valNonneg4 (x : S.X) : 0 ≤ S.D x := le_csInf (S.inlCondEq_4 x) (S.inlCondEq_5 x)
private theorem mulBoundAux_193 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.smul t
  exact (S.csInfLeInlCondLe (x := t • x) coeffEqAeval).trans (least ▸ le)
theorem natAbsEqMul2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.mulBoundAux_193 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.valNonneg4 _
  · have back := S.mulBoundAux_193 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem repLeastLe_2 (g : ProjVarsAux) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  exact (S.csInfLeInlCondLe (x := g • x) (rep.valStrictBd g).1).trans_eq ((rep.valStrictBd g).2.trans least)
theorem antisymmInvSmulSmulEq (g : ProjVarsAux) (x : S.X) : S.D (g • x) = S.D x :=
  (S.repLeastLe_2 g x).antisymm (by simpa only [inv_smul_smul] using S.repLeastLe_2 g⁻¹ (g • x))
theorem addBound_47 (x z : S.X) : S.D (APF.Ultralimits.MetricCone.box x z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, hLeast_10⟩ := S.inlCondEq z
  exact (S.csInfLeInlCondLe (x := (APF.Ultralimits.MetricCone.box x z)) (rep.box coeffEqAeval).1).trans (least ▸ hLeast_10 ▸ (rep.box coeffEqAeval).2)
theorem lowerSemicontinuousAux : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.inlCondEq z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.csInfLeInlCondLe rep).trans le
theorem repLeastLe (a : ℝ≥0) (x : S.X) : S.D (S.inlLeDist a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.inlLeDist a
  exact (S.csInfLeInlCondLe (x := S.inlLeDist a x) coeffEqAeval).trans (le.trans_eq least)
theorem shortLipschitzWithLe (a : ℝ≥0) (x : S.X) : idealEqLog (S.inlLeDist a x) ≤ idealEqLog x := by
  have short := (lipschitzWithAux_6 S a).dist_le_mul x.1 0
  rwa [xEq_56 repEqZero_2 (.of_forall fun _ => TransIsLtOne.existsFilter_2 _), NNReal.coe_one, one_mul] at short
theorem tendstoGtAtTop_11 (x : S.X) : Tendsto (fun a => S.inlLeDist a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitzWithAux_6 S a').dist_le_mul x.1 x'
  rw [xEq_65 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.filterAux_12 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.filterAux_12 a' x.1) x.1 x']
theorem denseAux_11 : Dense (⋃ a, S.isBddGtFm a) := fun x =>
  mem_closure_of_tendsto (S.tendstoGtAtTop_11 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.filterMemLam a x.1 x.2⟩)
end IndepH
end APF.Ultralimits
end
end
/- P.M84051 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ} (hM : M.mass = 1)
private theorem pairwiseNeFin {a b : OnePoint K} (h : a ≠ b) :
    BinFm.toZeroMat a 0 0 * BinFm.toZeroMat b 0 1 ≠ BinFm.toZeroMat a 0 1 * BinFm.toZeroMat b 0 0 := by
  cases a <;> cases b <;> simp_all [BinFm.toZeroMat, eq_comm]
private def dAux {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : BinFm.Data M k where
  g v := BinFm.toZeroMat (N v)
  det v := by rw [BinFm.matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeFin (hN.ne h)
  z := z
  R := ρ
  int := hz
theorem equivFinE {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : ∃ D : BinFm.Data M k, (∀ v, D.g v = BinFm.toZeroMat (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨dAux hN hz, fun _ => rfl, rfl, rfl⟩
private theorem dId3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : suppMonomialD3 hM N z s = (dAux hN hz).saturatedFil.fiber s :=
  suppMonomialEq hM (dAux hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
private theorem valueEqZero_123 (D : BinFm.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.saturatedFil.fiber s = 0 := by
  let D₀ : BinFm.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := BinFm.natAbs4 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [BinFm.valEqZero127 D₀ s hs, L2F.natAbsEqX] using drop
theorem distBound_75 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) (hz' : ∀ v, ∃ ρ, BinFm.IntStep (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (suppMonomialD3 hM N z s) (suppMonomialD3 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RMA.radius (suppMonomialD3 hM N z s) ≤ ∑ v, RMA.radius (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [dId3 hM hN hz hs, dId3 hM hN hz' hs]
  refine ⟨BinFm.distBd11 (dAux hN hz) (dAux hN hz') rfl s hs, ?_⟩
  have := BinFm.distBd11 (dAux hN hz) (dAux hN fun _ => BinFm.IntStep.aevalIff) rfl s hs
  rwa [valueEqZero_123 (dAux hN fun _ => BinFm.IntStep.aevalIff) (fun _ => rfl) hs] at this
theorem dataEqHsEq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    RMA.radius (suppMonomialD3 hM N z s) = RMA.radius (suppMonomialD3 hM N z s') := by
  choose ρ hz using hz
  rw [dId3 hM hN hz hs, dId3 hM hN hz hs', ← sq_eq_sq₀ (valNN _) (valNN _),
    L2F.powEqInt, L2F.powEqInt, BinFm.SaturatedFil.stepHpEq _ hs hs']
theorem injectiveOnePoint : Function.Injective (onePt2 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [onePt2]
theorem supportMonomMatrix (ρ : ℕ) (x : M.F) : BinFm.IntStep (mat12 ρ x) ρ := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [mat12, L2F.stepE, NNReal.coe_natCast, low, high, L2F.inlEqStep, sub_zero, div_one, Int.ceil_intCast]
open Classical in
private theorem imageFinThree (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
theorem evalEqEq_10 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    RMA.radius (evalE7 p N z s) = RMA.radius (evalE7 p N z s') := ResGeo.sqEqNonnegEq p _ _ s s'
theorem evalEqOnePoint (x y z : M.F) : let h := evalE7 p (onePt2 K) ![x, y, z] (0 : K)
    RMA.radius h ^ 2 ≤ RMA.cPair x h + RMA.cPair (APF.RMA.box y z) h := by
  have inj := injectiveOnePoint (K := K)
  have main := powLeMat8 p hM (onePt2 K 0) (onePt2 K 1) (onePt2 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (onePt2 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [evalE7, imageFinThree]
  exact main
omit hM in
theorem evalEqEq_7 (W : GsGeo K) (g : sgEquiv) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • evalE7 p N z s = evalE7 p N (fun v => g • z v) s := by
  classical
  refine (ResGeo.appRange p _ _ s (W.act.hom g) (W.rank_act g Unit)).symm.trans (ResGeo.rangeOnePtEq p _ _ _ s fun v hvAux => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvAux
  rw [hN.extend_apply, hN.extend_apply]
  rfl
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : GsGeo K) {Γ Δ : Type}
theorem labEqPow (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : RMA.radius (lab W l Z) ^ 2 = l ^ 2 * ResGeo.H Z := by
  rw [← ResGeo.radiusentropy (W := W) h, ← mul_pow, ← val3]
  rfl
theorem matrixEqMul_26 (l l' : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : ResGeo.DetBy Z' Z) :
    RMA.cPair (lab W l Z) (lab W l' Z') = l * l' * ResGeo.H Z' := by
  rw [← ResGeo.coneDetermined (W := W) h h', ← mat9]
  rfl
theorem distBd73 (l : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z') + √(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z)) :=
  (RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left (ResGeo.distadd h h') l.coe_nonneg)
theorem labEqZ (g : sgEquiv) (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : g • lab W l Z = lab W l (moveVar g Z) :=
  (W.sgAbsEq g l _).trans (congrArg (l • ·) (ResGeo.locE g h))
private theorem labEqGaussianReal (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) :
    (lab W l Z).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ResGeo.H Z) * z := by
  have law : (W.F (PathP.F (Setoid.ker Z))).rankMes = _ := ResGeo.rankgs h
  rw [lab, L2F.mul105, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), ResGeo.valNonneg20 Z]
theorem distLePow_11 (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (mat12 ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * ResGeo.H Z) / ρ := by
  have tail := GaussianRealMgfTheory.distBound_41 (labEqGaussianReal W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := L2F.distLeMul (θ := 0) one_pos (lab W l Z)
  have clip := (L2F.lipschitzGtLam (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), NNReal.coe_natCast] at tail
  rw [show APF.totalRank (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).truncate ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))
end APF.Ultralimits
end
end
/- P.M00617 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace T2SpaceCeilNatCastTheory
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ ρ' : ℕ}
theorem topLeIffAnti (h : BinFm.IntStep y ρ) (hρ : ρ ≤ ρ') : BinFm.IntStep y ρ' := by
  have hLamBd4 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hLamBd4)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith
theorem mapTopBot {A : GsGeo K} {y : A.M.F} (h : BinFm.IntStep y ρ) (g : sgEquiv) : BinFm.IntStep (A.actFil g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.stepEqAct, A.stepEqAct, ← h.1 a]
  · rw [A.stepEqAct, h.2.1]; exact map_top _
  · rw [A.stepEqAct, h.2.2]; exact map_bot _
theorem lamAux_33 {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (hc : c ≤ c') :
    A.SmSmH2 lam c' y := fun i => ⟨(h i).1, topLeIffAnti (h i).2 (Nat.mul_le_mul_right _ hc)⟩
theorem lamGt_11 {A : AGG} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (g : ProjVarsAux) :
    A.SmSmH2 lam c fun i => A.toGsGeo.actFil (g i) (y i) := fun i => ⟨(h i).1.valStrictBd _, mapTopBot (h i).2 _⟩
end T2SpaceCeilNatCastTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem tendstoGtLam_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendstoGtLam_3.eventually_ge_atTop 1
theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hJA (show (1 / 10 : ℝ) ≤ 1 by norm_num)
variable {S}
theorem InlH.lamEq_17 {x : S.filterAux_6} {y : ℕ → S.A.M.F} (h : S.InlH y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.InlH y' x ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ S.A.SmSmH2 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have facBd : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lamLePow_3, S.lamBound_3] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, lab, e⟩ := supportMonomEq y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) facBd h.1.mean h.1.height
  refine ⟨y', h.rootFilter adm (tendsto_const_nhds.congr' ?_), lab,
    fun i => ⟨adm.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]
theorem lamEq_37 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ S.A.SmSmH2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, lab⟩ := S.inlCondEqSupportMonom hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, T2SpaceCeilNatCastTheory.topLeIffAnti (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
theorem lamEq_18 {x z : S.X} (hx : x ∈ ⋃ a, S.isBddGtFm a) (hz : z ∈ ⋃ a, S.isBddGtFm a) :
    ∃ c y y', 1 ≤ c ∧ S.InlH y x.1 ∧ S.InlH y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.SmSmH2 S.lam c y ∧ S.A.SmSmH2 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := lamEq_37 hx
  obtain ⟨y', h', hD', sl'⟩ := lamEq_37 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', T2SpaceCeilNatCastTheory.lamAux_33 sl (by omega),
    T2SpaceCeilNatCastTheory.lamAux_33 sl' (by omega)⟩
theorem xMembership_15 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.InlH y x.1) (sl : S.A.SmSmH2 S.lam c y) :
    x ∈ ⋃ a, S.isBddGtFm a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]
theorem continuousExtOnEq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.denseAux_11 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 hx hx
  exact h x c y hy sl
theorem continuousExtOnEq_2 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.InlH y x.1 → S.InlH y' z.1 → S.A.SmSmH2 S.lam c y →
      S.A.SmSmH2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.denseAux_11.prod S.denseAux_11) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := lamEq_18 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'
theorem isometryGt (g : ProjVarsAux) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricCone.matA (g • x) (g • z) = MetricCone.matA x z := fun x z => S.matrixEq_389 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distEqSm, MetricCone.distEqSm, e, e, e]
theorem MetricSpaceBotGtMulActionRepData.ColumnAxioms.continuousAux_27 {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.hDistBound x y).continuous
end IndepH
end APF.Ultralimits
end
end
/- P.M43079 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open IndepH (valEqZero7)
def sm112 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m
theorem submodNonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ sm112 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
theorem factorizationStrictBound {m : ℕ} (ℓ : valEqZero7 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)
theorem submodPos_2 {m : ℕ} (ℓ : valEqZero7 m) : 0 < sm112 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))
theorem submodEqOne {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (valEqZero7 m) fun ℓ => sm112 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _
def evalIff {m : ℕ} (ℓ : valEqZero7 m) : {c : ℝ // 0 < c} :=
  ⟨√(sm112 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ))⟩
variable (A : AGG)
abbrev IntegralEqPrimesCarrier (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0}
instance (ℓ : Nat.Primes) : CAT0 (IntegralEqPrimesCarrier A ℓ) := (A.pl ℓ).integralEqEq_5.iccI
def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)
instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
instance (m : ℕ) : CAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (CAT0 (PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
namespace PiLpEvalIffCarrier
variable {A} {m : ℕ}
def coordA (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : A.X ℓ.1 := (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).1
theorem integralEqEqZero_4 (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (A.pl ℓ.1).intE (p.coordA ℓ) = 0 :=
  (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem nMemIntegralEq {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).intE n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0} := ⟨A.B_pl_eq_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).intE (n ℓ) = 0) : PiLpEvalIffCarrier A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, nMemIntegralEq (h ℓ)⟩ : IntegralEqPrimesCarrier A ℓ.1)
@[simp] theorem coordEq_15 (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h) (ℓ : valEqZero7 m) : (mk n h).coordA ℓ = n ℓ := rfl
theorem ext {p q : PiLpEvalIffCarrier A m} (h : ∀ ℓ, p.coordA ℓ = q.coordA ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)
theorem distEqSm (p q : PiLpEvalIffCarrier A m) :
    dist p q ^ 2 = ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le, ← mul_pow]
  rfl
theorem coordEq_13 (p q : PiLpEvalIffCarrier A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : valEqZero7 m) :
    (CAT0.geodesicPt p q t).coordA ℓ = CAT0.geodesicPt (p.coordA ℓ) (q.coordA ℓ) t :=
  (congrArg Subtype.val ((CAT0.ofLpEq p q ht ℓ).trans
    (CAT0.pEqDist (evalIff ℓ) (X := IntegralEqPrimesCarrier A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).integralEqEq_5.haveIAux _ _ ht)
theorem distLeLam2 (hm : 2 ≤ m) (p q : PiLpEvalIffCarrier A m) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← one_mul (∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * _), ← submodEqOne hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorizationStrictBound ℓ).ne']
def valStrictBd (g : sgEquiv) (p : PiLpEvalIffCarrier A m) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => g • p.coordA ℓ) fun ℓ => (A.intE3 ℓ.1 g _).1.trans (p.integralEqEqZero_4 ℓ)
theorem nId2 (p : PiLpEvalIffCarrier A m) : valStrictBd 1 p = p := ext fun ℓ => one_smul _ (p.coordA ℓ)
theorem mul18 (g h : sgEquiv) (p : PiLpEvalIffCarrier A m) : valStrictBd (g * h) p = valStrictBd g (valStrictBd h p) := ext fun ℓ => mul_smul g h (p.coordA ℓ)
instance : MulAction sgEquiv (PiLpEvalIffCarrier A m) where
  smul := valStrictBd
  one_smul := nId2
  mul_smul := mul18
@[simp] theorem coordE2 (g : sgEquiv) (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (g • p).coordA ℓ = g • p.coordA ℓ := rfl
theorem isometryGt_2 (g : sgEquiv) : Isometry fun p : PiLpEvalIffCarrier A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSm, distEqSm]
  simp only [coordE2, dist_smul]
instance : IsIsometricSMul sgEquiv (PiLpEvalIffCarrier A m) := ⟨isometryGt_2⟩
def algMap : PiLpEvalIffCarrier A m := mk (fun _ => L2Pt.o) fun ℓ => (A.pl ℓ.1).intEqZero
theorem factorizationSubmodEq (g : sgEquiv) : g • (algMap : PiLpEvalIffCarrier A m) = algMap := ext fun ℓ => (A.intE3 ℓ.1 g L2Pt.o).2
def isUnitIffEval (y : A.M.F) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => (A.pl ℓ.1).isUnitIffEval ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).intgIdL _ 0).2.1
def b (y : A.M.F) (p : PiLpEvalIffCarrier A m) : ℝ := ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * (A.pl ℓ.1).b y (p.coordA ℓ)
variable (hm : 2 ≤ m)
private theorem mulEq_823 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).natAbsEqMul t 0, L2F.natAbsEqX]
include hm in
private theorem submodEqPow_3 (a : ℝ) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← submodEqOne hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorizationStrictBound ℓ).ne']
include hm in
private theorem distBd26 (y y' : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) (isUnitIffEval y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← submodEqPow_3 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le
  exact (((A.pl ℓ.1).intgIdL _ _).1.trans (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _)).trans_eq (RMA.distE _ y y')
include hm in
private theorem distEq_145 (y : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) algMap = RMA.radius y.negShift := by
  rw [← sq_eq_sq₀ dist_nonneg (RMA.valNN _), distEqSm, ← submodEqPow_3 hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [isUnitIffEval, algMap, coordEq_15, GeoPlace.dist5, L2F.eqNeSimpEq, RMA.val3, NNReal.coe_natCast]
include hm in
private theorem subLeDist_3 (y y' : A.M.F) (p q : PiLpEvalIffCarrier A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distLeLam2 hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (submodNonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).intgIdL y y').2.2.2.2 _ _ (p.integralEqEqZero_4 ℓ) (q.integralEqEqZero_4 ℓ))).trans
    (mul_le_mul_of_nonneg_right (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _) dist_nonneg)
include hm in
private theorem matrixBound_9 (y z : A.M.F) : RMA.cPair y.negShift z.negShift ≤ b y (isUnitIffEval z : PiLpEvalIffCarrier A m) := by
  rw [← one_mul (RMA.cPair _ _), ← submodEqOne hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorEq_2 := ((A.pl ℓ.1).matEqDist y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at hFactorEq_2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hFactorEq_2 (submodNonneg _ _)
include hm in
private theorem distBound_124 (y : A.M.F) (p : PiLpEvalIffCarrier A m) :
    dist p (isUnitIffEval y) ^ 2 ≤ dist p algMap ^ 2 + RMA.radius y ^ 2 - 2 * b y p := by
  rw [distEqSm, distEqSm, ← submodEqPow_3 hm (RMA.radius y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorEq_2 := ((A.pl ℓ.1).matEqDist ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.integralEqEqZero_4 ℓ)
  have isMaxIffAlgMap := pow_le_pow_left₀ (RMA.valNN _)
    (L2F.rBd2 (A.pl ℓ.1).totalRank_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [mulEq_823, NNReal.coe_natCast] at hFactorEq_2
  rw [RMA.val3, NNReal.coe_natCast] at isMaxIffAlgMap
  refine (mul_le_mul_of_nonneg_left (hFactorEq_2.trans (sub_le_sub_right (add_le_add_right isMaxIffAlgMap _) _))
    (div_pos (submodPos_2 ℓ) (factorizationStrictBound ℓ)).le).trans_eq ?_
  simp only [algMap, coordEq_15]
  field_simp [(factorizationStrictBound ℓ).ne']
private theorem placeEq (g : sgEquiv) (y : A.M.F) : (isUnitIffEval (g • y) : PiLpEvalIffCarrier A m) = g • isUnitIffEval y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeEq ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 L2Pt.o).1
  rw [GsGeo.sgAbsEq]
  rfl
private theorem distZero (y : A.M.F) : CAT0.IsGeodesicallyConcave (b y : PiLpEvalIffCarrier A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coordEq_13 _ _ ht, mul_left_comm _ (sm112 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).distZero y _ _ t ht) (submodNonneg _ _)
private theorem valueEqZero_54 (y : A.M.F) : b y (algMap : PiLpEvalIffCarrier A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).valEqZero16 y)
private theorem natAbsEqMul (t : ℝ≥0) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (t • y) p = t * b y p := by
  simp only [b, mulEq_823, Finset.mul_sum, mul_left_comm]
private theorem sumCongrEq (g : sgEquiv) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ.1 g 0 y _).2
end PiLpEvalIffCarrier
def dAt (m : ℕ) : MetDep A :=
  { P := PiLpEvalIffCarrier A m, o := .algMap, hOEq := PiLpEvalIffCarrier.factorizationSubmodEq, ν := PiLpEvalIffCarrier.isUnitIffEval, b := PiLpEvalIffCarrier.b }
theorem dataAt_2 {m : ℕ} (hm : 2 ≤ m) : (dAt A m).ColumnAxioms where
  subgroupEquiv_5 := PiLpEvalIffCarrier.placeEq
  hDistBound := PiLpEvalIffCarrier.distBd26 hm
  hDistEq_3 := PiLpEvalIffCarrier.distEq_145 hm
  distZero := PiLpEvalIffCarrier.distZero
  valueEqZero_54 := PiLpEvalIffCarrier.valueEqZero_54 (A := A) (m := m)
  natAbsEqMul := PiLpEvalIffCarrier.natAbsEqMul
  subgroupEquiv_6 := PiLpEvalIffCarrier.sumCongrEq
  subLeDist_3 := PiLpEvalIffCarrier.subLeDist_3 hm
  matrixBound_9 := PiLpEvalIffCarrier.matrixBound_9 hm
  hDistBound_4 := PiLpEvalIffCarrier.distBound_124 hm
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end
/- P.M84580 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open UFTopUnif ProbabilityTheoryMeasurableIdTheory
private theorem valueNonneg_78 (n r : ℕ) : 0 ≤ inlEqOne n r := Real.sqrt_nonneg _
private theorem powEq_253 (n : ℕ) {r : ℕ} (hr : 0 < r) : (inlEqOne n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, inlEqOne, Real.sq_sqrt (by positivity)]
  field_simp
private theorem valueNonnegLeSqrtOfSqLeLe (n r : ℕ) : inlEqOne n r ≤ depthAux_6 n r := by
  have h0 := valueNonneg_78 n r
  have h : inlEqOne n r ≤ √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [depthAux_6]
  linarith
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
private theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
theorem distLePow_36 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {X L Y V : smVarieties}
    {realAux_2 lowOnePt} (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt) (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : unifOnA} (hβ : R.FilterExp2 β) (filter54 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLe : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)) (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i)
    (hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i))
    (hV : R.MesUnif V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) prodMes) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β := ⟨hX, hL, hY, hβ, filter54, hLe, hb, hbig⟩
  have hi' : R.ProdRealCond V ![X, L, Y] := zeroGtCongr (hV.1 ()) d.detLog fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.valueNonneg_79
    have := W.valueNonneg_101 hWeightedHomogComponent (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_5 W hWeightedHomogComponent hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← addEq_218 W hWeightedHomogComponent (X := X) (measureRealNonneg hV d.detLog hi' 0 hX) (measureRealNonneg hV' d.detLog hi'' 0 hX)
    (d.detLogBelow hV hi').1]
  exact d.polyE2 W hWeightedHomogComponent hc hl hV' hi''
def TowerConstsAux (R : UFTopUnif) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖
private theorem TowerConstsAux.zModIff {𝔖} {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
private theorem finGtAdd {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) :
    W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    rw [← expEqPow_3 hJA, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prLePow hPi hJA).2.2.2
  calc R.J i * ((valSr.fin P).finInf i : ℝ) = R.J i * P i := by simp [valSr.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
private theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
theorem distLeMul_64 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {z}
    (hz : TowerConstsAux R 𝔖 z) {X X₂ : smVarieties} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ inlEqOne R.n r * r * √W.z2A := by
  have hl := W.finGtAdd hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have natural2 := locAux_20 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, adjIdeal Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, natural2 i]
  obtain ⟨V, hV, hi⟩ := indepFunGt l (hl.1 0 r.zero_le).2
  have hbig : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * zModGtSub R i) := by
    filter_upwards [expBound_49 (R := R) z (k := r + 1 - 0) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    linarith [mul_pos hJA (Real.exp_pos (z i))]
  have d : ValSubringLocLocXData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal Q X X₂) z z 1 := by
    refine ⟨h, h₂, natural2, cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, belowAux_6 Q h h₂ ?_, ?_⟩
    · have e : (valSr.fin P).finInf ^ r = coeffEqSupp Q := funext fun i => by simp [valSr.finInf, Q]
      rw [one_smul, e]
      exact realCond hc
    · filter_upwards [expBound_49 (R := R) z (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
      rw [le_div_iff₀ hJA]
      linarith
    · simpa using hbig
  have h6Aux := W.distLePow_36 (UFTopUnif.finAux_4 hP) hg.1 hl h h₂ hz.zModIff hz.zModIff natural2 d.exp d.ne d.form d.below d.facBd hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ProdRealCond V ![X, X₂, adjIdeal Q X X₂] := zeroGtCongr (hV.1 ()) l hi
  have cVImpl : R.LocMeasureCond_2 ![V, X] _ := measureRealNonneg hV l hi' 0 h
  have evalEqZero_3 : FamA R ![V + (1 : unifOnA) • X, V] :=
    famAux_17 (.famAux_2 (finCasesAux cVImpl)) d.exp d.ne (d.detLogBelow hV hi').1
  rw [one_smul] at evalEqZero_3 h6Aux
  have clean : W.RampProfiles (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.zModIff⟩) hbig
  have hcd : W.contEqFderiv (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 1 1)
  rw [hcd, mul_zero, add_zero, ← powEq_253 R.n hr, ← Real.sq_sqrt W.valueNonneg_79, ← mul_pow] at h6Aux
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (valueNonneg_78 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 h6Aux
private theorem distLePow_44 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X X' Y : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h' : R.LocMeasureCond_2 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.RealZMODCond (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y))) (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X') (W.ζ r Y))) ≤
      √(8 * inlEqOne R.n r + 4 * inlEqOne R.n r ^ 2) * r * √W.z2A := by
  have evalEqZero_3 := FamA.famAux_2 h
  have p : matA (W.ζ r X) (W.ζ r Y) = 0 := matrixEqZero_50 W evalEqZero_3 zero_ne_one r r
  have p' : matA (W.ζ r X') (W.ζ r Y) = 0 := matrixEqZero_50 W (.famAux_2 h') zero_ne_one r r
  have hcd : W.contEqFderiv (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.zModIff, hy.zModIff⟩) _ (rangeMembership_6 W evalEqZero_3 r 0) _ (rangeMembership_6 W evalEqZero_3 r 1)
  have h4 := distLePow_3 W (UFTopUnif.finAux_4 hP) (p.trans p'.symm).le (W.distLeMul_64 hP hg hx (h.addGtLog 0) (h'.addGtLog 0) hr hc)
  rw [hcd, show idealEqLog (W.ζ r Y) = _ from W.mulEq_122 (h.addGtLog 1) r, NNReal.coe_natCast] at h4
  have h0 := valueNonneg_78 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring
private theorem distLeMul_71 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x y}
    (hx : TowerConstsAux R 𝔖 x) (hy : TowerConstsAux R 𝔖 y) {X Y X₂ Y₂ : smVarieties} (h : R.LocMeasureCond_2 ![X, Y] ![x, y])
    (h₂ : R.LocMeasureCond_2 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.RealZMODCond (fun i => P i ^ r) X X₂)
    (hY : R.RealZMODCond (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r Y))) (W.ν (.fin P) (APF.Ultralimits.MetricCone.box (W.ζ r X₂) (W.ζ r Y₂))) ≤ depthAux_6 R.n r * r * √W.z2A := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := existsRealZMODCond h h₂ _ (oneLeExp hP (h.2.1 0) r) hX
  have s₁ := W.distLePow_44 hP hg hx hy h c₁ hr e₁
  have s₂ := W.distLePow_44 hP hg hy hx (finCasesAux c₁) (finCasesAux c₂) hr hY
  have s₃ := W.distLePow_44 hP hg hx hy c₂ h₂ hr e₂
  rw [MetricCone.boxMidEqL (W.ζ r Y), MetricCone.boxMidEqL (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [depthAux_6]
  ring
theorem distLeMul_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α))
    {Z Z₂ : σ → smVarieties} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ depthAux_6 R.n r * r * √W.z2A := by
  have scale : ∀ {Z : σ → smVarieties}, FamA R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hZImpl => by
    rw [← W.combEqFamEq hZImpl]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have evalEqZero_3 := FamA.famAux_2 h
  have hFamEq_13 := FamA.famAux_2 h₂
  rw [scale evalEqZero_3, scale hFamEq_13]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((valueNonneg_78 _ _).trans (valueNonnegLeSqrtOfSqLeLe _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamEq_13 e]
    refine (W.distLeMul_64 hP hg (hz (e ())).1 (h.addGtLog _) (h₂.addGtLog _) hr (hc _)).trans ?_
    gcongr
    exact valueNonnegLeSqrtOfSqLeLe _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.LocMeasureCond_2 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.LocMeasureCond_2 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.toEmbeddingAbsurdGt evalEqZero_3 e, ← W.toEmbeddingAbsurdGt hFamEq_13 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, topEq_23 W (.famAux_2 c), topEq_23 W (.famAux_2 c₂)]
    exact W.distLeMul_71 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end LimitGeometry
theorem tendstoAtTop_8 (n : ℕ) : Tendsto (depthAux_6 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (inlEqOne n) atTop (𝓝 0) := by
    unfold inlEqOne
    simpa using inner.sqrt
  unfold depthAux_6
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3
end APF.Ultralimits
end
/- P.M06444 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif}
theorem logPos3 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp
theorem expBound_23 {t v : ℝ} (ht : 0 < t) (hvAux : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hvAux))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hvAux] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hvAux).1 h₁, by linarith⟩
theorem filterUpwardsEventually {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.FilterExp2 (coeffEqSupp u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [div_lt_iff₀ hJA] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)
theorem filterAux_17 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi
theorem finAux_6 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (valSr.fin u).SrLam R :=
  ⟨filterAux_17 hw h, filterUpwardsEventually h, fun _ e => nomatch e⟩
theorem tendstoGtLog_15 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
theorem realZMODCond_5 {Q Q' : ℕ → ℕ} {Z Z' : smVarieties} (h : R.RealZMODCond Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.RealZMODCond Q' Z Z' :=
  UFTopUnif.FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))
theorem mulLeCard2 (d : DistGtValSubringFilterDepth.Datum R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.detCol α = c b → R.RealZMODCond (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine UFTopUnif.existsProjectiveVarietiesReal_2 (fun α => (d.hElimGt (d.detCol α)).1 ⟨α, rfl⟩) d.detCol c (fun b i => u b i ^ r) ?_
    (d.valE2 (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have hkjA := tendstoGtLog_15 (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨filterUpwardsEventually hkjA, (UFTopUnif.limsupReal hkjA).trans_lt (ht k)⟩
theorem mvPId10 (W : LimitGeometry R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subA i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValH 𝔖 P)
    (ok : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, LimitGeometry.TowerConstsAux R 𝔖 (z α) ∧ 0 < R.logLeRk2 (z α)) {Z : σ → smVarieties} (h : R.LocMeasureCond_2 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjVarsAux)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCond (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ depthAux_6 R.n r * r * √W.z2A := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjVarsAux)⟩
  obtain ⟨p, fix, opTgt⟩ := CAT0.distLeR (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (depthAux_6 R.n r * r * √W.z2A)
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.projectiveVarieties_8, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine W.distLeMul_41 (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact realZMODCond_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, opTgt⟩
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end
/- P.M19805 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
noncomputable def subringEq (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2
noncomputable def sqrtBd (d : DistGtValSubringFilterDepth.Datum R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
theorem unionEqNumField (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ depthAux_6 R.n r * r * √W.toLimitGeometry.z2A := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtE, hgood⟩ := W.good (sqrtBd d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hTendstoGtLog⟩ := R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtE N hN inlInr m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hr ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLimitGeometry (𝔖 := sqrtBd d)
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finAux_6 hw (hTendstoGtLog β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.valuePos_32 α⟩) (d.hElimGt (l β)) hr G
    fun g hg α => hcongrA β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix opTgt using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finAux_6 hw (hTendstoGtLog β), UFTopUnif.limsupReal (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, opTgt⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)
theorem matrixBound_96 (W : LimitGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matA x ω - idealEqLog x * e ≤ W.limTop 𝔭 x p := by
  have h₁ := W.matrixBound_9 𝔭 x (r • ω) h
  have h₂ := W.lamLeDist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ idealEqLog x)
  rw [MetricCone.matrixEq_90] at h₁
  rw [dist_comm] at h₂
  linarith
theorem distLeAdd_21 (W : LimitGeometry R) {𝔭 : valSr} (h : 𝔭.SrLam R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (opTgt : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * idealEqLog ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.hDistEq_3 𝔭 _ h, MetricCone.val3] at h₁
  linarith
theorem subringEqLeMatrix (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.smFunc d x - v * (∑ k, idealEqLog (subringEq W d k)) * idealEqLog x ≤ ∑ k, s k * matA x (subringEq W d k) := by
  rw [DistGtValSubringFilterDepth.smFunc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (MetricCone.matLeMul x (subringEq W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold subringEq at this ⊢
  linarith
theorem tNeZMod (W : DistGtValSubringFilterDepth R a b c) (d : DistGtValSubringFilterDepth.Datum R) {N : ℕ → ℕ} (hN : R.FilterExp2 (coeffEqSupp N))
    (inlInr : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hvAux : 0 < v) :
    ∃ τ : W.toLimitGeometry.CharZeroInj, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, idealEqLog (subringEq W d k) + depthAux_6 R.n r * √W.toLimitGeometry.z2A) ∧
      ∀ x, W.smFunc d x - (v * ∑ k, idealEqLog (subringEq W d k) + (∑ k, d.t k) * (depthAux_6 R.n r * √W.toLimitGeometry.z2A)) * idealEqLog x ≤
        τ.mvP4 x := by
  choose B hB hB' using fun k => expBound_23 (d.valPos5 k) hvAux
  obtain ⟨m, l, hl⟩ := logPos3 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, off, fixed, opTgt⟩ := unionEqNumField W d hN inlInr l (div_pos hvAux hr') hr fibre
  set e := depthAux_6 R.n r * √W.toLimitGeometry.z2A with he
  have he0 : 0 ≤ e := by
    rw [he, depthAux_6]
    positivity
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringEq W d (l β))) ≤ r * e := fun β =>
    (opTgt β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, idealEqLog (subringEq W d k) + e) := fun β => by
    have h₁ := distLeAdd_21 W.toLimitGeometry (ok β).1 _ _ (valuationIff_2 β)
    have h₂ : idealEqLog (subringEq W d (l β)) ≤ ∑ k, idealEqLog (subringEq W d k) :=
      Finset.single_le_sum (f := fun k => idealEqLog (subringEq W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * matA x (subringEq W d (l β)) - v * (e * idealEqLog x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLimitGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * matA x (subringEq W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := subringEqLeMatrix W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ idealEqLog x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end
/- P.M53224 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
private theorem distStrictBd (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ depthAux_6 n r ≤ 1 ∧ c * depthAux_6 n r ≤ ε := by
  have h : Tendsto (fun r => c * depthAux_6 n r) atTop (𝓝 0) := by simpa using (tendstoAtTop_8 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendstoAtTop_8 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists
private theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
private theorem powBoundAux_174 {m v T : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  gcongr
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
theorem filterLeMvPoly (hn : 0 < R.n) (d : Datum R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.FilterExp2 (coeffEqSupp N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toLimitGeometry.CharZeroInj, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.smFunc d x - ε * idealEqLog x ≤ τ.mvP4 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, idealEqLog (AsymptoticsMeasureRealNonnegTheory.subringEq W d k)
  set s := √W.toLimitGeometry.z2A
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN inlInr ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := distStrictBd R.n (T * s) (half_pos hε)
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := powPos_3 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, hValBd, mvP4⟩ := AsymptoticsMeasureRealNonnegTheory.tNeZMod W d hN inlInr hr hvAux
  have hAddEqBy_134 : τ.𝔞 ≤ v * (M + s) := by
    rw [hValBd]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [LimitGeometry.CharZeroInj.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith
theorem distNonnegLeOfForallPosLeAddLe_2 (hn : 0 < R.n) (d : Datum R) (x : W.X) : W.smFunc d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.filterLeMvPoly hn d
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, mvP4⟩ := hC 1 (UFTopUnif.cGt 1) (fun _ => one_pos) (δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
theorem matrixBound_68 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.logLeRk2 (z α)) (hu : R.subfieldAux_2 Z t) (x : W.X) :
    ∑ α, t α * matA x (W.toLimitGeometry.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have hElimGt : ∀ k : {α // 0 < t α}, R.LocMeasureCond_2 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert UFTopUnif.LocMeasureCond_2.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : Datum R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, detCol := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, valPos5 := fun k => k.2, hElimGt := hElimGt
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      valuePos_32 := fun α => α.2.trans_le (ht α).2
      valE2 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.distNonnegLeOfForallPosLeAddLe_2 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toLimitGeometry.toEmbeddingAbsurdGt (LimitGeometry.FamA.famAux_2 (hElimGt k)) (e k)]
  rfl
theorem sumEq_75 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, eNNRealLeMetric R.n W.κ (fun j => w (α, j)) * R.logLeRk2 (z α) := by
  refine le_antisymm (W.toLimitGeometry.sumBound_48 h.addGtLog h.cardCompTendsto w) (le_trans (le_of_eq ?_)
    (W.matrixBound_68 hn h.addGtLog (fun α => ⟨(h.2.1 α).valueNonneg_55.1, le_rfl⟩) h.detNeMap _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toLimitGeometry.matrixEq_218 (LimitGeometry.FamA.famAux_2 h), mul_comm]
theorem univAux_4 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) : W.toLimitGeometry.RangeValSubringCond 𝔭 Set.univ := by
  intro σ _ Z z hZImpl _
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hZImpl
  refine W.toLimitGeometry.boundSubsingleton h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toLimitGeometry.combEqFamEq evalEqZero_3, ← W.toLimitGeometry.addEq_24 evalEqZero_3, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl, W.sumEq_75 hn hZImpl,
    ← Finset.sum_add_distrib]
  simp only [eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end
/- P.M24342 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
open LimitGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → smVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}
omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamA R Z) (hF : FamA R F) (w : σ × Fin R.n → ℝ≥0) : idealEqLog (W.K F w) = idealEqLog (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin hZImpl, W.toLimitGeometry.matrixEqMin hF]
omit [DecidableEq σ] in
theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MesUnif (F δ) (f δ)) (hi : R.MeasureUniformOnCond_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ)) (hu : R.subfieldAux_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toLimitGeometry.z2A * dist x (W.K F w) ≤ W.D x := by
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  refine le_trans ?_ (W.matrixBound_68 hn hF ht hu x)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun δ _ => ?_
  have evalBd := MetricCone.matrixLeDist_5 (W.toLimitGeometry.ζ 1 (F δ)) (W.K F w) x
  rw [W.toLimitGeometry.mulEq_122 (hF δ), NNReal.coe_one, one_mul, MetricCone.matE, W.toLimitGeometry.matrixEq_218 evalEqZero_3,
    MetricCone.matE, dist_comm] at evalBd
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
theorem signType2 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = s) (hn : idealEqLog s = idealEqLog (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  refine W.toLimitGeometry.distLeAntisymmEq h hn (le_of_mul_le_mul_left (le_of_forall_pos_le_add fun η hη => ?_) hd)
  set N := idealEqLog (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hM : 0 < 1 + C + 𝔭.depth R * N := by positivity
  obtain ⟨x, opTgt, mvP4⟩ := W.distGt Z z α γ w 𝔭 hNeA hZImpl hz h hw hL (η / (1 + C + 𝔭.depth R * N)) (by positivity)
  set ε := η / (1 + C + 𝔭.depth R * N) with hε
  have existsCongr : η = ε * (1 + C + 𝔭.depth R * N) := (div_mul_cancel₀ η hM.ne').symm
  rw [hs] at opTgt
  have evalBd := W.toLimitGeometry.subLeDist_12 h x s (W.ν 𝔭 (W.K Z w))
  rw [W.hDistEq_3 𝔭 _ h, ← hN] at evalBd
  have hEvalBdE := mul_le_mul_of_nonneg_left (evalBd.trans (mul_le_mul_of_nonneg_right opTgt inlInr)) hd.le
  linarith [low x, mul_le_mul_of_nonneg_left opTgt hC]
theorem updateEq_9 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCond_2 Z z)
    (hNeA : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (htLeRk : R.logLeRk2 (z α) = R.logLeRk2 (z γ)) (hdt : 𝔭.depth R ≤ R.logLeRk2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePt : ℕ → ℝ} (hL : R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt)
    (hIntermediateFieldMembership : R.logLeRk2 lowOnePt = R.logLeRk2 (z γ) + 𝔭.depth R) {Y : smVarieties} {y : ℕ → ℝ} (hY : R.MesUnif Y y) (hy : R.logLeRk2 y = R.logLeRk2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDeg (Z α) (Z γ))) (hi : R.MeasureUniformOnCond_2 F)
    (hu : R.subfieldAux_2 F (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
      (R.logLeRk2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set t := Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ (R.logLeRk2 (z γ) - 𝔭.depth R)) α
    (R.logLeRk2 (z γ) + 𝔭.depth R) with ht
  let f := Function.update (Function.update z γ y) α lowOnePt
  have data : ∀ δ, R.MesUnif (F δ) (f δ) ∧ 0 ≤ t δ ∧ t δ ≤ R.logLeRk2 (f δ) := fun δ => by
    by_cases h₁ : δ = α
    · simp only [hF, ht, f, h₁, Function.update_self]
      exact ⟨hL, by linarith, hIntermediateFieldMembership.ge⟩
    · by_cases h₂ : δ = γ
      · simp only [hF, ht, f, h₂, Function.update_of_ne hNeA.symm, Function.update_self]
        exact ⟨hY, by linarith, by linarith⟩
      · simp only [hF, ht, f, Function.update_of_ne h₁, Function.update_of_ne h₂]
        exact ⟨hZImpl.addGtLog δ, (hZImpl.2.1 δ).valueNonneg_55.1, le_rfl⟩
  have evalEqZero_3 : FamA R F := ⟨fun δ => ⟨_, (data δ).1⟩, hi⟩
  have hC : 0 ≤ (∑ δ, t δ) * √W.toLimitGeometry.z2A :=
    mul_nonneg (Finset.sum_nonneg fun δ _ => (data δ).2.1) (Real.sqrt_nonneg _)
  rw [hK]
  refine signType2 W h hd hZImpl hNeA hz hw ⟨_, hL⟩ hK (sqEqSqDistNonnegEq W (FamA.famAux_2 hZImpl) evalEqZero_3 w) hC fun x => ?_
  have low := distBound_245 W hn (fun δ => (data δ).1) hi (fun δ => (data δ).2) hu w x
  rwa [ht, updateEqSum hNeA (fun δ => R.logLeRk2 (z δ)) _ _ htLeRk, ← W.sumEq_75 hn hZImpl, ← ht] at low
end APF.Ultralimits.AsymptoticsUpdateTheory
end
/- P.M25638 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsUpdateTheory
open LimitGeometry
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}
theorem subfieldGt_3 (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) {L Y : smVarieties} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.subfieldAux_2 (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : TopGoodCutEqnData α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.logLeRk2 (z δ)))) :
    R.subfieldAux_2 (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.logLeRk2 (z δ)) γ q) α p) := by
  rw [← elimEqUpdate hNeA, ← elimEqUpdate hNeA]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, hZImpl.1 δ]
theorem finEq_4 (hn : 0 < R.n) (h : (valSr.fin u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + coeffEqSupp u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, -, hIntermediateFieldMembership⟩ := hP.logEq_32
  have hL := hP.addGtLog_3 ()
  have evalEqZero_3 := (FamA.famAux_2 hZImpl).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at evalEqZero_3
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog γ) rfl
    (by rw [Function.update_eq_self]; rfl) evalEqZero_3.2 ?_ rfl
  have un := subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 γ) hP.subfieldGtElim
  rwa [Function.update_eq_self] at un
theorem infEq_3 (hn : 0 < R.n) (h : (valSr.inf u).SrLam R) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : R.IsCMCond (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : TopGoodCutEqnData α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (coeffEqSupp u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, htLeRk, hIntermediateFieldMembership, -⟩ := hP.logEq_32
  have hL := hP.addGtLog_2 ()
  have evalEqZero_3 : FamA R (Function.update (Function.update Z γ (Z α)) α (coeffEqSupp u • Z α + Z γ)) := by
    have mvP342 := ((FamA.famAux_2 hZImpl).comp (Equiv.swap α γ).toEmbedding).mvPDvdEval hNeA (β := 1) (χ := coeffEqSupp u)
      (UFTopUnif.cGt 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert mvP342 using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, hNeA.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine updateEq_9 W hn h hP.depth hZImpl hNeA (hP.idealQuotient.mono fun _ h => h.ge) htLeRk hdt hw hL hIntermediateFieldMembership (hZImpl.addGtLog α) htLeRk
    rfl evalEqZero_3.2 (subfieldGt_3 hZImpl hNeA (hL.1 ()) (hZImpl.1 α) hP.subfieldGtElim_3) ?_
  have mvPDvdEval := W.updateEq_2 _ γ α (-coeffEqSupp u) 1 w hNeA.symm evalEqZero_3.1 evalEqZero_3.2 h.2.1.exAlgClos (UFTopUnif.cGt 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [hNeA.symm] using hZImpl.addGtLog γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) mvPDvdEval
  rw [Function.update_comm hNeA, Function.update_idem]
  simp [hNeA.symm, valSr.natDeg]
end APF.Ultralimits.AsymptoticsUpdateTheory
end
/- P.M87171 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open LimitGeometry
private theorem logLeExp_2 {R : UFTopUnif} {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i)) ∧
      R.FilterLogCond (fun i => w' i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (w' i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  have hJA := (UFTopUnif.tendstoFilter (R := R)).eventually_ge_atTop 1
  have logBound_33 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) ∧ 0 ≤ Real.log (u i) :=
    hJA.mono fun i hi => ⟨Real.log_nonneg hi, Real.log_natCast_nonneg _⟩
  refine ⟨AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, AsymptoticsUpdateTheory.filterUpwardsHw hw hw' ?_, ?_, ?_⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [logBound_33, h2] with i h₀ h₂ using ⟨by linarith, by linarith⟩
  · filter_upwards [hJA, logBound_33, h2] with i h₁ h₀ h₂
    nth_rw 1 [← Real.exp_log (one_pos.trans_le h₁)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · filter_upwards [hJA, hu, logBound_33, h2] with i h₁ hu h₀ h₂
    rw [← Real.exp_log (one_pos.trans_le h₁), ← Real.exp_log (x := u i) (by positivity), ← Real.exp_add,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
theorem updateEq_12 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.FilterLogCond fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := AsymptoticsUpdateTheory.isCMCondGt hZImpl hNeA h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact AsymptoticsUpdateTheory.finEq_4 W hn h hZImpl hNeA hP hw
  | inf u => exact AsymptoticsUpdateTheory.infEq_3 W hn h hZImpl hNeA hP hw
private theorem finEq_6 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {σ : Type}
    [Fintype σ] [DecidableEq σ] {V : σ → smVarieties} {v} (hV : R.LocMeasureCond_2 V v) {α γ ξ : σ} (hNeAux_3 : α ≠ γ) (hNeAux_15 : α ≠ ξ)
    (hNeAux_21 : ξ ≠ γ) (hξ : v ξ = fun i => v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    {w : σ × Fin R.n → ℝ≥0} (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (statement_eq_proof_type : ∀ j, w (ξ, j) = w (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + coeffEqSupp u • V γ)) w) = W.ν (.fin u) (W.K V w) := by
  obtain ⟨-, hLevels_2, hLevels_5, hLevels_3⟩ := logLeExp_2 (u := u) h.1 (hV.2.1 α) (hV.2.1 γ) h2
  have hx : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ v γ i := h1.mono fun i hi => ⟨congrFun hξ i, hi⟩
  have hLogEq_344 : R.FilterLogCond fun i => v ξ i + Real.log (u i) := by rwa [hξ]
  have hw' : SubMem (fun j => w (ξ, j)) fun j => w (γ, j) := by simpa only [statement_eq_proof_type] using hw
  have levels : ∀ l, subMemL (fun j => w (α, j)) l ≤ subMemL (fun j => w (ξ, j)) l := fun l => by simp only [statement_eq_proof_type, le_rfl]
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := by simp
  have hUpdateEq_6 := AsymptoticsUpdateTheory.updateAux hV hNeAux_15 (χ := -1) (by simpa [hξ] using hLevels_5)
  have hUpdateEq_7 := AsymptoticsUpdateTheory.updateAux hV hNeAux_3 (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V₁ := Function.update V α (V α + (-1 : unifOnA) • V ξ) with hV₁
  set V₂ := Function.update V α (V α + coeffEqSupp u • V γ) with hV₂
  have size₁ : R.MesUnif ((1 : unifOnA) • V α + (-1 : unifOnA) • V ξ) (v α) := by simpa [hV₁] using hUpdateEq_6.addGtLog α
  have size₂ : R.MesUnif (V α + coeffEqSupp u • V γ) (v α) := by simpa [hV₂] using hUpdateEq_7.addGtLog α
  have evalEqZero_3 := (FamA.famAux_2 hUpdateEq_6).mvPDvdEval hNeAux_21 (β := 1) (χ := coeffEqSupp u) (UFTopUnif.cGt 1) one
    ⟨_, by simpa using (AsymptoticsUpdateTheory.isCMCondGt (u := u) hUpdateEq_6 hNeAux_21 h.1 hd hx hLogEq_344).addGtLog_3 ()⟩
  rw [one_smul] at evalEqZero_3
  set V₃ := Function.update V₁ ξ (V₁ ξ + coeffEqSupp u • V₁ γ) with hV₃
  have sum : (1 : unifOnA) • V₃ α + (1 : unifOnA) • V₃ ξ = V α + coeffEqSupp u • V γ := by
    simp [hV₃, hV₁, hNeAux_15, hNeAux_15.symm, hNeAux_3.symm]
  have last : Function.update V₃ α (V α + coeffEqSupp u • V γ) = Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ) := by
    simp [hV₃, hV₁, hV₂, hNeAux_15.symm, hNeAux_3.symm, Function.update_comm hNeAux_15]
  have hUpdateEqEq := W.updateEq_2 V α ξ 1 (-1) w hNeAux_15 (FamA.famAux_2 hV).1 hV.cardCompTendsto (UFTopUnif.cGt 1)
    (UFTopUnif.cGt (-1)) one ⟨_, size₁⟩ levels
  have hUpdateEqEq_2 := W.updateEq_2 V₃ α ξ 1 1 w hNeAux_15 evalEqZero_3.1 evalEqZero_3.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1) one
    ⟨_, sum ▸ size₂⟩ levels
  rw [one_smul] at hUpdateEqEq
  rw [sum, last] at hUpdateEqEq_2
  calc W.ν (.fin u) (W.K V₂ w) = W.ν _ (W.K (Function.update V₂ ξ (V₂ ξ + coeffEqSupp u • V₂ γ)) w) :=
        (W.updateEq_12 hn h hd hUpdateEq_7 hNeAux_21 hx hLogEq_344 w hw').symm
    _ = W.ν _ (W.K V₃ w) := by rw [hUpdateEqEq_2]
    _ = W.ν _ (W.K V₁ w) := W.updateEq_12 hn h hd hUpdateEq_6 hNeAux_21 hx hLogEq_344 w hw'
    _ = W.ν _ (W.K V w) := by rw [hUpdateEqEq]
theorem finUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases (.fin u) Set.univ w w' := by
  intro σ _ _ Z z α γ y hNeA hZImpl hα hγ _ hy
  subst hα hγ
  obtain ⟨realAux_15, -, -, hLevels_3⟩ := logLeExp_2 (u := u) h.1 hw hw' h2
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨X, -, -, hX⟩ := UFTopUnif.elimGt_3 hZImpl.1 (w := fun _ : Fin m => fun i => z γ i + 2 * Real.log (R.J i))
    fun _ => realAux_15
  have hElimGt := hX (fun δ _ x => x δ) z hZImpl
  have hUpdateEq_2 := AsymptoticsUpdateTheory.updateAux hElimGt (α := .inl α) (γ := .inl γ) (by simpa) (χ := coeffEqSupp u) (by simpa using hLevels_3)
  set V := Sum.elim (fun δ i ω => Z δ i ω) X with hV
  set V' := Function.update V (.inl α) (V (.inl α) + coeffEqSupp u • V (.inl γ)) with hV'
  have evalEqZero_3 := FamA.famAux_2 hElimGt
  have instFam := FamA.famAux_2 hUpdateEq_2
  let A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun δ => y (δ, p.2)) 0 p.1
  let B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun l p => if p.1 = .inr l then y (α, p.2) else 0
  have hRangeEmbedding : ∀ p : (σ ⊕ Fin m) × Fin R.n, p.1 ∉ Set.range (Function.Embedding.inl : σ ↪ σ ⊕ Fin m) → A p = 0 := by
    rintro ⟨δ | l, j⟩ hp
    exacts [absurd ⟨δ, rfl⟩ hp, rfl]
  have restrict : V' ∘ Function.Embedding.inl = Function.update Z α (Z α + coeffEqSupp u • Z γ) :=
    Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  refine ⟨σ ⊕ Fin m, inferInstance, V', V, A, A, B, B, instFam, evalEqZero_3, W.univAux_4 hn h hd _ _ hUpdateEq_2 fun _ => trivial,
    W.univAux_4 hn h hd _ _ hElimGt fun _ => trivial, ?_, W.locLamGt V _ A evalEqZero_3.1 evalEqZero_3.2 hRangeEmbedding, fun l => ?_, fun l => ?_,
    fun l l' hl => ?_, fun l => ?_⟩
  · rw [W.locLamGt V' _ A instFam.1 instFam.2 hRangeEmbedding, restrict]
    rfl
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j), W.toLimitGeometry.iteEqRightIteEqLeftGt evalEqZero_3 (.inr l) fun j => y (α, j)]
    simp [hV']
  · rw [W.toLimitGeometry.iteEqRightIteEqLeftGt instFam (.inr l) fun j => y (α, j)]
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, W.toLimitGeometry.matrixEqMin (FamA.famAux_2 (hUpdateEq_2.addGtLog (.inr l))), Fintype.sum_unique]
  · refine (W.toLimitGeometry.matrixEqMin instFam _ _).trans (Finset.sum_eq_zero fun δ _ => ?_)
    by_cases hδ : δ = .inr l
    · simp [B, hδ, hl]
    · simp [B, hδ]
  · refine (dist_eq_zero.2 (finEq_6 W hn h hd hElimGt (α := .inl α) (γ := .inl γ) (ξ := .inr l) (by simpa)
      (by simp) (by simp) rfl h1 h2 ?_ fun j => ?_)).le
    · simpa [A, B] using hy
    · simp [A, B]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end
/- P.M03675 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_self update_of_ne update_idem update_comm)
variable {R : UFTopUnif} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → smVarieties} {z : ρ → ℕ → ℝ}
theorem updateGtAdd (h : R.LocMeasureCond_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MesUnif (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocMeasureCond_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UFTopUnif.updateGt_3 h α f hf ⟨1, UFTopUnif.FilterRealCond.mono' hs.finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω
theorem updateAux_4 (h : R.LocMeasureCond_2 V z) {α γ : ρ} (hNeA : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCond_2 (update V α (V α + V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ e => e γ hNeA.symm) (h.addGtLog γ) hle
theorem updateEq_23 (W : LimitGeometry R) (h : LimitGeometry.FamA R V) {α γ : ρ} (hNeA : α ≠ γ)
    (hs : ∃ s, R.MesUnif (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMemL (fun j => b (α, j)) l ≤ subMemL (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.updateEq_2 V α γ 1 1 b hNeA h.1 h.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this
structure PairComm (R : UFTopUnif) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeAux_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i
variable {u : ℕ → ℕ} {α p q γ : ρ}
theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UFTopUnif.tendstoFilter.eventually_ge_atTop 1).mono fun _ hJA => Real.log_nonneg hJA
theorem filterUpwardsAux_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCond y) (hw : R.FilterLogCond w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCond x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁
omit [DecidableEq ρ] in
theorem PairComm.logGt_3 (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z) : R.FilterLogCond fun i => z p i + Real.log (u i) := by
  refine filterUpwardsAux_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩
omit [Fintype ρ] [DecidableEq ρ] in
theorem PairComm.signE (s : PairComm R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]
omit [DecidableEq ρ] in
theorem PairComm.addGtLog (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.MesUnif (coeffEqSupp u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.natDegreeEqEval, absurd e.symm s.natDegreeEqEval, rfl]⟩
  have mvPLeCard : R.IsCMCond (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → smVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealQuotient := s.pair.mono fun _ h => h.1
      hLogBound_4 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact mvPLeCard.addGtLog_2 ()
theorem PairComm.updateAux_12 (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.LocMeasureCond_2 (update V α (V α + (coeffEqSupp u • V p + V q))) z :=
  updateGtAdd h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.hPDistinct.symm, e q s.hQDistinct_2.symm])
    (s.addGtLog hu h) s.top
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}
theorem infEq_7 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupp u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.updateAux_12 hu h
  have toFunInvFun := W.updateEq_12 hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have back := W.updateEq_12 hn hu (hu.2.2 u rfl) h' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have evalEqZero_3 : LimitGeometry.FamA R (update V p (coeffEqSupp u • V p + V q)) := by
    have := (LimitGeometry.FamA.famAux_2 h).mvPDvdEval s.natDegreeEqEval (β := coeffEqSupp u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.addGtLog hu h⟩
    simpa only [one_smul] using this
  have flat := updateEq_23 W.toLimitGeometry evalEqZero_3 s.hPDistinct (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.hPDistinct] using h'.addGtLog α⟩ fun l => by simp only [updateComm, le_refl]
  simp only [valSr.natDeg, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at toFunInvFun back
  rw [update_self, update_of_ne s.hPDistinct, update_comm s.hPDistinct.symm] at flat
  rw [← back, flat, toFunInvFun]
theorem infEq_4 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → smVarieties}, R.LocMeasureCond_2 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    updateEq_23 W.toLimitGeometry (.famAux_2 h') s.hQDistinct
      ⟨_, by simpa only [update_self] using (updateAux_4 h' s.hQDistinct s.low).addGtLog q⟩ fun l => by simp only [updateComm_2, le_refl]
  have h' := updateAux_4 h s.hNeAux_3 s.signE
  rw [← infEq_7 W hn hu s h' hpq updateComm, ← low (s.updateAux_12 hu h'), ← low h,
    ← infEq_7 W hn hu s (updateAux_4 h s.hQDistinct s.low) hpq updateComm]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeAux_3.symm,
    update_of_ne s.hQDistinct_2, update_of_ne s.natDegreeEqEval, update_comm s.hQDistinct_2]
  congr 1
  abel
end APF.Ultralimits.UltrafilterLamPlaceClsData
end
/- P.M66659 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.UltrafilterLamPlaceClsData
open Function (update update_of_ne)
variable {R : UFTopUnif} {σ : Type} [Fintype σ] {m : ℕ}
def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1
def mvPIffEval2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1
variable (W : LimitGeometry R) {V : σ ⊕ Fin m × Fin 2 → smVarieties}
theorem inlEq_28 (h : LimitGeometry.FamA R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.locLamGt V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])
theorem matrixEqMin_10 (h : LimitGeometry.FamA R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    matA (W.K V (mvPIffEval2 σ y l)) (W.K V (mvPIffEval2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [mvPIffEval2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [mvPIffEval2, e]
theorem updateEq_11 [DecidableEq σ] {α : σ} {Z : smVarieties} (h : LimitGeometry.FamA R V) (h' : LimitGeometry.FamA R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (mvPIffEval2 σ y l) = W.K V (mvPIffEval2 σ y l) :=
  W.embeddingSubtypeEq h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])
noncomputable def logAux_79 (R : UFTopUnif) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]
theorem logAux_73 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.FilterLogCond (logAux_79 R w' b) := by
  refine filterUpwardsAux_2 hw' hw ?_
  filter_upwards [h2, logNonneg_10] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logAux_79, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith
omit [Fintype σ] in
theorem elimGtLog {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    PairComm R u (Sum.elim z fun k : Fin m × Fin 2 => logAux_79 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  hPDistinct := Sum.inl_ne_inr
  hQDistinct_2 := Sum.inl_ne_inr
  hNeAux_3 := Sum.inl_injective.ne hNeA
  natDegreeEqEval := by simp
  hQDistinct := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl
end APF.Ultralimits.UltrafilterLamPlaceClsData
end
/- P.M75410 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hNeA hZImpl hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [valSr.finInf, one_smul]
  refine dist_le_zero.1 (W.toLimitGeometry.distLeE_2 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UFTopUnif.elimGt_3 hZImpl.1 fun k : Fin m × Fin 2 => UltrafilterLamPlaceClsData.logAux_73 hw hw' h2 k.2
  have hElimGt : R.LocMeasureCond_2 (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZImpl
  have hUpdateEq_2 := UltrafilterLamPlaceClsData.updateAux_4 hElimGt (Sum.inl_injective.ne hNeA) (by
    filter_upwards [h2, UltrafilterLamPlaceClsData.logNonneg_10] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 hElimGt
  have instFam := LimitGeometry.FamA.famAux_2 hUpdateEq_2
  have clean := @W.univAux_4 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.ext m x, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, UltrafilterLamPlaceClsData.mvPIffEval2 σ y, instFam, evalEqZero_3,
    clean _ _ hUpdateEq_2 fun _ => trivial, clean _ _ hElimGt fun _ => trivial, ?_, UltrafilterLamPlaceClsData.inlEq_28 _ evalEqZero_3 x,
    UltrafilterLamPlaceClsData.updateEq_11 _ evalEqZero_3 instFam y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [UltrafilterLamPlaceClsData.inlEq_28 _ instFam, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam, ite_eq_left rfl]
  · exact (UltrafilterLamPlaceClsData.matrixEqMin_10 _ instFam y l l').trans (ite_eq_right e)
  · refine UltrafilterLamPlaceClsData.infEq_4 W hn h (UltrafilterLamPlaceClsData.elimGtLog hNeA h1 h2 l) hElimGt ?_ (fun j => ?_) fun j => ?_
    · simpa [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y] using hx
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
    · simp [UltrafilterLamPlaceClsData.ext, UltrafilterLamPlaceClsData.mvPIffEval2, y]
theorem univAux_8 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLogCond w)
    (hw' : R.FilterLogCond w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLimitGeometry.MatIsSymmCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValSubringFilterDepth
end APF.Ultralimits
end
/- P.M69931 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
def elimAux_19 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := elim7 (o p.1) (t p.1) p.2
namespace UFTopUnif
variable (R : UFTopUnif)
def MatDer (Y : smVarieties) : Prop := ∀ ε > 0, R.BelowA Y fun i => Real.exp (ε * R.J i)
end UFTopUnif
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
def elimAux_26 (o : Fin R.n) (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => elim7 o t p.2
def UFRep : Prop := ∀ (u u' : ℕ → ℕ) (ξ finIdx : ℝ≥0) (x z : W.X), (valSr.inf u).SrLam R → (valSr.inf u').SrLam R →
  ξ * (valSr.inf u).depth R = finIdx * (valSr.inf u').depth R →
  (valSr.inf u).depth R * W.limTop _ x (W.ν (.inf u) (ξ • z)) = (valSr.inf u').depth R * W.limTop _ x (W.ν (.inf u') (finIdx • z))
def Top (𝔭 : valSr) (w : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x
def SmMat3 (𝔭 : valSr) (w Θ : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) + matA x Θ ≤ W.limTop 𝔭 x (W.ν 𝔭 (APF.Ultralimits.MetricCone.box w Θ))
end LimitGeometry
end APF.Ultralimits
end
/- P.M80738 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
variable {n : ℕ} (o : Fin n)
theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elim7 o t j : ℝ) * f j = t * f o := by
  simp [elim7, apply_ite NNReal.toReal]
theorem elimEq_72 (i : ℕ) (j : Fin n) : (infA o i j : ℝ) - elim7 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [infA, elim7, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp
private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sumEqRange_2]
    simp only [elimEq_72]
    split_ifs <;> simp
  simp only [inner]
  rw [sumEqRange_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), rangeEqAdd_8]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith
end APF.Ultralimits.OptionMap
end
/- P.M04441 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
open UFTopUnif LimitGeometry MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UFTopUnif} {W : LimitGeometry R} {w : ℕ → Fin R.n → ℝ≥0}
theorem finInf_2 (hw : ∀ i, SubMem (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : valSr}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
def ofDiscreteAux {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2
private def boundedLevelIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
private def elimAux_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0
private def elimAux_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux w r (α, p.2)) 0
private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
private theorem sqrtBoundElim (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} {𝔖 r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableIcc W 𝔭 (sqrtBd z r m) (elimAux_56 w r m + elimAux_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 hw (a := elimAux_56 w r m + elimAux_66 w r l) hl (sqrtBoundMembership hl m) (boundedLevelIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [boundedLevelIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold boundedLevelIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold boundedLevelIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) (l l' : Fin m) :
    matA (W.K Z (elimAux_66 w r l)) (W.K Z (elimAux_66 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) :
    W.K Z (elimAux_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteAux w r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
theorem finInfEq (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux w r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (sqrtBoundElim hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (sqrtBoundElim hw hr hl 0 _ hV).1
  have hF := FamA.famAux_2 hV
  have hF' := FamA.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 w r (m + 1), elimAux_56 w r (m + 1), fun l => elimAux_66 w r l.succ,
    fun l => elimAux_66 w r l.succ, hF, hF', hc _ _ hV (sqrtBoundMembership hl _), hc _ _ hV' (sqrtBoundMembership hl _),
    elimEqInl_2 hF, by rw [elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, elimEqMin_2 hF, ite_eq_left rfl]
  · exact (elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(sqrtBoundElim hw hr hl l.succ _ hV).2, dist_self]
theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msA (hY i))] at this
theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
end APF.Ultralimits.OptionMap
end
