import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison
import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits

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

/- P.M22940 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
/-- 汇集cPair等数据。 -/
structure MetricSpaceMatrixSlData {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] (ι : X → Y) : Prop where
  cPair : ∀ x z, RMA.cPair (ι x) (ι z) = cPair x z
namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] [CAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h
omit [CAT0 Y] in
/-- 改写后证明幂恒等式。 -/
theorem powEqRk (x : X) : RMA.radius (ι x) ^ 2 = MetricCone.cPair x x := by rw [← matEqPow, h.cPair]
omit [CAT0 Y] in
/-- 改写后证明RMA.radius恒等式。 -/
theorem radius (x : X) : RMA.radius (ι x) = radius x := by
  rw [← sq_eq_sq₀ (valNN _) dist_nonneg, h.powEqRk, MetricCone.powEqRk]
omit [CAT0 Y] in
/-- 改写后证明距离恒等式。 -/
theorem distEq_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, h.powEqRk, h.powEqRk, h.cPair, MetricCone.distsub]
omit [CAT0 Y] in
/-- 改写后证明两项为零。 -/
theorem aevalIff : ι 0 = 0 := iffEqZeroDist.1 (by rw [h.radius, Ultralimits.radius, dist_self])
/-- 整理多项式得两项恒等式。 -/
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, intIoi, val3, mul_pow, matE2, h.powEqRk,
    h.powEqRk, h.cPair, MetricCone.matrixEq_90, MetricCone.mat9]
  ring
/-- 由线性关系推出box恒等式。 -/
theorem box (x z : X) : ι ((APF.Ultralimits.MetricCone.box (x) (z))) = (APF.RMA.box (ι x) (ι z)) := by
  have e : RMA.radius ((APF.RMA.box (ι x) (ι z))) ^ 2 = MetricCone.cPair ((APF.Ultralimits.MetricCone.box (x) (z))) ((APF.Ultralimits.MetricCone.box (x) (z))) := by
    rw [powEqMat, h.powEqRk, h.powEqRk, h.cPair, MetricCone.hMatrixEq]
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [e, h.powEqRk])) ?_
  rw [e, h.cPair, h.cPair, MetricCone.hMatrixEq, MetricCone.matE ((APF.Ultralimits.MetricCone.box (x) (z))), MetricCone.matE ((APF.Ultralimits.MetricCone.box (x) (z)))]
  linarith [MetricCone.hMatrixBound_8 x x z, MetricCone.hMatrixBound_8 z x z, MetricCone.matE x z]
end MetricSpaceMatrixSlData
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.LimitDegree R.U u S.lam)
/-- 化简后证明距离恒等式。 -/
theorem distEq_111 {x z : S.filterAux_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z)
    (sl : S.A.SmSmH2 S.lam c y) (sl' : S.A.SmSmH2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCast.lamAux_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCast.lamAux_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')
set_option maxHeartbeats 1000000 in
/-- 改写后证明所需的ι存在。 -/
theorem mvPolyEqAeval_6 : ∃ ι : S.X → L2F P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).negShift = ι x) ∧
    ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBddGtFm a), ∃ y c, S.RepresentsFn y x.1.1 ∧ S.A.SmSmH2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBd : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distEq_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseAux_11.lipschitzWith_extend evalBd).continuous
  have val : ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y →
      S.denseAux_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseAux_11.extend_eq evalBd.continuous ⟨x, mem⟩, ← dist_eq_zero, distEq_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RMA.cPair (S.denseAux_11.extend _ p.1) (S.denseAux_11.extend _ p.2))
      (g := fun p => cPair p.1 p.2) (contGtMat.comp (cont.prodMap cont)) MetricCone.contGtMat
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (h.tendstoGtLim h')
  · have mean : Continuous (L2F.mom1 : L2F P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, L2F.distE12 P.v.totalRank_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.denseAux_11.extend (fun x => P.cls (r x)) x).mom1 = 0 := by
      refine continuousExtOnEq (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [L2F.negShift, zero, neg_zero, L2F.natAbsEqX]
end IndepH
end APF.Ultralimits
end
end

/- P.M97878 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 由mk_one推出Continuous。 -/
theorem continuousAux_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')).continuous
/-- 改写后证明差的上界。 -/
theorem subLeDist_10 (y y' : L2F 𝔏) {n} (hn : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o hn v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBd2 v.totalRank_eq_one y y') dist_nonneg)
/-- 由of_dist_le'推出Continuous。 -/
theorem continuousGt_16 {n} (hn : v.intE n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Pt.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeoPlace
namespace Ultralimits.IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.LimitDegree R.U u S.lam)
/-- 取该量为{n ∈ P.v.B | P.v.intE n = 0}。 -/
abbrev IntegralEqPrimesCarrier : Type := {n ∈ P.v.B | P.v.intE n = 0}
/-- 由n.2.1推出属于P.v.B。 -/
theorem integralEqMembership (g : ProjVarsAux) (n : IntegralEqPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.intE n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralEqEq g _).trans n.2.2⟩
/-- 给出MulAction的实例。 -/
instance : MulAction ProjVarsAux (IntegralEqPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralEqMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)
/-- 给出IsIsometricSMul的实例。 -/
instance : IsIsometricSMul ProjVarsAux (IntegralEqPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩
/-- 逐点定义haveIAux_3。 -/
def haveIAux_3 (ι : S.X → L2F P.𝔏) : S.LimitPlace :=
  haveI := P.v.integralEqEq_5.iccI
  { B := IntegralEqPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.intMem _, (P.v.intgIdL (ι x) (ι x)).2.1⟩
    limTop := fun x n => P.v.b (ι x) n.1 }
variable {P} {ι : S.X → L2F P.𝔏} (h : MetricSpaceMatrixSlData ι) (negShift : ∀ x, (ι x).negShift = ι x)
  (val : ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y)
include h negShift val in
/-- 用外延性验证haveIAux_3。 -/
theorem haveIAux_5 : (haveIAux_3 P ι).ColumnAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distEq_32).continuous
  have base : ((haveIAux_3 P ι).ν 0).1 = L2Pt.o := by
    change P.v.isUnitIffEval (ι 0) = L2Pt.o
    rw [h.aevalIff, P.v.intEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjVarsAux) (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGsGeo.actFil (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valStrictBd g).1 (T2SpaceCeilNatCast.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousAux_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousAux_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.intgIdL (ι x) (ι y)).1.trans_eq (by rw [negShift, negShift, h.distEq_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIAux_3 P ι).ν 0).1 = _
    rw [base, P.v.dist5, negShift, h.radius]
  · have := P.v.distZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralEqEq_5.haveIAux p q ht] at this
  · change P.v.b (ι x) ((haveIAux_3 P ι).ν 0).1 = 0
    rw [base, P.v.valEqZero16]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2F.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 (g • p).2.2).comp (cont.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.sumCongrEq c y g _ sl]
  · have := (P.v.intgIdL (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [negShift, negShift, h.distEq_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matEqDist (ι x) (ι z)).1
    rwa [negShift, negShift, h.cPair] at this
  · have := (P.v.matEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [negShift, h.radius, ← base] at this
include h val in
/-- 沿滤子验证haveIAux_3。 -/
theorem haveIAux_4 : LogBoundInlCondFilterRepData u (haveIAux_3 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.lamEq_17 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.lamEq_17 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.naturalAux_18 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.isUnitIffEval (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.lamEq_17 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.lamEq_17 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι ((APF.Ultralimits.MetricCone.box (x) (z)))) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamAux_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepH
end APF
end
end

/- P.M68204 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由线性关系推出所需的c存在。 -/
private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.logLeRk2 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.logLeRk2 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lamLePow_3, (UFTopUnif.FilterExp2.filterGtLog h.2.1).1.eventually_const_lt (half_lt_self pos),
    UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi diffExp hJA
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJA] at diffExp
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [valSr.u] at diffExp
  linarith
/-- 分情形证明所需的v存在。 -/
theorem existsValRingInf (u : ℕ → ℕ) : ∃ v : S.LimitPlace, (valSr.inf u).SrLam R → v.ColumnAxioms ∧ LogBoundInlCondFilterRepData u v := by
  by_cases h : (valSr.inf u).SrLam R
  · obtain ⟨P⟩ := S.d.lamAux_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, negShift, val⟩ := mvPolyEqAeval_6 P
    exact ⟨haveIAux_3 P ι, fun _ => ⟨haveIAux_5 hι negShift val, haveIAux_4 hι val⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

/- P.M96674 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfDistEqIsIsometricSMul
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
section SrcSrc
variable (u : ℕ → ℕ)
/-- 取filter2为dAt S.A (u i)。 -/
private abbrev filter2 (i : ℕ) : MetDep S.A := dAt S.A (u i)
variable {S u}
/-- 要求coordA恒等式。 -/
private def ArithRelativeFormCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolyAevalCond) : Prop := ∀ i ℓ, (q i).coordA ℓ = n i ℓ.1
/-- 整理多项式得S.logFactorization恒等式。 -/
private theorem ArithRelativeFormCarrier.logFactorizationEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q n) (h' : ArithRelativeFormCarrier q' n')
    (i : ℕ) : S.logFactorization u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsLtOne.lamEq_14, div_pow, PiLpEvalIffCarrier.distEqSm, logFactorization, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', sm112]
  ring
/-- 整理多项式得对数恒等式。 -/
private theorem ArithRelativeFormCarrier.tagsE {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, sm112]
  ring
/-- 由定义得algMap。 -/
private theorem indepCond_5 : ArithRelativeFormCarrier (S := S) (u := u) (fun _ => .algMap) fun _ _ => L2Pt.o := fun _ _ => rfl
/-- 改写后证明IntegralEqFilterCond。 -/
private theorem ArithRelativeFormCarrier.bddIntegralEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q.val n)
    (intE : ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) : S.IntegralEqFilterCond u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨intE, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorizationEqLam indepCond_5]
  exact pow_le_pow_left₀ (by positivity) hi 2
/-- 改写后证明所需的q存在。 -/
private theorem IntegralEqFilterCond.inlCondEq_3 {n : S.MvPolyAevalCond} (h : S.IntegralEqFilterCond u n) : ∃ q : sm22 S (S.filter2 u), ArithRelativeFormCarrier q.val n := by
  obtain ⟨intE, C, hC⟩ := h
  have coords : ArithRelativeFormCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => intE i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorizationEqLam indepCond_5] at hi
  exact Real.le_sqrt_of_sq_le hi
open Classical in
/-- 按条件分段定义subfieldFilter。 -/
private def subfieldFilter (n : S.MvPolyAevalCond) : sf3 S (S.filter2 u) :=
  if h : S.IntegralEqFilterCond u n then separationQuotientUltrafilter.mk h.inlCondEq_3.choose else separationQuotientUltrafilter.mk sm22.algMap
/-- 用外延性验证subfieldFilter恒等式。 -/
private theorem ArithRelativeFormCarrier.subfieldFilterEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArithRelativeFormCarrier q.val n) (hn : S.IntegralEqFilterCond u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlCondEq_3.choose_spec i ℓ).trans (h i ℓ).symm)
/-- 化简后证明所需的n存在。 -/
private theorem mvPEqSz (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolyAevalCond, ArithRelativeFormCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valEqZero7 (u i) then (q i).coordA ⟨ℓ, h⟩ else L2Pt.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralEqEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).intEqZero]
/-- 改写后证明subfieldLam。 -/
private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms) :
    SurjTendstoLogFactorizationRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
    obtain ⟨n, h, intE⟩ := mvPEqSz q.val
    exact ⟨n, h.bddIntegralEq intE, h.subfieldFilterEq (h.bddIntegralEq intE)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    obtain ⟨q', h'⟩ := hn'.inlCondEq_3
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorizationEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    have h' : ArithRelativeFormCarrier (q.actFil g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralEq fun i ℓ => (S.A.intE3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact subfieldEqEq g q
  inlCond_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArithRelativeFormCarrier (submAux_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bddIntegralEq fun i ℓ => ((S.A.pl ℓ).intgIdL _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterEq hn]
    exact (congrArg (subfieldAux_6 H) e).trans (subfieldEqSubm H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    rw [h.subfieldFilterEq hn]
    change Tendsto _ _ (𝓝 (lamAux_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsE (y i) i).symm
end SrcSrc
/-- 分情形证明所需的v存在。 -/
theorem existsValRingFin (u : ℕ → ℕ) :
    ∃ v : S.LimitPlace, ∃ pt : S.MvPolyAevalCond → v.B, (valSr.fin u).SrLam R → v.ColumnAxioms ∧ SurjTendstoLogFactorizationRepData u v pt := by
  by_cases h : (valSr.fin u).SrLam R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms := h.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end

/- P.M38207 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 定义surjIffVal的取值规则。 -/
def surjIffVal : valSr → S.LimitPlace
  | .fin u => (S.existsValRingFin u).choose
  | .inf u => (S.existsValRingInf u).choose
/-- 由S.existsValRingFin构造mvPEqEval。 -/
def mvPEqEval (u : ℕ → ℕ) : S.MvPolyAevalCond → (S.surjIffVal (.fin u)).B := (S.existsValRingFin u).choose_spec.choose
/-- 由choose_spec推出S.surjIffVal。 -/
theorem finAux_3 {u} (h : (valSr.fin u).SrLam R) : SurjTendstoLogFactorizationRepData u (S.surjIffVal (.fin u)) (S.mvPEqEval u) :=
  ((S.existsValRingFin u).choose_spec.choose_spec h).2
/-- 由choose_spec推出S.surjIffVal。 -/
theorem infAux_3 {u} (h : (valSr.inf u).SrLam R) : LogBoundInlCondFilterRepData u (S.surjIffVal (.inf u)) := ((S.existsValRingInf u).choose_spec h).2
/-- 验证S.surjIffVal。 -/
theorem bGt : ∀ {𝔭 : valSr}, 𝔭.SrLam R → (S.surjIffVal 𝔭).ColumnAxioms
  | .fin u, h => ((S.existsValRingFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValRingInf u).choose_spec h).1
/-- 取u₀为⌈Real.exp (R.J i)⌉₊。 -/
def u₀ (R : UFTopUnif) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
/-- 取对数定义infLog。 -/
def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjIffVal (.inf (u₀ R))).limTop y
  ((S.surjIffVal (.inf (u₀ R))).ν ((R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepH
end APF.Ultralimits
end
end

/- P.M96899 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 由1推出Tendsto。 -/
theorem valSr.SrLam.tendstoGtLog {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1
/-- 由h.1.mono推出对数为正。 -/
theorem valSr.SrLam.logPos_7 {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
/-- 验证S.lam的上界。 -/
theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_14 {𝔭 : valSr} (h : 𝔭.SrLam R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam_17 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp
variable {S}
/-- 由tendstoGtLam推出Tendsto。 -/
theorem RepresentsFn.tendstoGtLam_23 {x : S.X} {y} (h : S.RepresentsFn y x.1) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (radius x)) := (RepresentsFn.tendstoGtLam h).1
/-- 由tendstoGtDist推出Tendsto。 -/
theorem RepresentsFn.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := RepresentsFn.tendstoGtDist h h'
/-- 由hy推出所需的y存在。 -/
theorem inlCondEqSupportMonomial_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.RepresentsFn y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlCondEqSupportMonomial (a := c) (x := x) (lam5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this
/-- 由S.filterMemLam推出属于S.isBddGtFm。 -/
theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.truncate a x ∈ S.isBddGtFm (2 * a) := S.filterMemLam a x.1 x.2
namespace LimitPlace.ColumnAxioms
variable {v : S.LimitPlace} (h : v.ColumnAxioms)
include h
/-- 化简后证明v.limTop为零。 -/
theorem valueEqZero_242 (p : v.B) : v.limTop 0 p = 0 := by
  simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 0 p
/-- 由线性关系推出差的上界。 -/
theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limTop x p - v.limTop y q ≤ dist x y * dist p (v.ν 0) + radius y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [radius]
  linarith
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limTop (x a) (p a)) l (𝓝 (v.limTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (radius x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limTop x₀ p₀))
    (by simpa using up.const_add (v.limTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), radius] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]
/-- 由mk_one推出Continuous。 -/
theorem continuousAux_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous
/-- 由tendstoGtLam_9推出Tendsto。 -/
theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limTop (S.truncate a y) (v.ν (ξ • S.truncate a z))) atTop (𝓝 (v.limTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousAux_24.tendsto _).comp
    ((MetricCone.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end LimitPlace.ColumnAxioms
end IndepH
end APF.Ultralimits
end
end

/- P.M08528 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace IndepH
/-- 由mem_subtype推出属于valEqZero7。 -/
theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
/-- 用外延性验证valEqZero7恒等式。 -/
theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valEqZero7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm
/-- 改写后证明属于valEqZero7。 -/
theorem logEq_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]
/-- 由hp推出Squarefree。 -/
theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree
variable {R : UFTopUnif} (S : IndepH R)
/-- 逐点定义factorizationAux。 -/
abbrev factorizationAux (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolyAevalCond :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
/-- 改写后证明Tendsto。 -/
theorem tendstoFactorization {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {x z : S.X} {y y'} (hy : S.RepresentsFn y x.1)
    (hy' : S.RepresentsFn y' z.1) : Tendsto (S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finAux_3 h).inlCond_2 x y hy
  obtain ⟨b', e'⟩ := (S.finAux_3 h).inlCond_2 z y' hy'
  rw [e, e']
  exact (S.finAux_3 h).distEqPow _ _ b b'
/-- 改写后证明S.logFactorization恒等式。 -/
theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y') i =
      (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactorization]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationAux, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]
/-- 改写后证明S.logFactorization的上界。 -/
theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesAux_25 : Nat.Primes} (hP : P i = primesAux_25) (matrixInr : ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesAux_25).isUnitIffEval (y i)) ((S.A.pl primesAux_25).isUnitIffEval (y' i))) :
    S.logFactorization u (S.factorizationAux u y) (S.factorizationAux u y') i ≤ S.logFactorization P (S.factorizationAux P y) (S.factorizationAux P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesAux_25 := Real.log_pos (by exact_mod_cast primesAux_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesAux_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logEq_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)
/-- 沿滤子验证valSr.fin。 -/
theorem finGt_2 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i)) : (valSr.fin fun i => (ℓ i : ℕ)).SrLam R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)
/-- 分情形证明所需的P存在。 -/
theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ≤
        dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesAux_25 : Nat.Primes, 2 ≤ u i → primesAux_25 ∈ valEqZero7 (u i) ∧ ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesAux_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesAux_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesAux_25, h₀⟩ := (valEqZero7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesAux_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactorization h (S.inlCondRep x) (S.inlCondRep z))
    (S.tendstoFactorization (finGt_2 h mem) (S.inlCondRep x) (S.inlCondRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2
end IndepH
end APF.Ultralimits
end
end

/- P.M08401 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
/-- 由线性关系推出d.primesLog的上界。 -/
theorem ArakDeg.logBound_292 {A : AGG} (d : ArakDeg A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).intE (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y ρ) (hz : BinFm.IntStep z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D ((APF.RMA.box (y) (z))) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b ((APF.RMA.box (y) (z))) (n a ℓ)) := by
  classical
  have my := suppMonomialIff.2 hy
  have idealMvPolynomial := suppMonomialIff.2 hz
  have part := (d.summGtLog2 one_pos xEqZero sr8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.scalarBd3 one_pos xEqZero sr8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)
namespace Ultralimits
/-- 定义idealNeZero的取值规则。 -/
def valSr.idealNeZero : valSr → ℕ → Finset Nat.Primes
  | .fin u, i => IndepH.valEqZero7 (u i)
  | .inf _, _ => ∅
/-- 定义finInf_6的取值规则。 -/
def valSr.finInf_6 : valSr → ℝ
  | .fin _ => 1
  | .inf _ => 0
/-- 验证Disjoint。 -/
theorem valSr.LinearIndependentCond_2.filterDisjoint {R : UFTopUnif} : ∀ {𝔭 𝔮 : valSr}, 𝔭.LinearIndependentCond_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepH.primeFactorsIff_2.1 h₁) (IndepH.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 改写后证明所需的n存在。 -/
theorem tendstoGtLog_23 : ∀ {𝔭 : valSr}, 𝔭.SrLam R → ∀ p : (S.surjIffVal 𝔭).B, ∃ n : S.MvPolyAevalCond,
    (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.RepresentsFn y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjIffVal 𝔭).limTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finAux_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [valSr.finInf_6, one_mul]
    exact S.tendstoGtLam_14 h ((S.finAux_3 h).hTendstoGt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => L2Pt.o, fun _ ℓ => (S.A.pl ℓ).intEqZero, fun x y _ => by simp [valSr.idealNeZero, valSr.finInf_6]⟩
variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}
/-- 由多项式不等式推出该量非负。 -/
theorem eNonneg_3 (hy : S.RepresentsFn y x.1) (hy' : S.RepresentsFn y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendstoFilter
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lamBound_22] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (int i))
    (suppMonomialIff.2 (isIntIff i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
/-- 由线性关系推出乘积的上界。 -/
theorem depthLeE {𝔭 : valSr} (h : 𝔭.SrLam R) {u} (hu : 𝔭 = .inf u) (p : (S.surjIffVal 𝔭).B)
    (hy : S.RepresentsFn y x.1) (hy' : S.RepresentsFn y' z.1)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjIffVal 𝔭).limTop x p + (S.surjIffVal 𝔭).limTop z p - (S.surjIffVal 𝔭).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' heAux => ?_
  have ev := (S.tendstoGtLam_17 h hd he).eventually_lt_const heAux
  subst hu
  have col := (S.infAux_3 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, isIntIff i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩
/-- 分情形证明和式的上界。 -/
theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, valSr.finInf_6, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').LinearIndependentCond_2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real
variable {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (h : ∀ a, (𝔭 a).SrLam R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (p : ∀ a, (S.surjIffVal (𝔭 a)).B)
include h hd
/-- 由线性关系推出和式的上界。 -/
theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBddGtFm a₀) (hz : z ∈ S.isBddGtFm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)) ≤
      S.D x + S.D z - S.D ((APF.Ultralimits.MetricCone.box (x) (z))) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := inlCondEqSupportMonomial_2 hx hc
  obtain ⟨y', hy', ht', isIntIff⟩ := inlCondEqSupportMonomial_2 hz hc
  have hw : S.RepresentsFn (fun i => (APF.RMA.box (y i) (y' i))) ((APF.Ultralimits.MetricCone.box (x) (z))).1 := (hy.box hy').1
  choose n intE lim using fun a => S.tendstoGtLog_23 (h a) (p a)
  have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).filterDisjoint
  have hE := disjointSpan.mono fun i hi =>
    S.d.logBound_292 hi (fun a => n a i) (fun a => intE a i) (hy.1.fin i) (hy'.1.fin i) (int i) (isIntIff i)
  have he := ((((IntLog.tendstoBound_3 hy.1).1.add (IntLog.tendstoBound_3 hy'.1).1).sub (IntLog.tendstoBound_3 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sumLeFinInf hd _ (eNonneg_3 hy hy' (Nat.le_add_left _ _) int isIntIff hE he)
    fun a u ha => depthLeE (h a) ha (p a) hy hy' int isIntIff hE he
  linarith [S.csInfLeInlCondLe hw]
/-- 由线性关系推出和式的上界。 -/
theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a)) ≤
      S.D x + S.D z - S.D ((APF.Ultralimits.MetricCone.box (x) (z))) := by
  have box : Tendsto (fun A => (APF.Ultralimits.MetricCone.box (S.truncate A x) (S.truncate A z))) atTop (𝓝 ((APF.Ultralimits.MetricCone.box (x) (z)))) :=
    (MetricCone.contGt.tendsto (x, z)).comp (f := fun A => (S.truncate A x, S.truncate A z))
      ((S.tendstoGtAtTop_11 x).prodMk_nhds (S.tendstoGtAtTop_11 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 x) (tendsto_const_nhds (x := p a))).add
      ((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.bGt (h a)).tendstoGtLam_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuousAux _ r hr)] with A hA
  linarith [depthLeAdd_2 h hd p (mulMembership_8 A x) (mulMembership_8 A z), S.repLeastLe A x, S.repLeastLe A z]
end IndepH
end Ultralimits
end APF
end
end

/- P.M35792 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由线性关系推出和式的上界。 -/
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, (S.surjIffVal (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SrLam R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop z (p a)) ≤
      -S.D ((APF.Ultralimits.MetricCone.box (x) (z))) + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop ((APF.Ultralimits.MetricCone.box (x) (z))) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
/-- 由mem推出乘积的上界。 -/
theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν y) ≤ e) :
    dist ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))
/-- 整理多项式得Tendsto。 -/
private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring
/-- 由mono推出幂非负。 -/
private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)
/-- 沿滤子验证所需的f存在。 -/
private theorem tendstoBound_26 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) (hy' : S.RepresentsFn y' x'.1) (hw' : S.RepresentsFn w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (dist x x' * radius z + radius x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvP4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvAux.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvAux.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_2 _ _ _ _ _) hi
/-- 沿滤子验证所需的f存在。 -/
private theorem tendstoBound_29 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (radius x * radius z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvAux.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_4 _ _ _) hi
/-- 沿滤子验证Tendsto。 -/
private theorem tendstoGtMvPoly_4 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux hy hw
  refine tendstoTendstoGt R.U (C := (valSr.fin v).depth R * (radius x * radius z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le
/-- 化简后证明Tendsto。 -/
theorem tendstoGtMvPoly_2 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPoly v x z)) := by
  have lim := S.tendstoGtMvPoly_4 hvAux h h'
  have hTendstoGtSub := S.tendstoGtMvPoly_4 hvAux (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨f, hf, le⟩ := S.tendstoBound_26 hvAux h h' (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨g, hg, le'⟩ := S.tendstoBound_26 hvAux (S.inlCondRep x) (S.inlCondRep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hTendstoGtSub) hf le
  have low := le_of_tendsto_of_tendsto (hTendstoGtSub.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))
/-- 沿滤子验证S.tendstoGtMvPoly恒等式。 -/
private theorem valRingEq_32 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (y z : S.X) :
    S.tendstoGtMvPoly u y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finAux_3 hu).inlCond_2 z _ (S.inlCondRep z)
  rw [e]
  refine subEqZeroAbsNonposIffGt ((S.tendstoGtLam_14 hu ((S.finAux_3 hu).hTendstoGt y _ _ (S.inlCondRep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi
  rw [AGG.mvPEqSum2 (Int.natCast_ne_zero.2 h0) _ _ (valEqZero7 (u i)) fun ℓ hℓ =>
    primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [AGG.logInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
/-- 沿滤子验证S.tendstoGtMvPoly恒等式。 -/
theorem valRingEq_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valSr.fin u).SrLam R)
    (hd : (valSr.fin v').depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPoly v y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, opTgt, -⟩ := (S.inlCondRep z).smul (r : ℝ≥0)
  have lim := S.tendstoGtMvPoly_2 hu.2.1 (z := (r : ℝ≥0) • z) (S.inlCondRep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (opTgt i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hvAux.filterGtLog.1
  have err := (S.tendstoGtLog_30 depth (S.inlCondRep y).tendstoGtLam_23 (S.inlCondRep z).tendstoGtLam_23).add
    (S.tendstoGtLog_30 hu.tendstoGtLog (S.inlCondRep y).tendstoGtLam_23 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.valRingEq_32 hu]
  refine subEqZeroAbsNonposIffGt (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.lamNonneg_5, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (AGG.mvPolyLog_2 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
/-- 改写后证明S.tendstoGtMvPoly为零。 -/
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valSr.fin v).depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux (S.inlCondRep y) (S.inlCondRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
/-- 由lim推出差的上界。 -/
theorem subLeValRing (v) (y z y' z' : S.X) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z - S.tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * radius z + radius y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvAux (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep y') (S.inlCondRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y) (S.inlCondRep z)).sub
    (S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y') (S.inlCondRep z'))) lim le
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]
/-- 由线性关系推出valSr.inf等条件同时成立。 -/
theorem valRingEqOne : (valSr.inf (u₀ R)).SrLam R ∧ (valSr.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendstoFilter.eventually_ge_atTop 1
  have depth : (valSr.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendstoFilter (a := 1)).const_add 1
    refine UFTopUnif.limsupReal (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (logBound_481 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := logBound_481 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (logBound_481 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
  exact (logBound_481 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))
variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExp2 (coeffEqSupp c))
include hac hc
omit hc in
/-- 由one_le_div推出商的上界。 -/
private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
/-- 由线性关系推出Tendsto等条件同时成立。 -/
private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) := by
    refine UFTopUnif.tendstoFilter_2 (C := R.logLeRk2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩
/-- 由线性关系推出Tendsto。 -/
private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infAux_3 hu).logBd16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJA⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal) valRingEqOne.1
    (by rw [valRingEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valRingEqOne.2, one_mul] at lim
/-- 由S.bGt推出S.infLog恒等式。 -/
theorem valRingEq_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R) :
    S.infLog a c y z = (valSr.inf u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.bGt valRingEqOne.1).tendstoGtAtTop_24 _ y z)
    ((((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := inlCondEqSupportMonomial_2 (mulMembership_8 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, isIntIff⟩ := inlCondEqSupportMonomial_2 (mulMembership_8 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (isIntIff i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendstoGtLam_13 hac hc hu hξ hw hw' hρ) (S.tendstoGtLam_15 hac hc hw hw' hρ)
end IndepH
end APF.Ultralimits
end
end

/- P.M84051 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ} (hM : M.mass = 1)
/-- 由BinFm.toZeroMat推出乘积不等。 -/
private theorem pairwiseNeFin {a b : OnePoint K} (h : a ≠ b) :
    BinFm.toZeroMat a 0 0 * BinFm.toZeroMat b 0 1 ≠ BinFm.toZeroMat a 0 1 * BinFm.toZeroMat b 0 0 := by
  cases a <;> cases b <;> simp_all [BinFm.toZeroMat, eq_comm]
/-- 由BinFm.toZeroMat构造dAux。 -/
private def dAux {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : BinFm.Data M k where
  g v := BinFm.toZeroMat (N v)
  det v := by rw [BinFm.matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeFin (hN.ne h)
  z := z
  R := ρ
  int := hz
/-- 由定义得所需的D存在。 -/
theorem equivFinE {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : ∃ D : BinFm.Data M k, (∀ v, D.g v = BinFm.toZeroMat (N v)) ∧ D.z = z ∧ D.R = ρ :=
  ⟨dAux hN hz, fun _ => rfl, rfl, rfl⟩
/-- 由suppMonomialEq推出suppMonomialD3恒等式。 -/
private theorem dId3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : suppMonomialD3 hM N z s = (dAux hN hz).saturatedFil.fiber s :=
  suppMonomialEq hM (dAux hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
/-- 化简后证明D.saturatedFil.fiber为零。 -/
private theorem valueEqZero_123 (D : BinFm.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.saturatedFil.fiber s = 0 := by
  let D₀ : BinFm.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := BinFm.natAbs4 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [BinFm.valEqZero127 D₀ s hs, L2F.natAbsEqX] using drop
/-- 改写后证明距离的上界。 -/
theorem distBound_75 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) (hz' : ∀ v, ∃ ρ, BinFm.IntStep (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (suppMonomialD3 hM N z s) (suppMonomialD3 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RMA.radius (suppMonomialD3 hM N z s) ≤ ∑ v, RMA.radius (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [dId3 hM hN hz hs, dId3 hM hN hz' hs]
  refine ⟨BinFm.distBd11 (dAux hN hz) (dAux hN hz') rfl s hs, ?_⟩
  have := BinFm.distBd11 (dAux hN hz) (dAux hN fun _ => BinFm.IntStep.aevalIff) rfl s hs
  rwa [valueEqZero_123 (dAux hN fun _ => BinFm.IntStep.aevalIff) (fun _ => rfl) hs] at this
/-- 改写后证明RMA.radius恒等式。 -/
theorem dataEqHsEq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    RMA.radius (suppMonomialD3 hM N z s) = RMA.radius (suppMonomialD3 hM N z s') := by
  choose ρ hz using hz
  rw [dId3 hM hN hz hs, dId3 hM hN hz hs', ← sq_eq_sq₀ (valNN _) (valNN _),
    L2F.powEqInt, L2F.powEqInt, BinFm.SaturatedFil.stepHpEq _ hs hs']
/-- 由fin_cases推出Function.Injective。 -/
theorem injectiveOnePoint : Function.Injective (onePt2 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [onePt2]
/-- 化简后证明BinFm.IntStep。 -/
theorem supportMonomialMatrix (ρ : ℕ) (x : M.F) : BinFm.IntStep (mat12 ρ x) ρ := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [mat12, L2F.stepE, NNReal.coe_natCast, low, high, L2F.inlEqStep, sub_zero, div_one, Int.ceil_intCast]
open Classical in
/-- 用外延性验证Finset.univ.image恒等式。 -/
private theorem univEq_27 (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
/-- 由sqEqNonnegEq推出RMA.radius恒等式。 -/
theorem evalEqEq_10 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    RMA.radius (evalE7 p N z s) = RMA.radius (evalE7 p N z s') := ResGeo.sqEqNonnegEq p _ _ s s'
/-- 改写后证明该结论。 -/
theorem evalEqOnePoint (x y z : M.F) : let h := evalE7 p (onePt2 K) ![x, y, z] (0 : K)
    RMA.radius h ^ 2 ≤ RMA.cPair x h + RMA.cPair ((APF.RMA.box (y) (z))) h := by
  have inj := injectiveOnePoint (K := K)
  have main := powLeMat8 p hM (onePt2 K 0) (onePt2 K 1) (onePt2 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (onePt2 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [evalE7, univEq_27]
  exact main
omit hM in
/-- 改写后证明evalE7恒等式。 -/
theorem evalEqEq_7 (W : GsGeo K) (g : sgEquiv) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • evalE7 p N z s = evalE7 p N (fun v => g • z v) s := by
  classical
  refine (ResGeo.appRange p _ _ s (W.act.hom g) (W.rank_act g Unit)).symm.trans (ResGeo.rangeOnePtEq p _ _ _ s fun v hvAux => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvAux
  rw [hN.extend_apply, hN.extend_apply]
  rfl
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : GsGeo K) {Γ Δ : Type}
/-- 改写后证明幂恒等式。 -/
theorem labEqPow (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : RMA.radius (lab W l Z) ^ 2 = l ^ 2 * ResGeo.H Z := by
  rw [← ResGeo.radiusentropy (W := W) h, ← mul_pow, ← val3]
  rfl
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEqMul_26 (l l' : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : ResGeo.DetBy Z' Z) :
    RMA.cPair (lab W l Z) (lab W l' Z') = l * l' * ResGeo.H Z' := by
  rw [← ResGeo.coneDetermined (W := W) h h', ← mat9]
  rfl
/-- 由RMA.distE推出距离的上界。 -/
theorem distBd73 (l : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z') + √(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z)) :=
  (RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left (ResGeo.distadd h h') l.coe_nonneg)
/-- 由W.sgAbsEq推出lab恒等式。 -/
theorem labEqZ (g : sgEquiv) (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : g • lab W l Z = lab W l (moveVar g Z) :=
  (W.sgAbsEq g l _).trans (congrArg (l • ·) (ResGeo.locE g h))
/-- 用外延性验证lab恒等式。 -/
private theorem labEqGaussianReal (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) :
    (lab W l Z).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ResGeo.H Z) * z := by
  have law : (W.F (PathP.F (Setoid.ker Z))).rankMes = _ := ResGeo.rankgs h
  rw [lab, L2F.mul105, law, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), ResGeo.valNonneg20 Z]
/-- 由线性关系推出距离的上界。 -/
theorem distLePow_11 (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (mat12 ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * ResGeo.H Z) / ρ := by
  have tail := GaussianRealMgf.distBound_41 (labEqGaussianReal W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := L2F.distLeMul (θ := 0) one_pos (lab W l Z)
  have clip := (L2F.lipschitzGtLam (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), NNReal.coe_natCast] at tail
  rw [show APF.totalRank (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).truncate ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))
end APF.Ultralimits
end
end

/- P.M56830 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由Nat.Primes构造TorH。 -/
abbrev TorH := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
/-- 要求距离恒等式。 -/
def SuccH (w w' : S.TorH) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorH}
/-- 由tendstoGtLam_2推出Tendsto。 -/
private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsLtOne.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
/-- 由2推出R.filterPrimes恒等式。 -/
private theorem filterPrimesEq_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
/-- 由trans_isLittleO推出S.SuccH。 -/
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.SuccH w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
/-- 改写后证明Tendsto。 -/
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)
/-- 由congr_left推出S.SuccH。 -/
theorem SuccH.symm (h : S.SuccH w w') : S.SuccH w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
/-- 由tendstoGtDist_6推出S.SuccH。 -/
theorem SuccH.trans (h : S.SuccH w w') (h' : S.SuccH w' w'') : S.SuccH w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
/-- 由tendstoGtDist_6推出S.SuccH。 -/
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.SuccH w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
/-- 由定义得S.KillingSm。 -/
theorem resGt {y} (h : S.RepresentsFn y x.1) : S.KillingSm x fun p => S.A.reduceFil p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
/-- 化简后证明S.SuccH。 -/
private theorem KillingSm.resGt_4 {y} (h : S.KillingSm x w) (hy : S.RepresentsFn y x.1) : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsLtOne.fEqFilter S (dist_self x.1 ▸ RepresentsFn.tendstoGtDist hy hy')
  refine SuccH.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (AGG.distBd3 p.2).dist_le_mul (y p.1) (y' p.1)
/-- 由h.resGt_4推出S.SuccH。 -/
theorem KillingSm.opTgt (h : S.KillingSm x w) (h' : S.KillingSm x w') : S.SuccH w w' :=
  (h.resGt_4 (S.inlCondRep x)).symm.trans (h'.resGt_4 (S.inlCondRep x))
/-- 由h.imp推出S.KillingSm。 -/
theorem KillingSm.congr (h : S.KillingSm x w) (e : S.SuccH w w') : S.KillingSm x w' :=
  h.imp fun _ hy => ⟨hy.1, SuccH.trans hy.2 e⟩
/-- 由线性关系推出属于S.A.scalarIm。 -/
private theorem rangeLeDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFinGenerated y) (closeA : S.A.IsFinGenerated y') (hy : BinFm.IntStep y ρ)
    (hy' : BinFm.IntStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarIm P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellA := suppMonomialIff.2 hy
  have hHyEq_7 := suppMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeA cellA hHyEq_7
  have part := (S.d.summGtLog2 one_pos xEqZero closeA cellA hHyEq_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valNonneg4 (xEqZero.box closeA)]
/-- 清分母后证明S.A.scalarIm的上界。 -/
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFil p.2 ((APF.RMA.box (y p.1) (y' p.1)))) ((APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)))) ≤ 1 := by
  have top := R.hJA.mono_left R.hU
  have small := R.powBoundAux_58 (fun i P => S.A.scalarIm P (y i) (y' i))
    (.of_forall fun i P => AGG.scalarNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeA, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeDet xEqZero closeA hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ exists_ne_zero_ne_one
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact AGG.scalarNonneg _ _ _
    _ = 1 := by field_simp
/-- 由线性关系推出R.J的上界。 -/
private theorem filterAux_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJA.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi exists_ne_zero_ne_one one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right exists_ne_zero_ne_one pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
/-- 借助单调性证明S.d.D的上界。 -/
private theorem IntLog.exceptionalLeHt {y} (h : S.IntLog y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterAux_37 (TransIsLtOne.lamEqFilter S), filterAux_37 ((TransIsLtOne.lamEqFilter S).const_mul_left C),
    TransIsLtOne.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
/-- 由整数约束推出所需的ρ存在。 -/
private theorem IntLog.filterLePow {y y'} (h : S.IntLog y) (h' : S.IntLog y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterAux_37 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), h.exceptionalLeHt, h'.exceptionalLeHt] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩
/-- 由hy推出S.KillingSm。 -/
theorem KillingSm.box (h : S.KillingSm x w) (h' : S.KillingSm z w') : S.KillingSm ((APF.Ultralimits.MetricCone.box (x) (z))) fun p => (APF.RMA.box (w p) (w' p)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow hy.1 hy'.1
  refine ⟨_, (RepresentsFn.box hy hy').1, tendstoGtDist_6 ((filterPrimesEq_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBd _ _ _ _))
/-- 改写后证明S.KillingSm。 -/
theorem KillingSm.smul (h : S.KillingSm x w) (t : ℝ≥0) : S.KillingSm (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := RepresentsFn.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesEq_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (AGG.distBd3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, AGG.resE] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RMA.distE t _ _).le)
/-- 改写后证明S.KillingSm。 -/
theorem KillingSm.valStrictBd (h : S.KillingSm x w) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (RepresentsFn.valStrictBd hy g).1, e.congr_left fun p => ?_⟩
  rw [GsGeo.arLeftMat, AGG.res5]
  exact (((S.A.res p.2).isoAux2 (g p.1)).dist_eq _ _).symm
/-- 由resGt推出S.KillingSm。 -/
theorem polynomialEqEqZero : S.KillingSm 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffEqZeroDist.1 ((AGG.res3 p.2 0).trans valEqZero8)))
/-- 清分母后证明Tendsto。 -/
private theorem RepresentsFn.tendstoGtMatrix_30 {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) : Tendsto (fun p =>
    RMA.cPair (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (cPair x z)) := by
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow h.1 h'.1
  have low := (RepresentsFn.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (AGG.matBd4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsLtOne.oneBound_6 R)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (AGG.scalarNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
/-- 改写后证明Tendsto。 -/
private theorem RepresentsFn.tendstoGtRes_3 {y} (h : S.RepresentsFn y x.1) :
    Tendsto (fun p => RMA.radius (S.A.reduceFil p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (radius x)) :=
  ((RepresentsFn.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [AGG.res3]; rfl
/-- 整理多项式得Tendsto。 -/
private theorem RepresentsFn.tendstoGtDist_14 {y y'} (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricCone.powEqRk, MetricCone.powEqRk, ← MetricCone.distsub, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), intIoi]
  congr 1
  ring
/-- 由hy推出Tendsto。 -/
theorem KillingSm.tendstoGtDist (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (RepresentsFn.tendstoGtDist_14 hy hy')
/-- 由h.tendstoGtDist推出Tendsto。 -/
theorem KillingSm.tendstoGtLam (h : S.KillingSm x w) : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (radius x)) :=
  h.tendstoGtDist polynomialEqEqZero
/-- 整理多项式得Tendsto。 -/
theorem KillingSm.tendstoGtLim (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => RMA.cPair (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (cPair x z)) := by
  rw [MetricCone.lowE]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RMA.cPair]
  ring
/-- 化简后证明两项恒等式。 -/
theorem KillingSm.isomorphicA (h : S.KillingSm x w) (h' : S.KillingSm z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepH
end APF.Ultralimits
end
end

/- P.M94976 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由trans_isLittleO推出S.SuccH。 -/
theorem mat149 {w₁ w₂ v₁ v₂ : S.TorH} (h : S.SuccH w₁ w₂) (h' : S.SuccH v₁ v₂) :
    S.SuccH (fun p => (APF.RMA.box (w₁ p) (v₁ p))) fun p => (APF.RMA.box (w₂ p) (v₂ p)) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RMA.distBd _ _ _ _).trans (le_abs_self _)))) (h.add h')
/-- 整理多项式得S.SuccH。 -/
theorem rootFilterPrimesGt {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResGeo.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lam3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring
variable {E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
/-- 整理多项式得Tendsto。 -/
theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RMA.cPair (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lam3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]
/-- 由eventually推出S.lam的上界。 -/
theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)).mono fun _ h => one_pos.trans_le h
/-- 沿滤子验证所需的c存在。 -/
theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RMA.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBd (S := S)] with p hp pos
  rw [RMA.matEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
/-- 由线性关系推出所需的x存在。 -/
theorem filterE2 {y : ℕ → S.A.M.F} (adm : S.IntLog y) (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {a}
    (opTgt : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.RepresentsFn y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBd2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (opTgt.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← AGG.res3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lam3.and hE).and
    ((hc.and (opTgt.def (show 0 < ε / 3 by positivity))).and (lamStrictBd (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFil P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2F.dist58 (show (S.A.reduceFil P (y i)).rankMes = (y i).rankMes from L2F.stepIdEq _ _ _ _)] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
end

/- P.M42804 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA IsBigAsymptotics
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
set_option maxHeartbeats 600000 in
/-- 用归纳法证明S.SuccH。 -/
theorem bothLamGt [DecidableEq σ] {Z : σ → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lam3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2.1).trans (valEqZero87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (mat149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => single23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (single23 hp.1 hp.2.2 q t).symm))
/-- 由h.valStrictBd推出S.KillingSm。 -/
private theorem polynomialEqEqRes [DecidableEq σ] {Z : σ → smVarieties} {E} (hE : R.FilterPrimesPrimes Z E) {x : S.X} {a}
    (h : S.KillingSm x fun p => S.ζ p (E p) a) (g : ProjVarsAux) :
    S.KillingSm (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valStrictBd g).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))
/-- 由E₀推出所需的x存在。 -/
theorem singleGt_2 {Z : smVarieties} {z} (h : R.MesUnif Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z ∧
    ∀ E, R.FilterPrimesPrimes (fun _ : Unit => Z) E → S.KillingSm x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, opTgt⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterE2 adm hat.1 opTgt
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hL.1 h.1 (UFTopUnif.LocMeasureCond_2.monoNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlCondLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialEqEqRes hat ⟨y, rep, opTgt⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fEqIsBigO hg) hE _)
/-- 用归纳法证明所需的x存在。 -/
private theorem overEq [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {E} (hE : R.FilterPrimesPrimes Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logLeRk2 (z q.1)) ∧ S.KillingSm x fun p => S.ζ p (E p) a := by
  have both := S.lam3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialEqEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatAux⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨(APF.Ultralimits.MetricCone.box (x) (y)), (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatAux.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatAux⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatAux _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]
omit [Fintype σ] in
/-- 由choose_spec.1推出Loc。 -/
private theorem locAux_43 {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i
/-- 由hx推出S.KillingSm。 -/
theorem overEqUnfoldGt [DecidableEq σ] {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) {E} (hE : R.FilterPrimesPrimes Z E) (a) :
    S.KillingSm (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overEq (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimAux_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locAux_43 h, x, E, subsingletonElimAux_3 _ _ hE, hx⟩ good
/-- 由dite_eq_right推出S.K为零。 -/
private theorem aEqZero_7 {Z : σ → smVarieties} (hi : ¬ R.MeasureUniformOnCond_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UFTopUnif.FilterPrimesPrimes.primesIffFEq _ _ _ (_) _ _ hE l)
/-- 由定义得所需的c存在。 -/
theorem combEq_2 [DecidableEq σ] (Z : σ → smVarieties) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) :
    ∃ c : CombAddEqMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have both := S.lam3.and hE.1
  have red := S.overEqUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicA
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicA ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
/-- 由hE推出S.K恒等式。 -/
theorem locLamGt (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MesUnif (Z α) z)
    (hi : R.MeasureUniformOnCond_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  exact ((S.overEqUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicA (S.overEqUnfoldGt (fun β => h (e β)) (hE.comp e) _)
/-- 分情形证明S.K恒等式。 -/
theorem impSmulGt (Z : σ → smVarieties) (g : ProjVarsAux) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (g • Z α) z := fun α => (h α).imp fun z hz => UFTopUnif.LocMeasureCond_2.smul hz g
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.polynomialEqEqRes hE (S.overEqUnfoldGt h hE a) g).isomorphicA (S.overEqUnfoldGt h' (hE.smul (locAux_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locAux_43 h') (locAux_43 h) (UFTopUnif.zeroGtCongrGt (locAux_43 h) g))]
    have zero : S.filterAux_13 g 0 = 0 := by simpa only [RMA.zero_smul'] using S.filterEq_7 g 0 0
    exact Subtype.ext zero
/-- 分情形证明S.K恒等式。 -/
theorem impLocEq (Z Z' : σ → smVarieties) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (Z' α) z := fun α => (h α).imp fun z hz =>
    UFTopUnif.LocMeasureCond_2.monoValueNonneg_2 hz (fun _ => l α) (UFTopUnif.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.overEqUnfoldGt h hE a).isomorphicA (S.overEqUnfoldGt h' (hE.fEqIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locAux_43 h) (UFTopUnif.monoValueNonneg_3 (locAux_43 h) l e).symm)]
/-- 分情形证明和式恒等式。 -/
theorem updateEq_2 [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) (a) (hNeA : α ≠ γ)
    (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) (hβ : R.FilterExp2 β) (bothAux_3 : R.FilterExp2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have h' : ∀ δ, ∃ z, R.MesUnif (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overEqUnfoldGt h' (hE.mvPDvdEval hNeA hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicA (S.overEqUnfoldGt h hE a)
  filter_upwards [S.lam3, hE.1, IdxDiscrete.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPDvdEval _ a α γ _ _ hNeA unit hu hl
/-- 改写后证明S.D的上界。 -/
theorem mulBoundAux_50 (Z : smVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MesUnif Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logLeRk2 z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow h.1 (UFTopUnif.LocMeasureCond_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overEq (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overEqUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicA red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepH
end APF.Ultralimits
end
end
