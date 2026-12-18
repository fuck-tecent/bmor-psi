import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison
import Conjectures.Goldbach.AlreadFieldsGeneral.RingOfIntegersGenerators11
import Conjectures.Goldbach.AlreadFieldsGeneral.UnipotentAveraging

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M36651 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
open UFTopUnif
variable {R : UFTopUnif}
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_16 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLog_18 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendstoGtLog_16 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [IdxDiscrete.valuePos_18] with i hJA
  field_simp
variable {A B : smVarieties} {x y : ℕ → ℝ}
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
end

/- P.M46990 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section PlaceSumEqCond
variable {K : Type} [Field K] {M : FMS.{0} K} {k : ℕ}
/-- 由OnePoint构造onePt2。 -/
def onePt2 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
/-- 由x.discretize构造mat12。 -/
def mat12 (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate ρ
end PlaceSumEqCond
variable {p : ℕ} [Fact p.Prime] [NeZero p]
end APF.Ultralimits
end
end

/- P.M63347 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section srAux7
variable {A : AGG} (d : ArakDeg A) (R : UFTopUnif) (lam : ℕ → ℕ)
/-- 汇集fin、range等数据。 -/
structure IntLog (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.IsFinGenerated (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, BinFm.IntStep (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
/-- 逐点定义filterAux_6。 -/
abbrev filterAux_6 (A : AGG) := separationQuotientUltrafilter R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
/-- 要求IntLog等条件同时成立。 -/
def RepresentsFn (y : ℕ → A.M.F) (x : filterAux_6 R lam A) : Prop := IntLog d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
/-- 由RepresentsFn构造lam5。 -/
def lam5 (a : ℝ≥0) : Set (filterAux_6 R lam A) :=
  {x | ∃ y, RepresentsFn d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * lam i⌉₊}
/-- 由RepresentsFn构造lamA。 -/
def lamA : Set (filterAux_6 R lam A) := {x | ∃ y, RepresentsFn d R lam y x} ∩ closure (⋃ a, lam5 d R lam a)
/-- 逐点定义sInfInlCond。 -/
noncomputable def sInfInlCond (x : filterAux_6 R lam A) : ℝ :=
  sInf {r | ∃ y, RepresentsFn d R lam y x ∧ r = ultralimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
/-- 要求所需的y存在。 -/
def InlCondLamCond (x : filterAux_6 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, RepresentsFn d R lam y x ∧ (fun p => dist (A.reduceFil p.2 (y p.1)) (w p)) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end srAux7
/-- 汇集A、d等数据。 -/
structure IndepH (R : UFTopUnif) where
  A : AGG
  d : ArakDeg A
  c₀ : ℝ
  hA : d.NumMap c₀
  lam : ℕ → ℕ
  tendstoGtLam_2 : Tendsto lam atTop atTop
  powBd15 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lamLeExp : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  hValuePos_7 : 0 < κ
  mvPolynomialIff : ℕ → ℝ
  naturalAux_20 : ℕ → ℝ
  hTendstoGtLam : Tendsto (fun i => mvPolynomialIff i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  hTendstoGtLam_2 : Tendsto (fun i => naturalAux_20 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (A.res p.2) R.n
  lam3 : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (lam p.1)
  rangeAux_3 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.FilterLogCond z → ∀ j : Fin R.n, ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R lam y ∧
    ultralimit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧ R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end APF.Ultralimits
end
end

/- P.M91281 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
/-- 化简后证明cardEqT恒等式。 -/
theorem ofApplyEqRange (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    cardEqT σ n κ x y = cardEqT σ n 1 x y * κ := by
  simp only [cardEqT]
  split_ifs <;> simp
/-- 由1推出LocU。 -/
theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : Unit → MSS → Γ} (h : LocU fun ω α => E α ω) : LocU (E ()) :=
  (ResGeo.iffIndep.1 h).1 ()
/-- 由线性关系推出距离的上界。 -/
theorem distBound_109 {L : Type*} [CRL L] (x y : L2F L) (A : ℝ≥0) :
    dist x (x.truncate A) ≤ 2 * dist x y + dist y (y.truncate A) := by
  have short := (L2F.lipschitzGtLam A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.truncate A) (x.truncate A)]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
  (hE : LocU fun ω α => E α ω)
include h hE
/-- 改写后证明两项为零。 -/
theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, RMA.zero_smul']
/-- 由多项式不等式推出距离的上界。 -/
theorem distLePow_20 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : RMA.radius (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have hPowLePowLeftEq_3 := pow_le_pow_left₀ (RMA.valNN _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith
end APF.Ultralimits.IsBigAsymptotics
end

/- P.M11041 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 由tendstoGtLam_2推出S.lam的上界。 -/
theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendstoGtLam_2 S).eventually_ge_atTop 1
/-- 由R.hJA.mono_left推出R.J至少为一。 -/
theorem oneBound_6 (R : UFTopUnif) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.hJA.mono_left R.hU).eventually_ge_atTop 1
/-- 沿滤子验证幂为正。 -/
theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h h'
  positivity
/-- 由lamBound_3推出R.U恒等式。 -/
theorem fEqFilter (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((lamBound_3 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLam_5 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendstoGtLam_2 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 沿滤子验证幂恒等式。 -/
theorem filterEq_5 (R : UFTopUnif) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [oneBound_6 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))
/-- 沿滤子验证S.lam恒等式。 -/
theorem lamEqFilter : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans (le_abs_self _))
/-- 由线性关系推出和式恒等式。 -/
theorem addEqFilter (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (filterEq_5 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)
/-- 由线性关系推出幂恒等式。 -/
theorem powEqFilter (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.hJA.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [oneBound_6 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)
/-- 沿滤子验证所需的C存在。 -/
theorem filterLeC_2 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, lamPos S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]
/-- 改写后证明乘积恒等式。 -/
theorem lamEq_14 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
end APF.Ultralimits.TransIsLtOne
end
end

/- P.M85574 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA TransIsLtOne
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由filterAux_6构造filterAux_6。 -/
abbrev filterAux_6 := APF.Ultralimits.filterAux_6 R S.lam S.A
/-- 由IntLog构造IntLog。 -/
abbrev IntLog := APF.Ultralimits.IntLog S.d R S.lam
/-- 由RepresentsFn构造RepresentsFn。 -/
abbrev RepresentsFn := APF.Ultralimits.RepresentsFn S.d R S.lam
/-- 由APF.Ultralimits.lam5构造lam5。 -/
abbrev lam5 := APF.Ultralimits.lam5 S.d R S.lam
/-- 由APF.Ultralimits.lamA构造lamA。 -/
abbrev lamA := APF.Ultralimits.lamA S.d R S.lam
/-- 由sInfInlCond构造sInfInlCond。 -/
abbrev sInfInlCond := APF.Ultralimits.sInfInlCond S.d R S.lam
/-- 逐点定义ht。 -/
def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)
/-- 由isoAux2推出LipschitzWith。 -/
theorem lipschitzWithGt (g : ProjVarsAux) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toGsGeo.isoAux2 (g i)).lipschitzWith
/-- 改写后证明所需的C存在。 -/
theorem exFilter (g : ProjVarsAux) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [GsGeo.arLeftMat, GsGeo.exFilter, dist_self, mul_zero]⟩
/-- 逐点定义filterAux_13。 -/
def filterAux_13 (g : ProjVarsAux) : S.filterAux_6 → S.filterAux_6 := (separationQuotientUltrafilter.injEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.exFilter g)).choose
/-- 由of_dist_le_mul推出LipschitzWith。 -/
theorem lipschitzGtLam (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).negShift :=
  .of_dist_le_mul fun y z => (L2F.distBd2 (matE7 S.A) _ _).trans ((L2F.lipschitzGtLam _).dist_le_mul y z)
/-- 改写后证明所需的C存在。 -/
theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).negShift) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42, dist_self, mul_zero]⟩
/-- 逐点定义filterAux_12。 -/
def filterAux_12 (a : ℝ≥0) : S.filterAux_6 → S.filterAux_6 :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i y => (y.truncate (a * S.lam i)).negShift) 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose
/-- 逐点定义sm22。 -/
private abbrev sm22 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
/-- 由injEqIsPushout推出LipschitzWith。 -/
private theorem lipschitzWithFilter (g : ProjVarsAux) : LipschitzWith 1 (S.filterAux_13 g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.1
/-- 逐点定义map。 -/
private def sm22.map {S : IndepH R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBd : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.sm22) : S.sm22 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBd i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
/-- 逐点定义valStrictBd。 -/
private def sm22.valStrictBd {S : IndepH R} (g : ProjVarsAux) : S.sm22 → S.sm22 :=
  sm22.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGsGeo.exFilter (g i)
/-- 逐点定义inlLeDist。 -/
private def sm22.inlLeDist {S : IndepH R} (a : ℝ≥0) : S.sm22 → S.sm22 :=
  sm22.map (fun i y => (y.truncate (a * S.lam i)).negShift) (S.lipschitzGtLam a) fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42]
/-- 由定义得S.filterAux_13恒等式。 -/
private theorem filterEq_29 (g : ProjVarsAux) (p : S.sm22) : S.filterAux_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.2 p _ fun _ => rfl
/-- 由定义得S.filterAux_12恒等式。 -/
private theorem filterEq_20 (a : ℝ≥0) (p : S.sm22) : S.filterAux_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlLeDist a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.filterAux_6} {y y' : ℕ → S.A.M.F}
/-- 由tendstoGtDist推出Tendsto。 -/
private theorem sm22.tendstoGtDist (p q : S.sm22) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
/-- 沿滤子验证S.RepresentsFn。 -/
private theorem sm22.rep (p : S.sm22) (h : S.IntLog y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.RepresentsFn y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkCore.2 (e.congr fun i => (lamEq_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [lamEq_14] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁
/-- 化简后证明y'恒等式。 -/
private theorem filterEq_32 (h : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (fEqFilter S e))
/-- 由tendstoGtLam_5推出Tendsto。 -/
private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendstoGtLam_5 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)
/-- 由IsBigO.trans推出S.d.D恒等式。 -/
private theorem IntLog.filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)
/-- 由定义得Tendsto。 -/
theorem RepresentsFn.tendstoGtDist (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact sm22.tendstoGtDist ⟨y, b⟩ ⟨y', b'⟩
/-- 改写后证明Tendsto。 -/
theorem RepresentsFn.tendstoGtLim (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z) :
    Tendsto (fun i => RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientUltrafilter.tendstoGtLim ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
/-- 改写后证明Tendsto等条件同时成立。 -/
theorem RepresentsFn.tendstoGtLam (h : S.RepresentsFn y x) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => RMA.radius (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist7 (matE7 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have fueterPolyaConjectureStatement : Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (separationQuotientUltrafilter.tendstoGtLam ⟨y, b⟩).congr fun i => lamEq_14 S i _
  refine ⟨fueterPolyaConjectureStatement, fueterPolyaConjectureStatement.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
/-- 由hC推出Tendsto等条件同时成立。 -/
theorem IntLog.tendstoBound_3 (h : S.IntLog y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have lim := tendstoTendstoGt R.U hC
  exact ⟨lim, ge_of_tendsto lim ((lamPos S).mono fun i hi => div_nonneg (S.d.valNonneg4 (h.fin i)) hi.le)⟩
/-- 由线性关系推出所需的x存在。 -/
theorem IntLog.idealBd2 (h : S.IntLog y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RMA.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.RepresentsFn y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi h₁
  rwa [lamEq_14, div_le_iff₀ (by linarith)]
/-- 由定义得S.RepresentsFn。 -/
theorem RepresentsFn.rootFilter (h : S.RepresentsFn y x) (h' : S.IntLog y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.RepresentsFn y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact sm22.rep ⟨y, b⟩ h' e
/-- 化简后证明所需的y'存在。 -/
theorem supportMonomialEq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IntLog y' ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩]
  have statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_eq_proof_type⟩
/-- 化简后证明S.ht的上界。 -/
private theorem IntLog.heightLogHeight (h : S.IntLog y) (h' : S.IntLog y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendstoBound_3.1 (h.tendstoBound_3.1.const_mul t) ((lamPos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)
/-- 化简后证明S.RepresentsFn。 -/
theorem repEqZero_2 : S.RepresentsFn (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => .aevalIff, filterEq_5 R _⟩,
    by simpa only [L2F.valEqZero6] using isLittleO_zero _ _,
    by simpa only [S.d.depEqOne] using isBigO_zero _ _⟩, _, separationQuotientUltrafilter.const2⟩
/-- 由整数约束推出S.IntLog等条件同时成立。 -/
private theorem IntLog.box (h : S.IntLog y) (h' : S.IntLog y') :
    S.IntLog (fun i => (APF.RMA.box (y i) (y' i))) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hLamBd4).add (filterEq_5 R _)
  have powLeAdd := (powEqFilter S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D ((APF.RMA.box (y i) (y' i))) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    logBd70 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((lab i).lam2 (by omega))
      ((lab' i).lam2 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.IntLog fun i => (APF.RMA.box (y i) (y' i)) := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (lab i).castBox (lab' i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hLamBd4
    · simpa only [L2F.addE] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add powLeAdd.isBigO)
      exact (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendstoBound_3.1.add h'.tendstoBound_3.1).add powLeAdd.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendstoBound_3.1 lim ((lamPos S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
/-- 逐点验证S.RepresentsFn等条件同时成立。 -/
theorem RepresentsFn.box (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z) :
    S.RepresentsFn (fun i => (APF.RMA.box (y i) (y' i))) ((APF.RMA.box (x) (z))) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hMulVecLinEq, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, b⟩ : S.sm22) ⟨y', b'⟩
  obtain rfl : w = fun i => (APF.RMA.box (y i) (y' i)) := funext e
  exact ⟨⟨(IntLog.box adm hMulVecLinEq).1, hw, sum⟩, (IntLog.box adm hMulVecLinEq).2⟩
/-- 化简后证明所需的y'存在。 -/
theorem RepresentsFn.smul (h : S.RepresentsFn y x) (t : ℝ≥0) : ∃ y', S.RepresentsFn y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, BinFm.IntStep (y i) ρ → BinFm.IntStep (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD opTgt lab using fun i => exAlgRange S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' :=
    ⟨fin, ⟨_, fun i => lab i _ (hy i), addEqFilter (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      filterEq_32 (by simpa only [L2F.mul2] using adm.mean.const_mul_left t) e, IntLog.filterEq_10 adm fin hD⟩
  exact ⟨y', sm22.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, b⟩) hMulVecLinEq e, IntLog.heightLogHeight adm hMulVecLinEq hD, opTgt, lab⟩
/-- 化简后证明S.RepresentsFn等条件同时成立。 -/
theorem RepresentsFn.valStrictBd (h : S.RepresentsFn y x) (g : ProjVarsAux) :
    S.RepresentsFn (fun i => g i • y i) (S.filterAux_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.actAbsEq (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).valStrictBd _, ⟨ρ, fun i => mapTopBot (hy i) _, hρ⟩, ?_, ?_⟩, _, S.filterEq_29 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [GsGeo.arLeftMat, GsGeo.sgMatEq] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
set_option maxHeartbeats 800000 in
/-- 改写后证明所需的y'存在。 -/
theorem RepresentsFn.truncate (h : S.RepresentsFn y x) (a : ℝ≥0) : ∃ y', S.RepresentsFn y' (S.filterAux_12 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate (a * S.lam i)).negShift) ≤ 3) ∧
    ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD opTgt lab using fun i => distBd29 S.d (adm.fin i) (hy i) (a * S.lam i)
  have lab' : ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using lab i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).truncate (a * S.lam i)).negShift (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' :=
    ⟨fin, ⟨_, lab', addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0⟩,
      filterEq_32 (by simpa only [L2F.valEqZero13 (matE7 S.A)] using isLittleO_zero _ _) e,
      IntLog.filterEq_10 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ IntLog.heightLogHeight adm hMulVecLinEq hD', fun i => (opTgt i).trans (by norm_num), lab'⟩
  rw [S.filterEq_20 a ⟨y, b⟩]
  exact sm22.rep _ hMulVecLinEq e
/-- 由h.imp推出属于S.lamA。 -/
theorem lam5.powDvdIdeal {a} (h : x ∈ S.lam5 a) : x ∈ S.lamA :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
/-- 借助单调性证明属于S.lam5。 -/
theorem lam5.mono {a a'} (h : x ∈ S.lam5 a) (ha : a ≤ a') : x ∈ S.lam5 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.lam2 (Nat.ceil_mono (by gcongr))⟩
/-- 由线性关系推出属于S.lam5。 -/
theorem lam5.smul {a} (h : x ∈ S.lam5 a) (t : ℝ≥0) : t • x ∈ S.lam5 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, -, -, lab⟩ := RepresentsFn.smul rep t
  obtain ⟨ρ, hy', -⟩ := coeffEqAeval.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendstoGtDist_6 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := distLeSub (matE7 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [lamE2 (lab i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (coeffEqAeval.1.fin i).inlLeDist (n i)
  have lab' := fun i => lowCeilLe (hy' i) (n i)
  refine ⟨fun i => (y' i).truncate (n i), coeffEqAeval.rootFilter ⟨fin, ⟨n, lab', ?_⟩, filterEq_32 coeffEqAeval.1.mean e, ?_⟩ e,
    .of_forall lab'⟩
  · exact addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0
  · exact IntLog.filterEq_10 coeffEqAeval.1 fin fun i => (S.d.negLeNegMonoLe (coeffEqAeval.1.fin i) _).trans_eq (one_mul _).symm
/-- 由线性关系推出属于S.lam5。 -/
private theorem lam5.box {a a'} (h : x ∈ S.lam5 a) (h' : z ∈ S.lam5 a') : (APF.RMA.box (x) (z)) ∈ S.lam5 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, hy'⟩ := h'
  refine ⟨_, (RepresentsFn.box rep coeffEqAeval).1, ?_⟩
  filter_upwards [hy, hy', lamBound_3 S] with i hi hi' h₁
  refine (hi.castBox hi').lam2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
/-- 由rep推出属于S.lam5。 -/
private theorem lam5.valStrictBd {a} (h : x ∈ S.lam5 a) (g : ProjVarsAux) : S.filterAux_13 g x ∈ S.lam5 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (RepresentsFn.valStrictBd rep g).1, hy.mono fun i hi => mapTopBot hi (g i)⟩
/-- 由y'推出属于S.lam5。 -/
private theorem RepresentsFn.filterMemLam (h : S.RepresentsFn y x) (a : ℝ≥0) : S.filterAux_12 a x ∈ S.lam5 (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.truncate a
  exact ⟨y', rep, .of_forall lab⟩
set_option maxHeartbeats 800000 in
/-- 由线性关系推出属于S.lamA。 -/
theorem RepresentsFn.powDvdIdeal (h : S.RepresentsFn y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.lamA := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.filterAux_12 a x, Set.mem_iUnion.2 ⟨_, h.filterMemLam a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendstoGtLam.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.filterEq_20 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (sm22.tendstoGtDist _ _) bound ?_
  filter_upwards [ha, lamBound_3 S] with i hi h₁
  have triA := dist_triangle (y i) (y i).negShift ((y i).truncate (a * S.lam i)).negShift
  have short := L2F.distBd2 (matE7 S.A) (y i) ((y i).truncate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triA.trans (by linarith)) (Nat.cast_nonneg _)
/-- 由hy推出属于S.lamA。 -/
private theorem coeffMapToIntAlgHom {f : S.filterAux_6 → S.filterAux_6} (hf : Continuous f) (rep : ∀ y x, S.RepresentsFn y x → ∃ y', S.RepresentsFn y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lam5 a, ∃ a', f x ∈ S.lam5 a') : ∀ x ∈ S.lamA, f x ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
/-- 由powDvdIdeal推出属于S.lamA。 -/
theorem filterMemLam_2 : (0 : S.filterAux_6) ∈ S.lamA :=
  lam5.powDvdIdeal (a := 0) ⟨_, repEqZero_2, .of_forall fun _ => BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩
/-- 由of_dist_le_mul推出属于S.lamA。 -/
theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamA, t • x ∈ S.lamA :=
  coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x z => (RMA.distE t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, lam5.smul h t⟩
/-- 由hy推出属于S.lamA。 -/
theorem lamGtRange : ∀ x ∈ S.lamA, ∀ z ∈ S.lamA, (APF.RMA.box (x) (z)) ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (RepresentsFn.box hy hy').1⟩, map_mem_closure₂ contGt hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, lam5.box ha ha'⟩
/-- 由continuous推出属于S.lamA。 -/
theorem filterMemLam_3 (g : ProjVarsAux) : ∀ x ∈ S.lamA, S.filterAux_13 g x ∈ S.lamA :=
  coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (h.valStrictBd g).1⟩) fun a _ h => ⟨a, lam5.valStrictBd h g⟩
/-- 由hy推出属于S.lam5。 -/
theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamA, S.filterAux_12 a x ∈ S.lam5 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => RepresentsFn.filterMemLam hy a
/-- 由定义得S.filterAux_13恒等式。 -/
theorem filterEqX (x : S.filterAux_6) : S.filterAux_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  exact (S.filterEq_29 1 p).trans (separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => one_smul _ (p.val i)))
/-- 改写后证明乘积恒等式。 -/
theorem filterEq_13 (g h : ProjVarsAux) (x : S.filterAux_6) : S.filterAux_13 (g * h) x = S.filterAux_13 g (S.filterAux_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [S.filterEq_29, S.filterEq_29, S.filterEq_29]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
/-- 改写后证明S.filterAux_13恒等式。 -/
theorem filterEq_18 (g : ProjVarsAux) (x z : S.filterAux_6) : S.filterAux_13 g ((APF.RMA.box (x) (z))) = (APF.RMA.box (S.filterAux_13 g x) (S.filterAux_13 g z)) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨w, hw, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientUltrafilter.existsDistBoundBox (sm22.valStrictBd g p) (sm22.valStrictBd g q)
  rw [sum, S.filterEq_29, S.filterEq_29, S.filterEq_29, sum']
  refine separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toGsGeo.sgAbsEq2 (g i) _ _)
/-- 改写后证明S.filterAux_13恒等式。 -/
theorem filterEq_7 (g : ProjVarsAux) (t : ℝ≥0) (x : S.filterAux_6) : S.filterAux_13 g (t • x) = t • S.filterAux_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [separationQuotientUltrafilter.subfieldEqEq, S.filterEq_29, S.filterEq_29, separationQuotientUltrafilter.subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => S.A.toGsGeo.sgAbsEq (g i) t (p.val i))
/-- 改写后证明RMA.cPair恒等式。 -/
theorem matrixEq_389 (g : ProjVarsAux) (x z : S.filterAux_6) : RMA.cPair (S.filterAux_13 g x) (S.filterAux_13 g z) = RMA.cPair x z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  rw [S.filterEq_29, S.filterEq_29]
  refine tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtLim _ _) ((separationQuotientUltrafilter.tendstoGtLim p q).congr fun i => ?_)
  exact congrArg _ (S.A.toGsGeo.mat34 (g i) (p.val i) (q.val i)).symm
end IndepH
end APF.Ultralimits
end
end

/- P.M95573 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 取X为S.lamA。 -/
def X : Type := S.lamA
/-- 给出MetricCone的实例。 -/
instance : MetricCone S.X := MetricCone.toMetricSpaceSubtype S.lamA S.filterMemLam_2 S.lamMembership_2 S.lamGtRange
/-- 给出MulAction的实例。 -/
instance : MulAction ProjVarsAux S.X where
  smul g x := ⟨S.filterAux_13 g x.1, S.filterMemLam_3 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.filterEqX x.1)
  mul_smul g h x := Subtype.ext (S.filterEq_13 g h x.1)
/-- 取D为S.sInfInlCond x.1。 -/
def D (x : S.X) : ℝ := S.sInfInlCond x.1
/-- 取isBddGtFm为{x | x.1 ∈ S.lam5 a}。 -/
def isBddGtFm (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.lam5 a}
/-- 组合各分量定义truncate。 -/
def truncate (a : ℝ≥0) (x : S.X) : S.X := ⟨S.filterAux_12 a x.1, lam5.powDvdIdeal (S.filterMemLam a x.1 x.2)⟩
/-- 取rep为x.2.1.choose。 -/
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
/-- 由choose_spec推出S.RepresentsFn。 -/
theorem inlCondRep (x : S.X) : S.RepresentsFn (S.rep x) x.1 := x.2.1.choose_spec
/-- 要求InlCondLamCond。 -/
def KillingSm (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := InlCondLamCond S.d R S.lam x.1 w
open Classical in
/-- 按条件分段定义K。 -/
def K {σ : Type} [Fintype σ] (Z : σ → smVarieties) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.FilterPrimesPrimes Z E ∧ S.KillingSm x fun p => S.ζ p (E p) a then h.2.choose else 0
/-- 由suppMonomialD3构造triA。 -/
def triA (x y z : S.A.M.F) : S.A.M.F := suppMonomialD3 S.A.mass (onePt2 ℚ) ![x, y, z] (0, 1)
/-- 逐点定义SSCore。 -/
def SSCore (x y z : S.X) : ℝ := ultralimit R.U fun i => RMA.radius (S.triA (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
/-- 逐点定义tendstoGtMvPoly。 -/
def tendstoGtMvPoly (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultralimit R.U fun i => S.A.mvP4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)
/-- 汇集B、ν等数据。 -/
structure LimitPlace : Type 1 where
  B : Type
  [mBCore : MetricSpace B]
  [cBCore : CAT0 B]
  [botGt : MulAction ProjVarsAux B]
  [iMemRules : IsIsometricSMul ProjVarsAux B]
  ν : S.X → B
  limTop : S.X → B → ℝ
/-- 给出MetricSpace的实例。 -/
instance {S : IndepH R} (T : S.LimitPlace) : MetricSpace T.B := T.mBCore
/-- 给出CAT0的实例。 -/
instance {S : IndepH R} (T : S.LimitPlace) : CAT0 T.B := T.cBCore
/-- 给出MulAction的实例。 -/
instance {S : IndepH R} (T : S.LimitPlace) : MulAction ProjVarsAux T.B := T.botGt
/-- 给出IsIsometricSMul的实例。 -/
instance {S : IndepH R} (T : S.LimitPlace) : IsIsometricSMul ProjVarsAux T.B := T.iMemRules
variable {S}
/-- 汇集hDistBound、hDistEq_3等数据。 -/
structure LimitPlace.ColumnAxioms (v : S.LimitPlace) : Prop where
  subgroupEquiv_5 : ∀ (g : ProjVarsAux) x, v.ν (g • x) = g • v.ν x
  hDistBound : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  hDistEq_3 : ∀ x, dist (v.ν x) (v.ν 0) = radius x
  distZero : ∀ x, CAT0.IsGeodesicallyConcave (v.limTop x)
  valueEqZero_54 : ∀ x, v.limTop x (v.ν 0) = 0
  natAbsEqMul : ∀ (t : ℝ≥0) x p, v.limTop (t • x) p = t * v.limTop x p
  subgroupEquiv_6 : ∀ (g : ProjVarsAux) x p, v.limTop (g • x) (g • p) = v.limTop x p
  subLeDist_3 : ∀ x y p q, (v.limTop x p - v.limTop y p) - (v.limTop x q - v.limTop y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ x z, cPair x z ≤ v.limTop x (v.ν z)
  hDistBound_4 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + radius x ^ 2 - 2 * v.limTop x p
variable (S)
/-- 取MvPolyAevalCond为ℕ → ∀ ℓ, S.A.X ℓ。 -/
abbrev MvPolyAevalCond := ℕ → ∀ ℓ, S.A.X ℓ
/-- 以求和定义logFactorization。 -/
def logFactorization (u : ℕ → ℕ) (n n' : S.MvPolyAevalCond) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
/-- 要求S.A.pl等条件同时成立。 -/
def IntegralEqFilterCond (u : ℕ → ℕ) (n : S.MvPolyAevalCond) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logFactorization u n (fun _ _ => L2Pt.o) i ≤ C
variable {S}
/-- 汇集surj、distEqPow等数据。 -/
structure SurjTendstoLogFactorizationRepData (u : ℕ → ℕ) (v : S.LimitPlace) (pt : S.MvPolyAevalCond → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IntegralEqFilterCond u n ∧ pt n = p
  distEqPow : ∀ n n', S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u n' →
    Tendsto (S.logFactorization u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  existsSmulInvSmulCastNeZero : ∀ (g : ProjVarsAux) n, S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  inlCond_2 : ∀ (x : S.X) y, S.RepresentsFn y x.1 →
    S.IntegralEqFilterCond u (fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendstoGt : ∀ (x : S.X) y n, S.RepresentsFn y x.1 → S.IntegralEqFilterCond u n → Tendsto (fun i =>
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.limTop x (pt n)))
/-- 汇集logBd16、col等数据。 -/
structure LogBoundInlCondFilterRepData (u : ℕ → ℕ) (v : S.LimitPlace) : Prop where
  logBd16 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.RepresentsFn y x.1 → S.RepresentsFn y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.limTop x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.RepresentsFn y x.1 → S.RepresentsFn y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (c * S.lam i) ∧ BinFm.IntStep (y' i) (c * S.lam i) ∧
      S.d.primesLog (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.limTop x n + v.limTop z n - e ≤ v.limTop ((APF.Ultralimits.MetricCone.box (x) (z))) n
end IndepH
end APF.Ultralimits
end
end

/- P.M07773 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal
noncomputable section
namespace APF.Ultralimits.OfBoundTransIsLittleO
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {x x' : S.filterAux_6} {y y' : ℕ → S.A.M.F}
/-- 沿滤子验证S.RepresentsFn等条件同时成立。 -/
theorem cBound_12 (h : S.RepresentsFn y x) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinFm.IntStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (opTgt : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.RepresentsFn y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (fEqFilter S opTgt))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lamPos S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.valNonneg4 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.IntLog y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, bound⟩
  exact ⟨h.rootFilter adm opTgt,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (IndepH.IntLog.tendstoBound_3 adm).1 (height ε hε)⟩
/-- 化简后证明x'恒等式。 -/
theorem xEq_115 (h : S.RepresentsFn y x) (h' : S.RepresentsFn y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendstoGtDist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtDist3 (h : S.RepresentsFn y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, lab⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [lab, range, (h.tendstoGtDist rep).eventually_lt_const close] with i hb hn hi
  have tail := L2F.distBd53 (x := y i) (R := n i) (hb.lam2 hn).exComputableCase
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith
/-- 沿滤子验证所需的y'存在。 -/
theorem existsLabRange (h : S.RepresentsFn y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.RepresentsFn y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have main := cBound_12 h (fun i => (h.1.fin i).inlLeDist (n i)) lab' hn (tendstoGtDist3 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(IndepH.IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), lamPos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.negLeNegMonoLe (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩
variable (S) in
/-- 由线性关系推出幂恒等式。 -/
theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)
/-- 改写后证明所需的y'存在。 -/
theorem lamBound_51 (hx : x ∈ S.lamA) (h : S.RepresentsFn y x) :
    ∃ y', S.RepresentsFn y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (S.lam i ^ 2) := by
  refine existsLabRange h (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoGtLam_2 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 由线性关系推出所需的y'存在。 -/
theorem cBound_9 (h : S.RepresentsFn y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamA, ∃ y', S.RepresentsFn y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.RepresentsFn y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.IsFinGenerated (w i) ∧ BinFm.IntStep (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', powDvdIdeal, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, coeffEqAeval, le, lab⟩ := lamBound_51 powDvdIdeal rep
    exact ⟨w, fun i => ⟨coeffEqAeval.1.fin i, lab i⟩, ((h.tendstoGtDist coeffEqAeval).eventually_lt_const close).and
      ((IndepH.IntLog.tendstoBound_3 coeffEqAeval.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := tendstoBd2 R.U R.hU _ small
  have evalEqZero_6 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, cBound_12 h (fun i => (good _ i).1) (fun i => (good _ i).2) (lamEqFilter_4 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) evalEqZero_6)
    fun ε hε => ?_⟩
  filter_upwards [diag, evalEqZero_6.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]
variable (S) in
/-- 由injEqIsPushout推出LipschitzWith。 -/
theorem lipschitzWithAux_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterAux_12 a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.1
/-- 由线性关系推出S.filterAux_12恒等式。 -/
theorem xEq_56 {a : ℝ≥0} (h : S.RepresentsFn y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterAux_12 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.truncate a
  refine xEq_115 rep (h.rootFilter rep.1 ?_)
  have bound := h.tendstoGtLam.2.2.add (tendstoGtLam_5 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).negShift).trans (by linarith)) (Nat.cast_nonneg _)
/-- 由线性关系推出S.filterAux_12恒等式。 -/
theorem xEq_65 {a a' : ℝ≥0} (h : x ∈ S.lam5 a) (ha : a + 1 ≤ a') : S.filterAux_12 a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine xEq_56 rep ?_
  filter_upwards [lab, lamBound_3 S] with i hi h₁
  refine L2F.LowS.lamE2 (hi.exComputableCase.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith
end APF.Ultralimits.OfBoundTransIsLittleO
end
end

/- P.M20071 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMul
open TransIsLtOne
/-- 汇集P、o等数据。 -/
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
/-- 给出MetricSpace的实例。 -/
instance {A : AGG} (T : MetDep A) : MetricSpace T.P := T.end4
/-- 给出CAT0的实例。 -/
instance {A : AGG} (T : MetDep A) : CAT0 T.P := T.countablePolynomial
/-- 给出MulAction的实例。 -/
instance {A : AGG} (T : MetDep A) : MulAction sgEquiv T.P := T.depAux_5
/-- 给出IsIsometricSMul的实例。 -/
instance {A : AGG} (T : MetDep A) : IsIsometricSMul sgEquiv T.P := T.hEvalDistinctEqPull
/-- 汇集hDistBound、hDistEq_3等数据。 -/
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
/-- 改写后证明T.ν恒等式。 -/
theorem distEqZeroEq : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.hDistEq_3, L2F.valEqZero42, RMA.valEqZero8])
/-- 化简后证明T.b为零。 -/
theorem boundedDegreeMvPoly_7 (p : T.P) : T.b 0 p = 0 := by simpa using h.natAbsEqMul 0 0 p
/-- 由线性关系推出差的上界。 -/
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
/-- 化简后证明T.b的上界。 -/
theorem distBd13 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.boundedDegreeMvPoly_7] using h.distDistComm y 0 p p
end MetDep.ColumnAxioms
variable {R : UFTopUnif} (S : IndepH R) (T : ℕ → MetDep S.A)
/-- 逐点定义lamSubm_3。 -/
abbrev lamSubm_3 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
/-- 逐点定义sm22。 -/
abbrev sm22 := UltrafilterMetricSpaceBddData R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
/-- 逐点定义sf3。 -/
abbrev sf3 := separationQuotientUltrafilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
variable {S T}
/-- 由p.bdd.imp推出所需的C存在。 -/
theorem sm22.filterLeC_4 (g : ProjVarsAux) (p : sm22 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).hOEq (g i), dist_smul]
/-- 逐点定义actFil。 -/
def sm22.actFil (g : ProjVarsAux) (p : sm22 S T) : sm22 S T := ⟨fun i => g i • p.val i, p.filterLeC_4 g⟩
/-- 逐点定义algMap。 -/
def sm22.algMap : sm22 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩
/-- 由定义得所需的F存在。 -/
theorem subfieldEq_25 (g : ProjVarsAux) : ∃ F : sf3 S T → sf3 S T, ∀ p : sm22 S T, F (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.actFil g) :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (sm22.algMap.filterLeC_4 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
/-- 取sf8为(subfieldEq_25 g).choose。 -/
def sf8 (g : ProjVarsAux) : sf3 S T → sf3 S T := (subfieldEq_25 g).choose
/-- 由subfieldEq_25推出sf8恒等式。 -/
theorem subfieldEq_18 (g : ProjVarsAux) (p : sm22 S T) : sf8 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.actFil g) := (subfieldEq_25 g).choose_spec p
/-- 由定义得sf8恒等式。 -/
theorem subfieldEqP (p : sf3 S T) : sf8 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  exact (subfieldEq_18 1 p).trans (separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => one_smul _ (p.val i)))
/-- 改写后证明乘积恒等式。 -/
theorem subfieldEq_28 (g h : ProjVarsAux) (p : sf3 S T) : sf8 (g * h) p = sf8 g (sf8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEq_18, subfieldEq_18, subfieldEq_18]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
/-- 改写后证明Isometry。 -/
theorem isometrySubfield (g : ProjVarsAux) : Isometry (sf8 g : sf3 S T → sf3 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  rw [subfieldEq_18, subfieldEq_18, separationQuotientUltrafilter.dist35, separationQuotientUltrafilter.dist35]
  simp only [sm22.actFil, dist_smul]
/-- 给出MulAction的实例。 -/
instance : MulAction ProjVarsAux (sf3 S T) where
  smul := sf8
  one_smul := subfieldEqP
  mul_smul := subfieldEq_28
/-- 给出IsIsometricSMul的实例。 -/
instance : IsIsometricSMul ProjVarsAux (sf3 S T) := ⟨isometrySubfield⟩
/-- 由subfieldEq_18推出mk恒等式。 -/
theorem subfieldEqEq (g : ProjVarsAux) (p : sm22 S T) : g • separationQuotientUltrafilter.mk p = separationQuotientUltrafilter.mk (p.actFil g) := subfieldEq_18 g p
/-- 逐点定义lamAux_26。 -/
def lamAux_26 (x : S.filterAux_6) (p : sf3 S T) : ℝ := ultralimit R.U fun i =>
  (T i).b ((separationQuotientUltrafilter.surjectiveAux_2 x).choose.val i) ((separationQuotientUltrafilter.surjectiveAux_2 p).choose.val i) / (S.lam i : ℝ) ^ 2
/-- 改写后证明幂的上界。 -/
private theorem lamBound_68 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [lamEq_14, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
/-- 改写后证明所需的F存在。 -/
theorem subfieldEq_4 : ∃ F : S.filterAux_6 → sf3 S T, LipschitzWith 1 F ∧
    (∀ y : lamSubm_3 S, ∃ p : sm22 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : lamSubm_3 S) (p : sm22 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk p :=
  separationQuotientUltrafilter.lipschitzWithEq (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.hDistBound a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.distEqZeroEq, dist_self, mul_zero]⟩
/-- 取subfieldAux_6为(subfieldEq_4 H).choose。 -/
def subfieldAux_6 : S.filterAux_6 → sf3 S T := (subfieldEq_4 H).choose
/-- 化简后证明所需的C存在。 -/
theorem filterLeC_6 (y : lamSubm_3 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (subfieldEq_4 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
/-- 逐点定义submAux_208。 -/
def submAux_208 (y : lamSubm_3 S) : sm22 S T := ⟨fun i => (T i).ν (y.val i), filterLeC_6 H y⟩
/-- 由定义得subfieldAux_6恒等式。 -/
theorem subfieldEqSubm (y : lamSubm_3 S) : subfieldAux_6 H (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk (submAux_208 H y) :=
  (subfieldEq_4 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
/-- 由subfieldEq_4推出subfieldAux_6恒等式。 -/
theorem subfieldEqSubm_2 : subfieldAux_6 H 0 = separationQuotientUltrafilter.mk sm22.algMap :=
  (subfieldEq_4 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.distEqZeroEq.symm)
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLam_12 (y : lamSubm_3 S) (q : sm22 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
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
/-- 逐点定义subfieldLam。 -/
def subfieldLam : S.LimitPlace := { B := sf3 S T, ν := fun x => subfieldAux_6 H x.1, limTop := fun x => lamAux_26 x.1 }
end APF.Ultralimits.OfDistEqIsIsometricSMul
end
end

/- P.M60457 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfBoundTransIsLittleO
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由定义得S.RepresentsFn。 -/
private theorem inlCondEq_4 (x : S.X) : {r | ∃ y, S.RepresentsFn y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.inlCondRep x, rfl⟩
/-- 由定义得该量非负。 -/
private theorem inlCondEq_5 (x : S.X) : ∀ r ∈ {r | ∃ y, S.RepresentsFn y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (IntLog.tendstoBound_3 h.1).2
/-- 由定义得S.D的上界。 -/
theorem csInfLeInlCondLe {x : S.X} {y} (h : S.RepresentsFn y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.inlCondEq_5 x⟩ ⟨y, h, rfl⟩
/-- 由定义得所需的y存在。 -/
theorem inlCondEq (x : S.X) : ∃ y, S.RepresentsFn y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.inlCondEq_4 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.csInfLeInlCondLe rep)⟩
/-- 由rep推出所需的y存在。 -/
theorem inlCondEqSupportMonomial {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.RepresentsFn y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, lab⟩ := existsLabRange rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TransIsLtOne.addEqFilter (fun i => by positivity) ((TransIsLtOne.lamEqFilter S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', coeffEqAeval, (le.trans_eq least).antisymm (S.csInfLeInlCondLe coeffEqAeval), lab⟩
/-- 由le_csInf推出S.D非负。 -/
theorem valNonneg4 (x : S.X) : 0 ≤ S.D x := le_csInf (S.inlCondEq_4 x) (S.inlCondEq_5 x)
/-- 由rep推出S.D的上界。 -/
private theorem mulBoundAux_193 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.smul t
  exact (S.csInfLeInlCondLe (x := t • x) coeffEqAeval).trans (least ▸ le)
/-- 改写后证明S.D恒等式。 -/
theorem natAbsEqMul2 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.mulBoundAux_193 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.valNonneg4 _
  · have back := S.mulBoundAux_193 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
/-- 由rep推出S.D的上界。 -/
private theorem repLeastLe_2 (g : ProjVarsAux) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  exact (S.csInfLeInlCondLe (x := g • x) (rep.valStrictBd g).1).trans_eq ((rep.valStrictBd g).2.trans least)
/-- 化简后证明S.D恒等式。 -/
theorem antisymmInvSmulSmulEq (g : ProjVarsAux) (x : S.X) : S.D (g • x) = S.D x :=
  (S.repLeastLe_2 g x).antisymm (by simpa only [inv_smul_smul] using S.repLeastLe_2 g⁻¹ (g • x))
/-- 由rep推出S.D的上界。 -/
theorem addBound_47 (x z : S.X) : S.D ((APF.Ultralimits.MetricCone.box (x) (z))) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, hLeast_10⟩ := S.inlCondEq z
  exact (S.csInfLeInlCondLe (x := (APF.Ultralimits.MetricCone.box (x) (z))) (rep.box coeffEqAeval).1).trans (least ▸ hLeast_10 ▸ (rep.box coeffEqAeval).2)
/-- 由2推出LowerSemicontinuous。 -/
theorem lowerSemicontinuousAux : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := cBound_9 (S.inlCondRep x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.inlCondEq z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.csInfLeInlCondLe rep).trans le
/-- 由rep推出S.D的上界。 -/
theorem repLeastLe (a : ℝ≥0) (x : S.X) : S.D (S.truncate a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨y', coeffEqAeval, le, -⟩ := rep.truncate a
  exact (S.csInfLeInlCondLe (x := S.truncate a x) coeffEqAeval).trans (le.trans_eq least)
/-- 由short推出radius的上界。 -/
theorem shortLipschitzWithLe (a : ℝ≥0) (x : S.X) : radius (S.truncate a x) ≤ radius x := by
  have short := (lipschitzWithAux_6 S a).dist_le_mul x.1 0
  rwa [xEq_56 repEqZero_2 (.of_forall fun _ => TransIsLtOne.existsFilter_2 _), NNReal.coe_one, one_mul] at short
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtAtTop_11 (x : S.X) : Tendsto (fun a => S.truncate a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitzWithAux_6 S a').dist_le_mul x.1 x'
  rw [xEq_65 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.filterAux_12 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.filterAux_12 a' x.1) x.1 x']
/-- 由of_forall推出Dense。 -/
theorem denseAux_11 : Dense (⋃ a, S.isBddGtFm a) := fun x =>
  mem_closure_of_tendsto (S.tendstoGtAtTop_11 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.filterMemLam a x.1 x.2⟩)
end IndepH
end APF.Ultralimits
end
end

/- P.M00617 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace T2SpaceCeilNatCast
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ ρ' : ℕ}
/-- 由线性关系推出BinFm.IntStep。 -/
theorem topLeIffAnti (h : BinFm.IntStep y ρ) (hρ : ρ ≤ ρ') : BinFm.IntStep y ρ' := by
  have hLamBd4 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg hLamBd4)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith
/-- 改写后证明BinFm.IntStep。 -/
theorem mapTopBot {A : GsGeo K} {y : A.M.F} (h : BinFm.IntStep y ρ) (g : sgEquiv) : BinFm.IntStep (A.actFil g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.stepEqAct, A.stepEqAct, ← h.1 a]
  · rw [A.stepEqAct, h.2.1]; exact map_top _
  · rw [A.stepEqAct, h.2.2]; exact map_bot _
/-- 由topLeIffAnti推出A.SmSmH2。 -/
theorem lamAux_33 {A : AGG} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (hc : c ≤ c') :
    A.SmSmH2 lam c' y := fun i => ⟨(h i).1, topLeIffAnti (h i).2 (Nat.mul_le_mul_right _ hc)⟩
/-- 由valStrictBd推出A.SmSmH2。 -/
theorem lamGt_11 {A : AGG} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.SmSmH2 lam c y) (g : ProjVarsAux) :
    A.SmSmH2 lam c fun i => A.toGsGeo.actFil (g i) (y i) := fun i => ⟨(h i).1.valStrictBd _, mapTopBot (h i).2 _⟩
end T2SpaceCeilNatCast
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_3 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 验证S.lam的上界。 -/
theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendstoGtLam_3.eventually_ge_atTop 1
/-- 由线性关系推出幂的上界。 -/
theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le hJA (show (1 / 10 : ℝ) ≤ 1 by norm_num)
variable {S}
/-- 由多项式不等式推出所需的y'存在。 -/
theorem RepresentsFn.lamEq_17 {x : S.filterAux_6} {y : ℕ → S.A.M.F} (h : S.RepresentsFn y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.RepresentsFn y' x ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ S.A.SmSmH2 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have exists_ne_zero_ne_one : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lamLePow_3, S.lamBound_3] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, lab, e⟩ := supportMonomialEq y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) exists_ne_zero_ne_one h.1.mean h.1.height
  refine ⟨y', h.rootFilter adm (tendsto_const_nhds.congr' ?_), lab,
    fun i => ⟨adm.fin i, T2SpaceCeilNatCast.topLeIffAnti (lab i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]
/-- 由hD推出所需的y存在。 -/
theorem lamEq_37 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) :
    ∃ y, S.RepresentsFn y x.1 ∧ S.ht y = S.D x ∧ S.A.SmSmH2 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, lab⟩ := S.inlCondEqSupportMonomial hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, T2SpaceCeilNatCast.topLeIffAnti (lab i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
/-- 由整数约束推出所需的c存在。 -/
theorem lamEq_18 {x z : S.X} (hx : x ∈ ⋃ a, S.isBddGtFm a) (hz : z ∈ ⋃ a, S.isBddGtFm a) :
    ∃ c y y', 1 ≤ c ∧ S.RepresentsFn y x.1 ∧ S.RepresentsFn y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.SmSmH2 S.lam c y ∧ S.A.SmSmH2 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := lamEq_37 hx
  obtain ⟨y', h', hD', sl'⟩ := lamEq_37 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', T2SpaceCeilNatCast.lamAux_33 sl (by omega),
    T2SpaceCeilNatCast.lamAux_33 sl' (by omega)⟩
/-- 由2推出属于S.isBddGtFm。 -/
theorem xMembership_15 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.RepresentsFn y x.1) (sl : S.A.SmSmH2 S.lam c y) :
    x ∈ ⋃ a, S.isBddGtFm a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]
/-- 由congrFun推出两项恒等式。 -/
theorem continuousExtOnEq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.RepresentsFn y x.1 → S.A.SmSmH2 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.denseAux_11 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 hx hx
  exact h x c y hy sl
/-- 由congrFun推出两项恒等式。 -/
theorem continuousExtOnEq_2 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.RepresentsFn y x.1 → S.RepresentsFn y' z.1 → S.A.SmSmH2 S.lam c y →
      S.A.SmSmH2 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.denseAux_11.prod S.denseAux_11) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := lamEq_18 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'
/-- 改写后证明Isometry。 -/
theorem isometryGt (g : ProjVarsAux) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, MetricCone.cPair (g • x) (g • z) = MetricCone.cPair x z := fun x z => S.matrixEq_389 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distsub, MetricCone.distsub, e, e, e]
/-- 化简后证明Continuous。 -/
theorem LimitPlace.ColumnAxioms.continuousAux_27 {v : S.LimitPlace} (h : v.ColumnAxioms) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.hDistBound x y).continuous
end IndepH
end APF.Ultralimits
end
end

/- P.M43079 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMul
open IndepH (valEqZero7)
/-- 取对数定义sm112。 -/
def sm112 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m
/-- 由div_nonneg推出sm112非负。 -/
theorem submNonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ sm112 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
/-- 由mem推出m.factorization的上界。 -/
theorem factorizationStrictBound {m : ℕ} (ℓ : valEqZero7 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)
/-- 由le推出sm112为正。 -/
theorem submPos_2 {m : ℕ} (ℓ : valEqZero7 m) : 0 < sm112 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))
/-- 改写后证明和式为一。 -/
theorem submEqOne {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (valEqZero7 m) fun ℓ => sm112 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _
/-- 组合各分量定义evalIff。 -/
def evalIff {m : ℕ} (ℓ : valEqZero7 m) : {c : ℝ // 0 < c} :=
  ⟨√(sm112 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (submPos_2 ℓ) (factorizationStrictBound ℓ))⟩
variable (A : AGG)
/-- 由A.pl构造该量。 -/
abbrev IntegralEqPrimesCarrier (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0}
/-- 给出CAT0的实例。 -/
instance (ℓ : Nat.Primes) : CAT0 (IntegralEqPrimesCarrier A ℓ) := (A.pl ℓ).integralEqEq_5.iccI
/-- 逐点定义PiLpEvalIffCarrier。 -/
def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)
/-- 给出MetricSpace的实例。 -/
instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
/-- 给出CAT0的实例。 -/
instance (m : ℕ) : CAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (CAT0 (PiLp 2 fun ℓ : valEqZero7 m => metricSpaceDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
namespace PiLpEvalIffCarrier
variable {A} {m : ℕ}
/-- 由WithLp.ofLp构造coordA。 -/
def coordA (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : A.X ℓ.1 := (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).1
/-- 由WithLp.ofLp推出A.pl为零。 -/
theorem integralEqEqZero_4 (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (A.pl ℓ.1).intE (p.coordA ℓ) = 0 :=
  (show IntegralEqPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).2.2
/-- 由A.B_pl_eq_univ推出属于A.pl。 -/
theorem nMemIntegralEq {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).intE n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).intE n = 0} := ⟨A.B_pl_eq_univ ℓ ▸ Set.mem_univ n, h⟩
/-- 逐点定义mk。 -/
def mk (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).intE (n ℓ) = 0) : PiLpEvalIffCarrier A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, nMemIntegralEq (h ℓ)⟩ : IntegralEqPrimesCarrier A ℓ.1)
/-- 由定义得mk恒等式。 -/
@[simp] theorem coordEq_15 (n : ∀ ℓ : valEqZero7 m, A.X ℓ.1) (h) (ℓ : valEqZero7 m) : (mk n h).coordA ℓ = n ℓ := rfl
/-- 用外延性验证两项恒等式。 -/
theorem ext {p q : PiLpEvalIffCarrier A m} (h : ∀ ℓ, p.coordA ℓ = q.coordA ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)
/-- 改写后证明距离恒等式。 -/
theorem distEqSm (p q : PiLpEvalIffCarrier A m) :
    dist p q ^ 2 = ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (submPos_2 ℓ) (factorizationStrictBound ℓ)).le, ← mul_pow]
  rfl
/-- 由congrArg推出CAT0.geodesicPt恒等式。 -/
theorem coordEq_13 (p q : PiLpEvalIffCarrier A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : valEqZero7 m) :
    (CAT0.geodesicPt p q t).coordA ℓ = CAT0.geodesicPt (p.coordA ℓ) (q.coordA ℓ) t :=
  (congrArg Subtype.val ((CAT0.ofLpEq p q ht ℓ).trans 
    (CAT0.pEqDist (evalIff ℓ) (X := IntegralEqPrimesCarrier A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).integralEqEq_5.haveIAux _ _ ht)
/-- 清分母后证明和式的上界。 -/
theorem distLeLam2 (hm : 2 ≤ m) (p q : PiLpEvalIffCarrier A m) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * dist (p.coordA ℓ) (q.coordA ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← one_mul (∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * _), ← submEqOne hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (submPos_2 ℓ) (factorizationStrictBound ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (submPos_2 ℓ) (factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorizationStrictBound ℓ).ne']
/-- 逐点定义valStrictBd。 -/
def valStrictBd (g : sgEquiv) (p : PiLpEvalIffCarrier A m) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => g • p.coordA ℓ) fun ℓ => (A.intE3 ℓ.1 g _).1.trans (p.integralEqEqZero_4 ℓ)
/-- 用外延性验证valStrictBd恒等式。 -/
theorem nId2 (p : PiLpEvalIffCarrier A m) : valStrictBd 1 p = p := ext fun ℓ => one_smul _ (p.coordA ℓ)
/-- 用外延性验证乘积恒等式。 -/
theorem mul18 (g h : sgEquiv) (p : PiLpEvalIffCarrier A m) : valStrictBd (g * h) p = valStrictBd g (valStrictBd h p) := ext fun ℓ => mul_smul g h (p.coordA ℓ)
/-- 给出MulAction的实例。 -/
instance : MulAction sgEquiv (PiLpEvalIffCarrier A m) where
  smul := valStrictBd
  one_smul := nId2
  mul_smul := mul18
/-- 由定义得coordA恒等式。 -/
@[simp] theorem coordE2 (g : sgEquiv) (p : PiLpEvalIffCarrier A m) (ℓ : valEqZero7 m) : (g • p).coordA ℓ = g • p.coordA ℓ := rfl
/-- 改写后证明Isometry。 -/
theorem isometryGt_2 (g : sgEquiv) : Isometry fun p : PiLpEvalIffCarrier A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSm, distEqSm]
  simp only [coordE2, dist_smul]
/-- 给出IsIsometricSMul的实例。 -/
instance : IsIsometricSMul sgEquiv (PiLpEvalIffCarrier A m) := ⟨isometryGt_2⟩
/-- 逐点定义algMap。 -/
def algMap : PiLpEvalIffCarrier A m := mk (fun _ => L2Pt.o) fun ℓ => (A.pl ℓ.1).intEqZero
/-- 用外延性验证algMap恒等式。 -/
theorem factorizationSubmEq (g : sgEquiv) : g • (algMap : PiLpEvalIffCarrier A m) = algMap := ext fun ℓ => (A.intE3 ℓ.1 g L2Pt.o).2
/-- 逐点定义isUnitIffEval。 -/
def isUnitIffEval (y : A.M.F) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => (A.pl ℓ.1).isUnitIffEval ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).intgIdL _ 0).2.1
/-- 以求和定义b。 -/
def b (y : A.M.F) (p : PiLpEvalIffCarrier A m) : ℝ := ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 * (A.pl ℓ.1).b y (p.coordA ℓ)
variable (hm : 2 ≤ m)
/-- 改写后证明A.pl恒等式。 -/
private theorem mulEq_823 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).natAbsEqMul t 0, L2F.natAbsEqX]
include hm in
/-- 清分母后证明和式恒等式。 -/
private theorem submEqPow_3 (a : ℝ) :
    ∑ ℓ : valEqZero7 m, sm112 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← submEqOne hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorizationStrictBound ℓ).ne']
include hm in
/-- 改写后证明距离的上界。 -/
private theorem distBd26 (y y' : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) (isUnitIffEval y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSm, ← submEqPow_3 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (submPos_2 ℓ) (factorizationStrictBound ℓ)).le
  exact (((A.pl ℓ.1).intgIdL _ _).1.trans (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _)).trans_eq (RMA.distE _ y y')
include hm in
/-- 改写后证明距离恒等式。 -/
private theorem distEq_145 (y : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) algMap = RMA.radius y.negShift := by
  rw [← sq_eq_sq₀ dist_nonneg (RMA.valNN _), distEqSm, ← submEqPow_3 hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [isUnitIffEval, algMap, coordEq_15, GeoPlace.dist5, L2F.eqNeSimpEq, RMA.val3, NNReal.coe_natCast]
include hm in
/-- 化简后证明差的上界。 -/
private theorem subLeDist_3 (y y' : A.M.F) (p q : PiLpEvalIffCarrier A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distLeLam2 hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (submNonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).intgIdL y y').2.2.2.2 _ _ (p.integralEqEqZero_4 ℓ) (q.integralEqEqZero_4 ℓ))).trans
    (mul_le_mul_of_nonneg_right (L2F.distBd2 (A.pl ℓ.1).totalRank_eq_one _ _) dist_nonneg)
include hm in
/-- 改写后证明RMA.cPair的上界。 -/
private theorem matrixBound_9 (y z : A.M.F) : RMA.cPair y.negShift z.negShift ≤ b y (isUnitIffEval z : PiLpEvalIffCarrier A m) := by
  rw [← one_mul (RMA.cPair _ _), ← submEqOne hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorizationEq_2 := ((A.pl ℓ.1).matEqDist y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at hFactorizationEq_2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hFactorizationEq_2 (submNonneg _ _)
include hm in
/-- 清分母后证明距离的上界。 -/
private theorem distBound_124 (y : A.M.F) (p : PiLpEvalIffCarrier A m) :
    dist p (isUnitIffEval y) ^ 2 ≤ dist p algMap ^ 2 + RMA.radius y ^ 2 - 2 * b y p := by
  rw [distEqSm, distEqSm, ← submEqPow_3 hm (RMA.radius y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorizationEq_2 := ((A.pl ℓ.1).matEqDist ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.integralEqEqZero_4 ℓ)
  have negShift := pow_le_pow_left₀ (RMA.valNN _)
    (L2F.rBd2 (A.pl ℓ.1).totalRank_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [mulEq_823, NNReal.coe_natCast] at hFactorizationEq_2
  rw [RMA.val3, NNReal.coe_natCast] at negShift
  refine (mul_le_mul_of_nonneg_left (hFactorizationEq_2.trans (sub_le_sub_right (add_le_add_right negShift _) _))
    (div_pos (submPos_2 ℓ) (factorizationStrictBound ℓ)).le).trans_eq ?_
  simp only [algMap, coordEq_15]
  field_simp [(factorizationStrictBound ℓ).ne']
/-- 用外延性验证isUnitIffEval恒等式。 -/
private theorem placeEq (g : sgEquiv) (y : A.M.F) : (isUnitIffEval (g • y) : PiLpEvalIffCarrier A m) = g • isUnitIffEval y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeEq ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 L2Pt.o).1
  rw [GsGeo.sgAbsEq]
  rfl
/-- 化简后证明PiLpEvalIffCarrier。 -/
private theorem distZero (y : A.M.F) : CAT0.IsGeodesicallyConcave (b y : PiLpEvalIffCarrier A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coordEq_13 _ _ ht, mul_left_comm _ (sm112 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).distZero y _ _ t ht) (submNonneg _ _)
/-- 由sum_eq_zero推出algMap为零。 -/
private theorem valueEqZero_54 (y : A.M.F) : b y (algMap : PiLpEvalIffCarrier A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).valEqZero16 y)
/-- 化简后证明乘积恒等式。 -/
private theorem natAbsEqMul (t : ℝ≥0) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (t • y) p = t * b y p := by
  simp only [b, mulEq_823, Finset.mul_sum, mul_left_comm]
/-- 由定义得两项恒等式。 -/
private theorem sumCongrEq (g : sgEquiv) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ.1 g 0 y _).2
end PiLpEvalIffCarrier
/-- 由PiLpEvalIffCarrier构造dAt。 -/
def dAt (m : ℕ) : MetDep A :=
  { P := PiLpEvalIffCarrier A m, o := .algMap, hOEq := PiLpEvalIffCarrier.factorizationSubmEq, ν := PiLpEvalIffCarrier.isUnitIffEval, b := PiLpEvalIffCarrier.b }
/-- 由placeEq推出dAt。 -/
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
end APF.Ultralimits.OfDistEqIsIsometricSMul
end
end

/- P.M87716 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMul
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {T : ℕ → MetDep S.A}
/-- 由tendstoGtDist推出Tendsto。 -/
private theorem tendstoGtDist (p q : sm22 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
/-- 由adm推出所需的y存在。 -/
private theorem inlCondEq_3 (x : S.X) : ∃ y : lamSubm_3 S, S.RepresentsFn y.val x.1 ∧ x.1 = separationQuotientUltrafilter.mk y := by
  obtain ⟨adm, b, e⟩ := S.inlCondRep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩
/-- 由定义得所需的y存在。 -/
private theorem existsLamSubm (g : ProjVarsAux) (x : S.X) :
    ∃ y y' : lamSubm_3 S, x.1 = separationQuotientUltrafilter.mk y ∧ (g • x).1 = separationQuotientUltrafilter.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨-, b, e'⟩ := (rep.valStrictBd g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩
/-- 改写后证明Tendsto。 -/
private theorem tendstoGtMatrix_18 {x z : S.filterAux_6} {y y'} (h : S.RepresentsFn y x) (h' : S.RepresentsFn y' z) :
    Tendsto (fun i => RMA.cPair (y i).negShift (y' i).negShift / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  have lim := (h.tendstoGtLim h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [L2F.matE23 (matE7 S.A), sub_div, div_mul_div_comm, ← sq]
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
/-- 改写后证明subfieldAux_6恒等式。 -/
private theorem subfieldEq_30 (g : ProjVarsAux) (x : S.X) : subfieldAux_6 H (g • x).1 = g • subfieldAux_6 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubm g x
  rw [e, e', subfieldEqSubm, subfieldEqSubm, subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrCore (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.subgroupEquiv_5 _ _))
/-- 改写后证明距离恒等式。 -/
private theorem distEq_140 (x : S.X) : dist (subfieldAux_6 H x.1) (subfieldAux_6 H 0) = RMA.radius x.1 := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  refine tendsto_nhds_unique ?_ rep.tendstoGtLam.2.1
  rw [e, subfieldEqSubm, subfieldEqSubm_2]
  exact (tendstoGtDist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.hDistEq_3 _))
/-- 改写后证明lamAux_26。 -/
private theorem distProj (x : S.filterAux_6) : CAT0.IsGeodesicallyConcave (lamAux_26 x : sf3 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  obtain ⟨m, hm⟩ := separationQuotientUltrafilter.distBd37 p q ht
  rw [separationQuotientUltrafilter.pEqSurjectiveEq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).const_mul _).add ((tendstoGtLam_12 H y q).const_mul _))
    (tendstoGtLam_12 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.distZero _ _ _ t ht) (sq_nonneg _)
/-- 改写后证明lamAux_26为零。 -/
private theorem lamEqZero (x : S.filterAux_6) : lamAux_26 x (subfieldAux_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [subfieldEqSubm_2]
  refine tendsto_nhds_unique (tendstoGtLam_12 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [sm22.algMap, hi.valueEqZero_54, zero_div]
/-- 改写后证明lamAux_26恒等式。 -/
private theorem tendstoEqGe (t : ℝ≥0) (x : S.filterAux_6) (p : sf3 S T) : lamAux_26 (t • x) p = t * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [separationQuotientUltrafilter.subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ p) (((tendstoGtLam_12 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]
/-- 改写后证明lamAux_26恒等式。 -/
private theorem lamEq_55 (g : ProjVarsAux) (x : S.X) (p : sf3 S T) : lamAux_26 (g • x).1 (g • p) = lamAux_26 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubm g x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [e, e', subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ _) ((tendstoGtLam_12 H y p).congr' (H.mono fun i hi => ?_))
  simp only [sm22.actFil, hy, hi.subgroupEquiv_6]
/-- 化简后证明差的上界。 -/
private theorem lamLeDist (x z : S.filterAux_6) (p q : sf3 S T) :
    (lamAux_26 x p - lamAux_26 z p) - (lamAux_26 x q - lamAux_26 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨y', rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).sub (tendstoGtLam_12 H y' p)).sub
    ((tendstoGtLam_12 H y q).sub (tendstoGtLam_12 H y' q))) ((separationQuotientUltrafilter.tendstoGtDist y y').mul (tendstoGtDist p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.subLeDist_3 _ _ _ _) (sq_nonneg _)
/-- 改写后证明RMA.cPair的上界。 -/
private theorem matrixLeLam_2 (x z : S.X) : RMA.cPair x.1 z.1 ≤ lamAux_26 x.1 (subfieldAux_6 H z.1) := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨y', coeffEqAeval, e'⟩ := inlCondEq_3 z
  refine le_of_tendsto_of_tendsto (tendstoGtMatrix_18 rep coeffEqAeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', subfieldEqSubm]
    exact tendstoGtLam_12 H y (submAux_208 H y')
  · exact div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _)
/-- 改写后证明距离的上界。 -/
private theorem distBound_124 (x : S.filterAux_6) (p : sf3 S T) :
    dist p (subfieldAux_6 H x) ^ 2 ≤ dist p (subfieldAux_6 H 0) ^ 2 + RMA.radius x ^ 2 - 2 * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEqSubm, subfieldEqSubm_2]
  refine le_of_tendsto_of_tendsto ((tendstoGtDist p _).pow 2) ((((tendstoGtDist p sm22.algMap).pow 2).add
    ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub ((tendstoGtLam_12 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [lamEq_14, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.hDistBound_4 _ _) (sq_nonneg _)
/-- 由subfieldEq_30推出subfieldLam。 -/
theorem subfieldLam_2 : (subfieldLam H).ColumnAxioms where
  subgroupEquiv_5 := subfieldEq_30 H
  hDistBound x y := ((subfieldEq_4 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  hDistEq_3 := distEq_140 H
  distZero x := distProj H x.1
  valueEqZero_54 x := lamEqZero H x.1
  natAbsEqMul t x := tendstoEqGe H t x.1
  subgroupEquiv_6 := lamEq_55 H
  subLeDist_3 x y := lamLeDist H x.1 y.1
  matrixBound_9 := matrixLeLam_2 H
  hDistBound_4 x := distBound_124 H x.1
end APF.Ultralimits.OfDistEqIsIsometricSMul
end
end
