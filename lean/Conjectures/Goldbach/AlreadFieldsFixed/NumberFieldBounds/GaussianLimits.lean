import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.MatrixLimits2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DistributionLimits
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.RankComparison
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegerDistributions2

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 从素数集合的最小元和对数界出发，控制约化产生的误差。 用素数的对数加权局部秩，比较它与截断滤过的阿拉凯洛夫次数。 -/

/- P.M90345 -/
section
open Filter
namespace APF.ArakDeg
variable {A : AGG} (d : ArakDeg A)

theorem existsAtTopFilterUpwards : ∃ C, d.NumMap C := by
  have h : ∀ᶠ C in atTop, d.NumMap C := by
    filter_upwards [eventually_ge_atTop 0, d.atTopAux_17, d.mes4, d.atTopAux_11, d.atTopAux_9, d.atTopAux_14, d.atTopAux_10, d.atTopAux_15,
      d.atTopAux_19, d.atTopAux_7] with C h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  exact h.exists

end APF.ArakDeg
end

/- P.M77016 -/
section

end

/- P.M46990 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

section PlaceSumIdentityCondition
variable {K : Type} [Field K] {M : FMS.{0} K} {k : ℕ}
def onePt2 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def mat12 (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate ρ
end PlaceSumIdentityCondition

variable {p : ℕ} [Fact p.Prime] [NeZero p]
end APF.Ultralimits
end
end

/- P.M63347 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

section srAux7
variable {A : AGG} (d : ArakDeg A) (R : UFTopUnif) (lam : ℕ → ℕ)

structure IntLog (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.IsFinGenerated (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, BinFm.IntStep (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev filterAux_6 (A : AGG) := separationQuotientUltrafilter R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def InlH (y : ℕ → A.M.F) (x : filterAux_6 R lam A) : Prop := IntLog d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def lam5 (a : ℝ≥0) : Set (filterAux_6 R lam A) :=
  {x | ∃ y, InlH d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * lam i⌉₊}
def lamA : Set (filterAux_6 R lam A) := {x | ∃ y, InlH d R lam y x} ∩ closure (⋃ a, lam5 d R lam a)
noncomputable def sInfInlCond (x : filterAux_6 R lam A) : ℝ :=
  sInf {r | ∃ y, InlH d R lam y x ∧ r = ultralimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def InlCondLamCond (x : filterAux_6 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, InlH d R lam y x ∧ (fun p => dist (A.reduceFil p.2 (y p.1)) (w p)) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end srAux7

/-- 将 A、d 等组织成一组数据。 -/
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
section
open scoped NNReal BigOperators

namespace APF.Ultralimits.IsBigAsymptotics
open RMA

theorem ofApplyEqRange (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    cardEqT σ n κ x y = cardEqT σ n 1 x y * κ := by
  simp only [cardEqT]
  split_ifs <;> simp

theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : Unit → MSS → Γ} (h : LocU fun ω α => E α ω) : LocU (E ()) :=
  (ResGeo.iffIndep.1 h).1 ()

theorem distBound_109 {L : Type*} [CRL L] (x y : L2F L) (A : ℝ≥0) :
    dist x (x.truncate A) ≤ 2 * dist x y + dist y (y.truncate A) := by
  have short := (L2F.lipschitzGtLam A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.truncate A) (x.truncate A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
  (hE : LocU fun ω α => E α ω)
include h hE

theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, RMA.zero_smul']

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

/- P.M66229 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.BddDeg

theorem logLePow_6 (k : ℕ) {s : ℝ} (hs : 0 < s) : ∀ᶠ J : ℝ in atTop, Real.log J ^ k ≤ J ^ s := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k hs).eventuallyLE, eventually_ge_atTop 0] with J h h₀
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg h₀ s)] at h
  exact (le_abs_self _).trans h

theorem tendstoGtLog_17 (k : ℕ) : Tendsto (fun J : ℝ => Real.log J ^ k / J) atTop (𝓝 0) :=
  Real.isLittleO_pow_log_id_atTop.tendsto_div_nhds_zero

theorem tendstoGtLog_14 : Tendsto (fun J : ℝ => (Real.log J)⁻¹) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop

theorem tendstoSubringMembership : Tendsto srMem atTop (𝓝 0) := by
  have := tendstoGtLog_14.pow 2
  rwa [zero_pow two_ne_zero] at this

variable {b : ℕ} {J : ℝ}

theorem tendstoGtLog_6 (hb : b ≠ 0) : Tendsto (fun J : ℝ => Real.log J ^ b) atTop atTop :=
  (tendsto_pow_atTop hb).comp Real.tendsto_log_atTop

theorem oneLePowLogBoundLe (h : 3 ≤ Real.log J) : (1 : ℝ) ≤ lePrimes b J := (one_le_pow₀ (by linarith)).trans logBd17

theorem logBound_87 (h : 3 ≤ Real.log J) : lePrimes b J ≤ Real.log J ^ (b + 1) := by
  have one : 1 ≤ Real.log J ^ b := one_le_pow₀ (by linarith)
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [pow_succ]
  nlinarith

theorem tendstoGtAtTop_51 (hb : b ≠ 0) (m : ℕ) {f : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ J in atTop, |f J - κ * (Real.log J ^ b) ^ m| ≤ 3 * srMem J * (Real.log J ^ b) ^ m) :
    Tendsto (fun J => f J / (lePrimes b J : ℝ) ^ m) atTop (𝓝 κ) := by
  have pos := (tendstoGtLog_6 hb).eventually_gt_atTop 0
  have first : Tendsto (fun J => f J / (Real.log J ^ b) ^ m) atTop (𝓝 κ) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      (by simpa only [mul_zero] using tendstoSubringMembership.const_mul 3))
    filter_upwards [h, pos] with J hJA h₀
    rwa [Real.dist_eq, div_sub' (by positivity), abs_div, abs_of_pos (pow_pos h₀ m), div_le_iff₀ (by positivity),
      mul_comm _ κ]
  have second := (tendsto_nat_ceil_div_atTop.comp (tendstoGtLog_6 hb)).pow m
  have := first.div second (by simp)
  rw [one_pow, div_one] at this
  refine this.congr' (pos.mono fun J h₀ => ?_)
  simp only [Pi.div_apply, Function.comp, div_pow]
  exact div_div_div_cancel_right₀ (by positivity) _ _

end APF.Ultralimits.BddDeg
end
end

/- P.M11041 -/
section
open Filter Topology Asymptotics
noncomputable section

namespace APF.Ultralimits.TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}

theorem tendstoGtLam_2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendstoGtLam_2 S).eventually_ge_atTop 1

theorem oneBound_6 (R : UFTopUnif) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.hJA.mono_left R.hU).eventually_ge_atTop 1

theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h h'
  positivity

theorem fEqFilter (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  isLittleO_of_tendsto' ((lamBound_3 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h

theorem tendstoGtLam_5 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendstoGtLam_2 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)

theorem filterEq_5 (R : UFTopUnif) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [oneBound_6 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))

theorem lamEqFilter : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans (le_abs_self _))

theorem addEqFilter (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (filterEq_5 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)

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

theorem filterLeC_2 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, lamPos S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]

theorem lamEq_14 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]

end APF.Ultralimits.TransIsLtOne
end
end

/- P.M85574 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA TransIsLtOne
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev filterAux_6 := APF.Ultralimits.filterAux_6 R S.lam S.A
abbrev IntLog := APF.Ultralimits.IntLog S.d R S.lam
abbrev InlH := APF.Ultralimits.InlH S.d R S.lam
abbrev lam5 := APF.Ultralimits.lam5 S.d R S.lam
abbrev lamA := APF.Ultralimits.lamA S.d R S.lam
abbrev sInfInlCond := APF.Ultralimits.sInfInlCond S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitzWithGt (g : ProjVarsAux) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toGsGeo.isoAux2 (g i)).lipschitzWith
theorem exFilter (g : ProjVarsAux) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [GsGeo.arLeftMat, GsGeo.exFilter, dist_self, mul_zero]⟩
def filterAux_13 (g : ProjVarsAux) : S.filterAux_6 → S.filterAux_6 := (separationQuotientUltrafilter.injEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.exFilter g)).choose
theorem lipschitzGtLam (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).negShift :=
  .of_dist_le_mul fun y z => (L2F.distBd2 (matE7 S.A) _ _).trans ((L2F.lipschitzGtLam _).dist_le_mul y z)
theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).negShift) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42, dist_self, mul_zero]⟩
def filterAux_12 (a : ℝ≥0) : S.filterAux_6 → S.filterAux_6 :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i y => (y.truncate (a * S.lam i)).negShift) 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose

private abbrev boundedFiltrationFamily := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitzWithFilter (g : ProjVarsAux) : LipschitzWith 1 (S.filterAux_13 g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.1

private def boundedFiltrationFamily.map {S : IndepH R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBd : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.boundedFiltrationFamily) : S.boundedFiltrationFamily :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBd i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def boundedFiltrationFamily.valStrictBd {S : IndepH R} (g : ProjVarsAux) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGsGeo.exFilter (g i)
private def boundedFiltrationFamily.inlLeDist {S : IndepH R} (a : ℝ≥0) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => (y.truncate (a * S.lam i)).negShift) (S.lipschitzGtLam a) fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42]

private theorem filterEq_29 (g : ProjVarsAux) (p : S.boundedFiltrationFamily) : S.filterAux_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.2 p _ fun _ => rfl
private theorem filterEq_20 (a : ℝ≥0) (p : S.boundedFiltrationFamily) : S.filterAux_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlLeDist a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.filterAux_6} {y y' : ℕ → S.A.M.F}
private theorem boundedFiltrationFamily.tendstoGtDist (p q : S.boundedFiltrationFamily) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _

private theorem boundedFiltrationFamily.rep (p : S.boundedFiltrationFamily) (h : S.IntLog y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkImpl.2 (e.congr fun i => (lamEq_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [lamEq_14] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem filterEq_32 (h : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (fEqFilter S e))

private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendstoGtLam_5 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem IntLog.filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem InlH.tendstoGtDist (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact boundedFiltrationFamily.tendstoGtDist ⟨y, b⟩ ⟨y', b'⟩
theorem InlH.tendstoGtLim (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientUltrafilter.tendstoGtLim ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem InlH.tendstoGtLam (h : S.InlH y x) :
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
theorem IntLog.tendstoBound_3 (h : S.IntLog y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have lim := tendstoTendstoGt R.U hC
  exact ⟨lim, ge_of_tendsto lim ((lamPos S).mono fun i hi => div_nonneg (S.d.valNonneg4 (h.fin i)) hi.le)⟩
theorem IntLog.idealBd2 (h : S.IntLog y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RMA.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.InlH y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi h₁
  rwa [lamEq_14, div_le_iff₀ (by linarith)]
theorem InlH.rootFilter (h : S.InlH y x) (h' : S.IntLog y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact boundedFiltrationFamily.rep ⟨y, b⟩ h' e
theorem supportMonomEq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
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
private theorem IntLog.heightLogHeight (h : S.IntLog y) (h' : S.IntLog y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendstoBound_3.1 (h.tendstoBound_3.1.const_mul t) ((lamPos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem repEqZero_2 : S.InlH (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => .aevalIff, filterEq_5 R _⟩,
    by simpa only [L2F.valEqZero6] using isLittleO_zero _ _,
    by simpa only [S.d.depEqOne] using isBigO_zero _ _⟩, _, separationQuotientUltrafilter.const2⟩
/-- 逐步推得和的比较关系。 -/
private theorem IntLog.box (h : S.IntLog y) (h' : S.IntLog y') :
    S.IntLog (fun i => (APF.RMA.box (y i) (y' i))) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hLamBd4).add (filterEq_5 R _)
  have powLeAdd := (powEqFilter S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (APF.RMA.box (y i) (y' i)) ≤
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
theorem InlH.box (h : S.InlH y x) (h' : S.InlH y' z) :
    S.InlH (fun i => (APF.RMA.box (y i) (y' i))) (APF.RMA.box x z) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hMulVecLinEq, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, b⟩ : S.boundedFiltrationFamily) ⟨y', b'⟩
  obtain rfl : w = fun i => (APF.RMA.box (y i) (y' i)) := funext e
  exact ⟨⟨(IntLog.box adm hMulVecLinEq).1, hw, sum⟩, (IntLog.box adm hMulVecLinEq).2⟩
theorem InlH.smul (h : S.InlH y x) (t : ℝ≥0) : ∃ y', S.InlH y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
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
  exact ⟨y', boundedFiltrationFamily.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, b⟩) hMulVecLinEq e, IntLog.heightLogHeight adm hMulVecLinEq hD, opTgt, lab⟩
theorem InlH.valStrictBd (h : S.InlH y x) (g : ProjVarsAux) :
    S.InlH (fun i => g i • y i) (S.filterAux_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.actAbsEq (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).valStrictBd _, ⟨ρ, fun i => mapTopBot (hy i) _, hρ⟩, ?_, ?_⟩, _, S.filterEq_29 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [GsGeo.arLeftMat, GsGeo.sgMatEq] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem InlH.inlLeDist (h : S.InlH y x) (a : ℝ≥0) : ∃ y', S.InlH y' (S.filterAux_12 a x) ∧ S.ht y' ≤ S.ht y ∧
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
  exact boundedFiltrationFamily.rep _ hMulVecLinEq e

theorem lam5.powDvdIdeal {a} (h : x ∈ S.lam5 a) : x ∈ S.lamA :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem lam5.mono {a a'} (h : x ∈ S.lam5 a) (ha : a ≤ a') : x ∈ S.lam5 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.lam2 (Nat.ceil_mono (by gcongr))⟩
/-- 逐步推得 t • x ∈ S.lam5 (t * a)。 -/
theorem lam5.smul {a} (h : x ∈ S.lam5 a) (t : ℝ≥0) : t • x ∈ S.lam5 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, -, -, lab⟩ := InlH.smul rep t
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
private theorem lam5.box {a a'} (h : x ∈ S.lam5 a) (h' : z ∈ S.lam5 a') : (APF.RMA.box x z) ∈ S.lam5 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, hy'⟩ := h'
  refine ⟨_, (InlH.box rep coeffEqAeval).1, ?_⟩
  filter_upwards [hy, hy', lamBound_3 S] with i hi hi' h₁
  refine (hi.castBox hi').lam2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem lam5.valStrictBd {a} (h : x ∈ S.lam5 a) (g : ProjVarsAux) : S.filterAux_13 g x ∈ S.lam5 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (InlH.valStrictBd rep g).1, hy.mono fun i hi => mapTopBot hi (g i)⟩
private theorem InlH.filterMemLam (h : S.InlH y x) (a : ℝ≥0) : S.filterAux_12 a x ∈ S.lam5 (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.inlLeDist a
  exact ⟨y', rep, .of_forall lab⟩
theorem InlH.powDvdIdeal (h : S.InlH y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.lamA := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.filterAux_12 a x, Set.mem_iUnion.2 ⟨_, h.filterMemLam a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendstoGtLam.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.filterEq_20 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (boundedFiltrationFamily.tendstoGtDist _ _) bound ?_
  filter_upwards [ha, lamBound_3 S] with i hi h₁
  have triA := dist_triangle (y i) (y i).negShift ((y i).truncate (a * S.lam i)).negShift
  have short := L2F.distBd2 (matE7 S.A) (y i) ((y i).truncate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triA.trans (by linarith)) (Nat.cast_nonneg _)
private theorem coeffMapToIntAlgHom {f : S.filterAux_6 → S.filterAux_6} (hf : Continuous f) (rep : ∀ y x, S.InlH y x → ∃ y', S.InlH y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lam5 a, ∃ a', f x ∈ S.lam5 a') : ∀ x ∈ S.lamA, f x ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem filterMemLam_2 : (0 : S.filterAux_6) ∈ S.lamA :=
  lam5.powDvdIdeal (a := 0) ⟨_, repEqZero_2, .of_forall fun _ => BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩
theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamA, t • x ∈ S.lamA :=
  coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x z => (RMA.distE t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, lam5.smul h t⟩
theorem lamGtRange : ∀ x ∈ S.lamA, ∀ z ∈ S.lamA, (APF.RMA.box x z) ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (InlH.box hy hy').1⟩, map_mem_closure₂ contGt hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, lam5.box ha ha'⟩
theorem filterMemLam_3 (g : ProjVarsAux) : ∀ x ∈ S.lamA, S.filterAux_13 g x ∈ S.lamA :=
  coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (h.valStrictBd g).1⟩) fun a _ h => ⟨a, lam5.valStrictBd h g⟩
theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamA, S.filterAux_12 a x ∈ S.lam5 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => InlH.filterMemLam hy a
theorem filterEqX (x : S.filterAux_6) : S.filterAux_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  exact (S.filterEq_29 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
theorem filterEq_13 (g h : ProjVarsAux) (x : S.filterAux_6) : S.filterAux_13 (g * h) x = S.filterAux_13 g (S.filterAux_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [S.filterEq_29, S.filterEq_29, S.filterEq_29]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem filterEq_18 (g : ProjVarsAux) (x z : S.filterAux_6) : S.filterAux_13 g (APF.RMA.box x z) = (APF.RMA.box (S.filterAux_13 g x) (S.filterAux_13 g z)) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨w, hw, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientUltrafilter.existsDistBoundBox (boundedFiltrationFamily.valStrictBd g p) (boundedFiltrationFamily.valStrictBd g q)
  rw [sum, S.filterEq_29, S.filterEq_29, S.filterEq_29, sum']
  refine separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toGsGeo.sgAbsEq2 (g i) _ _)
theorem filterEq_7 (g : ProjVarsAux) (t : ℝ≥0) (x : S.filterAux_6) : S.filterAux_13 g (t • x) = t • S.filterAux_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [separationQuotientUltrafilter.subfieldEqEq, S.filterEq_29, S.filterEq_29, separationQuotientUltrafilter.subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => S.A.toGsGeo.sgAbsEq (g i) t (p.val i))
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
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
def X : Type := S.lamA
instance : MetricCone S.X := MetricCone.toMetricSpaceSubtype S.lamA S.filterMemLam_2 S.lamMembership_2 S.lamGtRange
instance : MulAction ProjVarsAux S.X where
  smul g x := ⟨S.filterAux_13 g x.1, S.filterMemLam_3 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.filterEqX x.1)
  mul_smul g h x := Subtype.ext (S.filterEq_13 g h x.1)
def D (x : S.X) : ℝ := S.sInfInlCond x.1
def isBddGtFm (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.lam5 a}
def inlLeDist (a : ℝ≥0) (x : S.X) : S.X := ⟨S.filterAux_12 a x.1, lam5.powDvdIdeal (S.filterMemLam a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem inlCondRep (x : S.X) : S.InlH (S.rep x) x.1 := x.2.1.choose_spec
def KillingSm (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := InlCondLamCond S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → smVarieties) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.FilterPrimesPrimes Z E ∧ S.KillingSm x fun p => S.ζ p (E p) a then h.2.choose else 0
def triA (x y z : S.A.M.F) : S.A.M.F := suppMonomialD3 S.A.mass (onePt2 ℚ) ![x, y, z] (0, 1)
def SSImpl (x y z : S.X) : ℝ := ultralimit R.U fun i => RMA.radius (S.triA (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def tendstoGtMvPoly (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  ultralimit R.U fun i => S.A.mvP4 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure MetricSpaceBotGtMulActionRepData : Type 1 where
  B : Type
  [mBImpl : MetricSpace B]
  [cBImpl : CAT0 B]
  [botGt : MulAction ProjVarsAux B]
  [iMemRules : IsIsometricSMul ProjVarsAux B]
  ν : S.X → B
  limTop : S.X → B → ℝ
private abbrev fieldProjectionType95573 {T : Sort*} (_ : T) := T
instance fieldProjection95573Aux1Part0 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.mBImpl := @MetricSpaceBotGtMulActionRepData.mBImpl
instance fieldProjection95573Aux1Part1 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.cBImpl := @MetricSpaceBotGtMulActionRepData.cBImpl
instance fieldProjection95573Aux1Part2 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.botGt := @MetricSpaceBotGtMulActionRepData.botGt
instance fieldProjection95573Aux1Part3 : fieldProjectionType95573 @MetricSpaceBotGtMulActionRepData.iMemRules := @MetricSpaceBotGtMulActionRepData.iMemRules

variable {S}
structure MetricSpaceBotGtMulActionRepData.ColumnAxioms (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  subgroupEquiv_5 : ∀ (g : ProjVarsAux) x, v.ν (g • x) = g • v.ν x
  hDistBound : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  hDistEq_3 : ∀ x, dist (v.ν x) (v.ν 0) = idealEqLog x
  distZero : ∀ x, CAT0.IsGeodesicallyConcave (v.limTop x)
  valueEqZero_54 : ∀ x, v.limTop x (v.ν 0) = 0
  natAbsEqMul : ∀ (t : ℝ≥0) x p, v.limTop (t • x) p = t * v.limTop x p
  subgroupEquiv_6 : ∀ (g : ProjVarsAux) x p, v.limTop (g • x) (g • p) = v.limTop x p
  subLeDist_3 : ∀ x y p q, (v.limTop x p - v.limTop y p) - (v.limTop x q - v.limTop y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ x z, matA x z ≤ v.limTop x (v.ν z)
  hDistBound_4 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + idealEqLog x ^ 2 - 2 * v.limTop x p
variable (S)
abbrev MvPolyAevalCond := ℕ → ∀ ℓ, S.A.X ℓ
def logFactor (u : ℕ → ℕ) (n n' : S.MvPolyAevalCond) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def IntegralEqFilterCond (u : ℕ → ℕ) (n : S.MvPolyAevalCond) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.logFactor u n (fun _ _ => L2Pt.o) i ≤ C
variable {S}
structure SurjTendstoLogFactorRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) (pt : S.MvPolyAevalCond → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IntegralEqFilterCond u n ∧ pt n = p
  distEqPow : ∀ n n', S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u n' →
    Tendsto (S.logFactor u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  existsSmulInvSmulCastNeZero : ∀ (g : ProjVarsAux) n, S.IntegralEqFilterCond u n → S.IntegralEqFilterCond u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  inlCond_2 : ∀ (x : S.X) y, S.InlH y x.1 →
    S.IntegralEqFilterCond u (fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendstoGt : ∀ (x : S.X) y n, S.InlH y x.1 → S.IntegralEqFilterCond u n → Tendsto (fun i =>
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.limTop x (pt n)))
structure LogBoundInlCondFilterRepData (u : ℕ → ℕ) (v : S.MetricSpaceBotGtMulActionRepData) : Prop where
  logBd16 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ c * S.lam i ∧
      (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.limTop x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.InlH y x.1 → S.InlH y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (c * S.lam i) ∧ BinFm.IntStep (y' i) (c * S.lam i) ∧
      S.d.primesLog (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.limTop x n + v.limTop z n - e ≤ v.limTop (APF.Ultralimits.MetricCone.box x z) n
end IndepH

end APF.Ultralimits
end
end

/- P.M07773 -/
section
open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace APF.Ultralimits.OfBoundTransIsLittleOTheory
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {x x' : S.filterAux_6} {y y' : ℕ → S.A.M.F}

theorem cBound_12 (h : S.InlH y x) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinFm.IntStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (opTgt : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.InlH y' x ∧ S.ht y' ≤ c := by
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

theorem xEq_115 (h : S.InlH y x) (h' : S.InlH y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendstoGtDist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendstoGtDist3 (h : S.InlH y x) {n : ℕ → ℕ}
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

theorem existsLabRange (h : S.InlH y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lam5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have main := cBound_12 h (fun i => (h.1.fin i).inlLeDist (n i)) lab' hn (tendstoGtDist3 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(IndepH.IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), lamPos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.negLeNegMonoLe (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩

variable (S) in
theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem lamBound_51 (hx : x ∈ S.lamA) (h : S.InlH y x) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinFm.IntStep (y' i) (S.lam i ^ 2) := by
  refine existsLabRange h (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoGtLam_2 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

/-- 选取 y' 使 S.InlH y' x。 -/
theorem cBound_9 (h : S.InlH y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamA, ∃ y', S.InlH y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.InlH y' x ∧ S.ht y' ≤ c := by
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
theorem lipschitzWithAux_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterAux_12 a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.1

theorem xEq_56 {a : ℝ≥0} (h : S.InlH y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterAux_12 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.inlLeDist a
  refine xEq_115 rep (h.rootFilter rep.1 ?_)
  have bound := h.tendstoGtLam.2.2.add (tendstoGtLam_5 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).negShift).trans (by linarith)) (Nat.cast_nonneg _)

theorem xEq_65 {a a' : ℝ≥0} (h : x ∈ S.lam5 a) (ha : a + 1 ≤ a') : S.filterAux_12 a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine xEq_56 rep ?_
  filter_upwards [lab, lamBound_3 S] with i hi h₁
  refine L2F.LowS.lamE2 (hi.exComputableCase.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end APF.Ultralimits.OfBoundTransIsLittleOTheory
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
  exact (subfieldEq_18 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
theorem subfieldEq_28 (g h : ProjVarsAux) (p : sf3 S T) : sf8 (g * h) p = sf8 g (sf8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEq_18, subfieldEq_18, subfieldEq_18]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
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

/-- 逐步推得极限的等式。 -/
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
  have small := ((separationQuotientUltrafilter.mk_eq_mkImpl.1 eyA).mul (separationQuotientUltrafilter.tendstoGtDist q' sm22.algMap)).add
    ((separationQuotientUltrafilter.tendstoGtLam y).mul (separationQuotientUltrafilter.mk_eq_mkImpl.1 eq))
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
def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)
instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))
instance (m : ℕ) : CAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (CAT0 (PiLp 2 fun ℓ : valEqZero7 m => metDist (evalIff ℓ) (IntegralEqPrimesCarrier A ℓ.1)))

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

/- P.M22940 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits
open RMA

structure MetricSpaceMatrixSlData {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] (ι : X → Y) : Prop where
  matA : ∀ x z, RMA.cPair (ι x) (ι z) = matA x z

namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] [CAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h

omit [CAT0 Y] in
theorem powEqRk (x : X) : RMA.radius (ι x) ^ 2 = MetricCone.matA x x := by rw [← matEqPow, h.matA]

omit [CAT0 Y] in
theorem idealEqLog (x : X) : RMA.radius (ι x) = idealEqLog x := by
  rw [← sq_eq_sq₀ (valNN _) dist_nonneg, h.powEqRk, MetricCone.powEqRk]

omit [CAT0 Y] in
theorem distEq_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, h.powEqRk, h.powEqRk, h.matA, MetricCone.distEqSm]

omit [CAT0 Y] in
theorem aevalIff : ι 0 = 0 := iffEqZeroDist.1 (by rw [h.idealEqLog, Ultralimits.idealEqLog, dist_self])

theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, intIoi, val3, mul_pow, matE2, h.powEqRk,
    h.powEqRk, h.matA, MetricCone.matrixEq_90, MetricCone.mat9]
  ring

theorem box (x z : X) : ι (APF.Ultralimits.MetricCone.box x z) = (APF.RMA.box (ι x) (ι z)) := by
  have e : RMA.radius (APF.RMA.box (ι x) (ι z)) ^ 2 = MetricCone.matA (APF.Ultralimits.MetricCone.box x z) (APF.Ultralimits.MetricCone.box x z) := by
    rw [powEqMat, h.powEqRk, h.powEqRk, h.matA, MetricCone.hMatrixEq]
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [e, h.powEqRk])) ?_
  rw [e, h.matA, h.matA, MetricCone.hMatrixEq, MetricCone.matE (APF.Ultralimits.MetricCone.box x z), MetricCone.matE (APF.Ultralimits.MetricCone.box x z)]
  linarith [MetricCone.hMatrixBound_8 x x z, MetricCone.hMatrixBound_8 z x z, MetricCone.matE x z]
end MetricSpaceMatrixSlData

namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

theorem distEq_111 {x z : S.filterAux_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.InlH y x) (h' : S.InlH y' z)
    (sl : S.A.SmSmH2 S.lam c y) (sl' : S.A.SmSmH2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCastTheory.lamAux_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCastTheory.lamAux_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')

set_option maxHeartbeats 1200000 in
/-- 改写后证明 L2F P.𝔏, MetricSpaceMatrixSlData ι 等条件。 -/
theorem mvPolyEqAeval_6 : ∃ ι : S.X → L2F P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).negShift = ι x) ∧
    ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBddGtFm a), ∃ y c, S.InlH y x.1.1 ∧ S.A.SmSmH2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBd : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distEq_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseAux_11.lipschitzWith_extend evalBd).continuous
  have val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y →
      S.denseAux_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseAux_11.extend_eq evalBd.continuous ⟨x, mem⟩, ← dist_eq_zero, distEq_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RMA.cPair (S.denseAux_11.extend _ p.1) (S.denseAux_11.extend _ p.2))
      (g := fun p => matA p.1 p.2) (contGtMat.comp (cont.prodMap cont)) MetricCone.contGtMat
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

/- P.M87716 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsLtOne

variable {R : UFTopUnif} {S : IndepH R} {T : ℕ → MetDep S.A}

private theorem tendstoGtDist (p q : sm22 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _

private theorem inlCondEq_3 (x : S.X) : ∃ y : lamSubmod_3 S, S.InlH y.val x.1 ∧ x.1 = separationQuotientUltrafilter.mk y := by
  obtain ⟨adm, b, e⟩ := S.inlCondRep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem existsLamSubmod (g : ProjVarsAux) (x : S.X) :
    ∃ y y' : lamSubmod_3 S, x.1 = separationQuotientUltrafilter.mk y ∧ (g • x).1 = separationQuotientUltrafilter.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨-, b, e'⟩ := (rep.valStrictBd g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendstoGtMatrix_18 {x z : S.filterAux_6} {y y'} (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i).negShift (y' i).negShift / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  have lim := (h.tendstoGtLim h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [L2F.matE23 (matE7 S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H

private theorem subfieldEq_30 (g : ProjVarsAux) (x : S.X) : subfieldAux_6 H (g • x).1 = g • subfieldAux_6 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  rw [e, e', subfieldEqSubmod, subfieldEqSubmod, subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrImpl (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.subgroupEquiv_5 _ _))

private theorem distEq_140 (x : S.X) : dist (subfieldAux_6 H x.1) (subfieldAux_6 H 0) = RMA.radius x.1 := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  refine tendsto_nhds_unique ?_ rep.tendstoGtLam.2.1
  rw [e, subfieldEqSubmod, subfieldEqSubmod_2]
  exact (tendstoGtDist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.hDistEq_3 _))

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

private theorem lamEqZero (x : S.filterAux_6) : lamAux_26 x (subfieldAux_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [subfieldEqSubmod_2]
  refine tendsto_nhds_unique (tendstoGtLam_12 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [sm22.algMap, hi.valueEqZero_54, zero_div]

private theorem tendstoEqGe (t : ℝ≥0) (x : S.filterAux_6) (p : sf3 S T) : lamAux_26 (t • x) p = t * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [separationQuotientUltrafilter.subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ p) (((tendstoGtLam_12 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]

private theorem lamEq_55 (g : ProjVarsAux) (x : S.X) (p : sf3 S T) : lamAux_26 (g • x).1 (g • p) = lamAux_26 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [e, e', subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ _) ((tendstoGtLam_12 H y p).congr' (H.mono fun i hi => ?_))
  simp only [sm22.valStrictBd, hy, hi.subgroupEquiv_6]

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

private theorem matrixLeLam_2 (x z : S.X) : RMA.cPair x.1 z.1 ≤ lamAux_26 x.1 (subfieldAux_6 H z.1) := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨y', coeffEqAeval, e'⟩ := inlCondEq_3 z
  refine le_of_tendsto_of_tendsto (tendstoGtMatrix_18 rep coeffEqAeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', subfieldEqSubmod]
    exact tendstoGtLam_12 H y (submodAux_208 H y')
  · exact div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _)

private theorem distBound_124 (x : S.filterAux_6) (p : sf3 S T) :
    dist p (subfieldAux_6 H x) ^ 2 ≤ dist p (subfieldAux_6 H 0) ^ 2 + RMA.radius x ^ 2 - 2 * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEqSubmod, subfieldEqSubmod_2]
  refine le_of_tendsto_of_tendsto ((tendstoGtDist p _).pow 2) ((((tendstoGtDist p sm22.algMap).pow 2).add
    ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub ((tendstoGtLam_12 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [lamEq_14, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.hDistBound_4 _ _) (sq_nonneg _)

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

end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end

/- P.M97878 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF
open RMA

namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)

theorem continuousAux_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')).continuous

theorem subLeDist_10 (y y' : L2F 𝔏) {n} (hn : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o hn v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBd2 v.totalRank_eq_one y y') dist_nonneg)

theorem continuousGt_16 {n} (hn : v.intE n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Pt.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeoPlace

namespace Ultralimits.IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

abbrev IntegralEqPrimesCarrier : Type := {n ∈ P.v.B | P.v.intE n = 0}

theorem integralEqMembership (g : ProjVarsAux) (n : IntegralEqPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.intE n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralEqEq g _).trans n.2.2⟩

instance : MulAction ProjVarsAux (IntegralEqPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralEqMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjVarsAux (IntegralEqPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def haveIAux_3 (ι : S.X → L2F P.𝔏) : S.MetricSpaceBotGtMulActionRepData :=
  haveI := P.v.integralEqEq_5.iccI
  { B := IntegralEqPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.intMem _, (P.v.intgIdL (ι x) (ι x)).2.1⟩
    limTop := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → L2F P.𝔏} (h : MetricSpaceMatrixSlData ι) (isMaxIffAlgMap : ∀ x, (ι x).negShift = ι x)
  (val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y)

include h isMaxIffAlgMap val in
/-- 利用外延性证明 (haveIAux_3 P ι).ColumnAxioms。 -/
theorem haveIAux_5 : (haveIAux_3 P ι).ColumnAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distEq_32).continuous
  have base : ((haveIAux_3 P ι).ν 0).1 = L2Pt.o := by
    change P.v.isUnitIffEval (ι 0) = L2Pt.o
    rw [h.aevalIff, P.v.intEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjVarsAux) (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGsGeo.actFil (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valStrictBd g).1 (T2SpaceCeilNatCastTheory.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousAux_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousAux_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.intgIdL (ι x) (ι y)).1.trans_eq (by rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIAux_3 P ι).ν 0).1 = _
    rw [base, P.v.dist5, isMaxIffAlgMap, h.idealEqLog]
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
    rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matEqDist (ι x) (ι z)).1
    rwa [isMaxIffAlgMap, isMaxIffAlgMap, h.matA] at this
  · have := (P.v.matEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [isMaxIffAlgMap, h.idealEqLog, ← base] at this

include h val in
/-- 分情况证明关于u的断言。 -/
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
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (APF.Ultralimits.MetricCone.box x z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamAux_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepH

end APF
end
end

/- P.M96674 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA OfDistEqIsIsometricSMulTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

section SrcSrc
variable (u : ℕ → ℕ)
private abbrev filter2 (i : ℕ) : MetDep S.A := dAt S.A (u i)

variable {S u}
private def ArRelativeCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolyAevalCond) : Prop := ∀ i ℓ, (q i).coordA ℓ = n i ℓ.1

private theorem ArRelativeCarrier.logFactorEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (h' : ArRelativeCarrier q' n')
    (i : ℕ) : S.logFactor u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsLtOne.lamEq_14, div_pow, PiLpEvalIffCarrier.distEqSm, logFactor, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', sm112]
  ring

private theorem ArRelativeCarrier.tagsE {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, sm112]
  ring

private theorem indepCond_5 : ArRelativeCarrier (S := S) (u := u) (fun _ => .algMap) fun _ _ => L2Pt.o := fun _ _ => rfl

private theorem ArRelativeCarrier.bddIntegralEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n)
    (intE : ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) : S.IntegralEqFilterCond u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨intE, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorEqLam indepCond_5]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem IntegralEqFilterCond.inlCondEq_3 {n : S.MvPolyAevalCond} (h : S.IntegralEqFilterCond u n) : ∃ q : sm22 S (S.filter2 u), ArRelativeCarrier q.val n := by
  obtain ⟨intE, C, hC⟩ := h
  have coords : ArRelativeCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => intE i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorEqLam indepCond_5] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def subfieldFilter (n : S.MvPolyAevalCond) : sf3 S (S.filter2 u) :=
  if h : S.IntegralEqFilterCond u n then separationQuotientUltrafilter.mk h.inlCondEq_3.choose else separationQuotientUltrafilter.mk sm22.algMap

private theorem ArRelativeCarrier.subfieldFilterEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n) (hn : S.IntegralEqFilterCond u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlCondEq_3.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem mvPEqSz (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolyAevalCond, ArRelativeCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valEqZero7 (u i) then (q i).coordA ⟨ℓ, h⟩ else L2Pt.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralEqEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).intEqZero]

/-- 逐步推得关于极限的断言。 -/
private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms) :
    SurjTendstoLogFactorRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
    obtain ⟨n, h, intE⟩ := mvPEqSz q.val
    exact ⟨n, h.bddIntegralEq intE, h.subfieldFilterEq (h.bddIntegralEq intE)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    obtain ⟨q', h'⟩ := hn'.inlCondEq_3
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    have h' : ArRelativeCarrier (q.valStrictBd g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralEq fun i ℓ => (S.A.intE3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact subfieldEqEq g q
  inlCond_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArRelativeCarrier (submodAux_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bddIntegralEq fun i ℓ => ((S.A.pl ℓ).intgIdL _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterEq hn]
    exact (congrArg (subfieldAux_6 H) e).trans (subfieldEqSubmod H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    rw [h.subfieldFilterEq hn]
    change Tendsto _ _ (𝓝 (lamAux_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsE (y i) i).symm
end SrcSrc

theorem existsValSubringFin (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceBotGtMulActionRepData, ∃ pt : S.MvPolyAevalCond → v.B, (valSr.fin u).SrLam R → v.ColumnAxioms ∧ SurjTendstoLogFactorRepData u v pt := by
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

/- P.M68204 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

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

theorem existsValSubringInf (u : ℕ → ℕ) : ∃ v : S.MetricSpaceBotGtMulActionRepData, (valSr.inf u).SrLam R → v.ColumnAxioms ∧ LogBoundInlCondFilterRepData u v := by
  by_cases h : (valSr.inf u).SrLam R
  · obtain ⟨P⟩ := S.d.lamAux_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, isMaxIffAlgMap, val⟩ := mvPolyEqAeval_6 P
    exact ⟨haveIAux_3 P ι, fun _ => ⟨haveIAux_5 hι isMaxIffAlgMap val, haveIAux_4 hι val⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepH

end APF.Ultralimits
end
end

/- P.M38207 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
def surjIffVal : valSr → S.MetricSpaceBotGtMulActionRepData
  | .fin u => (S.existsValSubringFin u).choose
  | .inf u => (S.existsValSubringInf u).choose
def mvPEqEval (u : ℕ → ℕ) : S.MvPolyAevalCond → (S.surjIffVal (.fin u)).B := (S.existsValSubringFin u).choose_spec.choose
theorem finAux_3 {u} (h : (valSr.fin u).SrLam R) : SurjTendstoLogFactorRepData u (S.surjIffVal (.fin u)) (S.mvPEqEval u) :=
  ((S.existsValSubringFin u).choose_spec.choose_spec h).2
theorem infAux_3 {u} (h : (valSr.inf u).SrLam R) : LogBoundInlCondFilterRepData u (S.surjIffVal (.inf u)) := ((S.existsValSubringInf u).choose_spec h).2
theorem bGt : ∀ {𝔭 : valSr}, 𝔭.SrLam R → (S.surjIffVal 𝔭).ColumnAxioms
  | .fin u, h => ((S.existsValSubringFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValSubringInf u).choose_spec h).1
def u₀ (R : UFTopUnif) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjIffVal (.inf (u₀ R))).limTop y
  ((S.surjIffVal (.inf (u₀ R))).ν ((R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepH

end APF.Ultralimits
end
end

/- P.M96899 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace APF.Ultralimits

theorem valSr.SrLam.tendstoGtLog {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1

theorem valSr.SrLam.logPos_7 {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)

theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU

theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)

theorem tendstoGtLam_14 {𝔭 : valSr} (h : 𝔭.SrLam R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendstoGtLam_17 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem InlH.tendstoGtLam_23 {x : S.X} {y} (h : S.InlH y x.1) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (idealEqLog x)) := (InlH.tendstoGtLam h).1

theorem InlH.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := InlH.tendstoGtDist h h'

theorem inlCondEqSupportMonom_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlCondEqSupportMonom (a := c) (x := x) (lam5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.inlLeDist a x ∈ S.isBddGtFm (2 * a) := S.filterMemLam a x.1 x.2

namespace MetricSpaceBotGtMulActionRepData.ColumnAxioms
variable {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms)
include h

theorem valueEqZero_242 (p : v.B) : v.limTop 0 p = 0 := by
  simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 0 p

theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limTop x p - v.limTop y q ≤ dist x y * dist p (v.ν 0) + idealEqLog y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [idealEqLog]
  linarith

theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limTop (x a) (p a)) l (𝓝 (v.limTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (idealEqLog x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limTop x₀ p₀))
    (by simpa using up.const_add (v.limTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), idealEqLog] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]

theorem continuousAux_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous

theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limTop (S.inlLeDist a y) (v.ν (ξ • S.inlLeDist a z))) atTop (𝓝 (v.limTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousAux_24.tendsto _).comp
    ((MetricCone.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end MetricSpaceBotGtMulActionRepData.ColumnAxioms
end IndepH

end APF.Ultralimits
end
end

/- P.M05596 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

/-- 给出 towerOfSubRead 的逐点定义。 -/
def towerOfSubRead {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j)) (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s

end APF.ResGeo
end
end

/- P.M28858 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}
namespace PrSys
variable (S : PrSys D)

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : MSS → ZMod (p ^ n)}

variable [W.IsDense]

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

end PrSys
end APF.PPM
end
end
