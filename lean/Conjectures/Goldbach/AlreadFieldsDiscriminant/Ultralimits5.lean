import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.GeneralPosition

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

/- P.M67495 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
open UFTopUnif
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
variable {r : ℕ} {𝔭 𝔮 : valSr} {u v w : ℕ → ℕ}
/-- 沿滤子验证finInf的上界。 -/
theorem multiplicityBound (hWeightedHomogeneousComponent : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogeneousComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valSr.finInf, valSr.u]
  | inf u => simpa [valSr.finInf] using one_le_two.trans hu
variable (W : DistGtValRingFilterDepth R a b c)
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTop
end

/- P.M27372 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonneg
open UFTopUnif
variable {R : UFTopUnif}
/-- 沿滤子验证大小关系。 -/
theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le
/-- 沿滤子验证大小关系。 -/
theorem filterAux_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IdxDiscrete.valuePos_18] with i hi hJA
  exact ((div_lt_div_iff_of_pos_right hJA).1 hi).le
/-- 由tEq_2推出R.FilterLogCond。 -/
theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCond f :=
  (tEq_2 (filterAux_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1
/-- 由线性关系推出R.BelowA。 -/
theorem belowGtExp {Y : smVarieties} (hY : R.MatDer Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowA Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCond.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterAux_36 (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_log hJA]
  exact Real.exp_le_exp.2 (by linarith)
/-- 化简后证明R.MesUnif。 -/
theorem indMono {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 0 < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : R.MesUnif (Z + Y) z := by
  have ind : R.ProdRealCond Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
    have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msA (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (msA (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtTop5 hz
/-- 由多项式不等式推出所需的u存在。 -/
theorem valEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valSr.inf u).SrLam R ∧ (valSr.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valSr.inf u).depth R = s := by
    refine UFTopUnif.limsupReal
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
      refine div_le_div_of_nonneg_right ?_ hJA.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJA.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJA)
  · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJA.le]
/-- 取对数定义zModGtSub。 -/
noncomputable def zModGtSub (R : UFTopUnif) (𝔭 : valSr) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))
variable {𝔭 : valSr} {z : ℕ → ℝ}
/-- 逐点验证zModGtSub恒等式。 -/
theorem zEq_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]
/-- 化简后证明Tendsto。 -/
private theorem tendstoGtLog2 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valSr.depth] using
    hWeightedHomogeneousComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTop.tendstoGtLog_16.const_mul k)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtFilter_2 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hz : R.FilterLogCond z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtTop5.sub ((tendstoGtLog2 hWeightedHomogeneousComponent 5).const_mul (α : ℝ))
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 由线性关系推出DepLamCond。 -/
theorem univA (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCond z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) : W.toLocalGeometry.DepLamCond 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logLeRk2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCond (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogeneousComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univAux_8 hn hWeightedHomogeneousComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterAux_36 (tendstoGtLog2 hWeightedHomogeneousComponent 1) (tendstoGtFilter_2 hWeightedHomogeneousComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTop.multiplicityBound hWeightedHomogeneousComponent, hWeightedHomogeneousComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJA
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJA (by norm_num)
end APF.Ultralimits.AsymptoticsMeasureRealNonneg
end

/- P.M01155 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {σ : Type} [Fintype σ]
/-- 由线性关系推出所需的τ存在。 -/
theorem boundLeMvPoly {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLocalGeometry.CharZeroInj, τ.bound ≤ ε ∧
      ∀ x, cPair x (W.K Z (elimAux_19 o t)) - ε * radius x ≤ τ.mvP4 x := by
  set M := radius (W.K Z (elimAux_19 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := DepthAsymptotics.powPos_3 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hValBd, mvP4⟩ := DepthAsymptotics.tNeZMod W h o ht (e := ε / 4) (by positivity) hvAux
  refine ⟨τ, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [LocalGeometry.CharZeroInj.bound, hValBd]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact DepthAsymptotics.powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · gcongr
    linarith
/-- 由线性关系推出cPair的上界。 -/
theorem distNonnegLeOfForallPosLeAddLe {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    (x : W.X) : cPair x (W.K Z (elimAux_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ radius x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, mvP4⟩ := W.boundLeMvPoly h o ht (ε := δ / (2 * radius x + 1)) (by positivity)
  have small : δ / (2 * radius x + 1) * (2 * radius x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M16581 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.PPM.FramesWeights
open Ultralimits Ultralimits.UFTopUnif
section Frames
variable {n : ℕ}
/-- 逐点验证column恒等式。 -/
theorem zEq_14 (Z : mat2 n → smVarieties) : column (0 : Pt unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [column]
/-- 定义该量的取值规则。 -/
def isTranscendenceBasisElim_2 (s : Finset (InrD n)) (y : Pt unifOnA) (Z : mat2 n → smVarieties) : mat2 n → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatId • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
/-- 逐点验证两项恒等式。 -/
theorem emptyEqZ (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]
/-- 逐点验证Finset.univ恒等式。 -/
theorem univEqFinrankEq_2 (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = column y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, column]
/-- 分情形证明insert恒等式。 -/
theorem insertEq_6 {s : Finset (InrD n)} {β : InrD n} (hβ : β ∉ s) (y : Pt unifOnA) (Z : mat2 n → smVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
/-- 用归纳法证明column。 -/
theorem finrankEqDep_3 {P : (mat2 n → smVarieties) → Prop} {y : Pt unifOnA} {Z : mat2 n → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) V)) : P (column y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
/-- 组合各分量定义matrixAux_388。 -/
def matrixAux_388 {A : Type} [CommRing A] (y : Pt A) : (mat2 n → A) →+ (mat2 n → A) where
  toFun := column y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [column]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [column, Pi.add_apply, smul_eq_mul]
      ring
    · rfl
/-- 逐点验证Function.Surjective。 -/
theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixAux_388 (n := n) y) := fun v =>
  ⟨column (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixAux_388, column]⟩
end Frames
section Weights
variable {n : ℕ}
/-- 化简后证明β.submatId恒等式。 -/
theorem iffCastSuccLtLast {β : InrD n} : β.submatId = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [InrD.submatId]
  · simpa [InrD.submatId] using (Fin.castSucc_lt_last l).ne
/-- 由exacts推出β.matDep的上界。 -/
theorem nBd2 (hn : 0 < n) (β : InrD n) : β.matDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]
/-- 取valIdL为⟨β.matDep, nBd2 hn β⟩。 -/
def valIdL (hn : 0 < n) (β : InrD n) : Fin n := ⟨β.matDep, nBd2 hn β⟩
/-- 按条件分段定义comapEqVal。 -/
def comapEqVal (s t : InrD n → ℝ≥0) (α : mat2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1
/-- 逐点验证wt恒等式。 -/
theorem depAux_40 (hn : 0 < n) (s t : InrD n → ℝ≥0) : wt s t = elimAux_19 (fun α => valIdL hn α.1) (comapEqVal s t) := by
  funext q
  simp [wt, elimAux_19, elim7, valIdL, comapEqVal, Fin.ext_iff]
/-- 化简后证明wt恒等式。 -/
theorem depEqElim (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, false), j) = elim7 (valIdL hn β) (s β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 化简后证明wt恒等式。 -/
theorem depEqElim_2 (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, true), j) = elim7 (valIdL hn β) (t β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 逐点验证和式恒等式。 -/
theorem depAux_22 (s s' t t' : InrD n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
/-- 逐点验证wt恒等式。 -/
theorem depAux_36 (ξ : ℝ≥0) (s t : InrD n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证wt恒等式。 -/
theorem depAux_38 (hn : 0 < n) {s t : InrD n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elim7] using congrFun h ((β, false), valIdL hn β)
  · simpa [depEqElim_2 hn, elim7] using congrFun h ((β, true), valIdL hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
/-- 分情形证明wt恒等式。 -/
theorem elimEq_20 (hn : 0 < n) {s : InrD n → ℝ≥0} (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elim7 (valIdL hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elim7]
  · simp [wt]
end Weights
/-- 逐点验证两项为零。 -/
theorem aEqZero_7 {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : LocalGeometry.GradedFam R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricCone.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄
variable {R : UFTopUnif}
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLog_26 : Tendsto (fun i => R.logA17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJA
  rw [mul_div_cancel_right₀ _ hJA.ne']
/-- 由tEq_2推出R.FilterLogCond等条件同时成立。 -/
theorem logEqZero : R.FilterLogCond R.logA17 ∧ R.logLeRk2 R.logA17 = 0 :=
  tEq_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26
/-- 沿滤子验证R.FilterLogCond等条件同时成立。 -/
theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCond (fun i => t * R.J i) ∧ R.logLeRk2 (fun i => t * R.J i) = t := by
  refine tEq_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rwa [div_le_iff₀ hJA] at hi
/-- 改写后证明Tendsto。 -/
theorem tendstoGtLog_4 {u : unifOnA} (h : R.FilterExp2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExp2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1
/-- 由div_atTop推出Tendsto。 -/
theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendstoFilter
/-- 借助单调性证明指数的上界。 -/
theorem expBound_21 {u : unifOnA} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logA17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteIco.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [← add_div, ← add_div, div_le_iff₀ hJA] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJA, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _
/-- 沿滤子验证R.MatDer。 -/
theorem filterUpwardsExpBound {X : smVarieties} (h : R.MesUnif X R.logA17) (c : ℤ) : R.MatDer ((c : unifOnA) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMono.belowAux_2 h.finEqRk _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
/-- 由expGt_4推出R.FilterRealCond。 -/
theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : γ ≠ α)
    (u : unifOnA) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((prodMes.map (Z α i)).prod (prodMes.map ((u • Z γ) i))) :=
  ProbabilityMeasurableId.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeA).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()
end APF.PPM.FramesWeights
end

/- P.M60476 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 由线性关系推出W.limTop的上界。 -/
theorem Top.logLeRk3 {W : LocalGeometry R} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {w Θ : W.X} (hw : W.Top 𝔭 w)
    (hD : W.D Θ = 0) (hi : 0 ≤ cPair w Θ) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) ≤ W.D x + cPair x Θ := by
  have upper : ∀ y, W.limTop 𝔭 y (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) - W.D y ≤ radius y * radius Θ := fun y => by
    have opTgt : dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) (W.ν 𝔭 w) ≤ radius Θ := by
      rw [dist_comm]
      exact (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (MetricCone.distBound_71 w Θ)
    linarith [W.lamLeDist hWeightedHomogeneousComponent y (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) (W.ν 𝔭 w), hw y,
      mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ radius y)]
  have lower : radius Θ ^ 2 ≤ W.limTop 𝔭 Θ (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) := by
    linarith [MetricCone.powEqRk Θ, MetricCone.hMatrixBound_8 Θ w Θ, W.matrixBound_9 𝔭 Θ ((APF.Ultralimits.MetricCone.box (w) (Θ))) hWeightedHomogeneousComponent, MetricCone.matE w Θ]
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (radius x ^ 2 / 2) fun ς pos _ => ?_
  have col := W.col (fun _ : Unit => 𝔭) (fun _ => W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ)))) Θ (ς • x) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise
  simp only [Fintype.sum_unique, hd, one_mul, hD, W.natAbsEqMul2, W.natAbsEqMul 𝔭 ς x _ hWeightedHomogeneousComponent] at col
  have box : radius ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))) ^ 2 = radius Θ ^ 2 + ς ^ 2 * radius x ^ 2 + 2 * (ς * cPair x Θ) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow, MetricCone.matE]
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
  linarith [upper ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))), sq_nonneg (radius ((APF.Ultralimits.MetricCone.box (Θ) (ς • x))) - radius Θ)]
/-- 整理多项式得距离恒等式。 -/
private theorem distEqMul_7 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : GradedFam R Z) (hc : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) (a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    dist (W.ν 𝔭 (W.K Z (a + s • b))) (W.ν 𝔭 (W.K Z (a + t • b))) = (t - s) * radius (W.K Z b) := by
  have nonneg : 0 ≤ ((t : ℝ) - s) * radius (W.K Z b) := mul_nonneg (sub_nonneg.2 hst) dist_nonneg
  rw [W.distEq_95 hWeightedHomogeneousComponent hc ⟨_, rfl⟩ ⟨_, rfl⟩, ← sq_eq_sq₀ dist_nonneg nonneg, mul_pow, MetricCone.powEqRk, W.distEqMin h, W.matrixEqMin h]
  simp only [Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- 清分母后证明W.SmMat3。 -/
theorem matrixPos_3 (hWeightedHomogeneousComponent : 𝔭.SrLam R) {Z : σ → smVarieties} (h : GradedFam R Z) (hc : W.ScalarColumnImageDepCond 𝔭 (Set.range (W.K Z))) (a b) :
    W.SmMat3 𝔭 (W.K Z a) (W.K Z b) := by
  intro x
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (W.limTop 𝔭 x (W.ν 𝔭 (W.K Z a)) - cPair x (W.K Z a)) fun ε pos le => ?_
  have mem : (ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨ε.coe_nonneg, le⟩
  have ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 pos).ne'
  have fueterPolyaConjectureStatement := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b (zero_le (a := ε⁻¹))
  have first := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b zero_le_one
  have second := W.distEqMul_7 hWeightedHomogeneousComponent h hc a b ((one_le_inv₀ pos).2 le)
  have geodesicPt := CAT0.pId mem (first.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
    (second.trans (by rw [fueterPolyaConjectureStatement]; push_cast; field_simp; ring)).le
  have parAux_4 := W.distZero 𝔭 x hWeightedHomogeneousComponent (W.ν 𝔭 (W.K Z (a + (0 : ℝ≥0) • b))) (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) ε mem
  rw [← geodesicPt, zero_smul, add_zero, one_smul, W.addEq_24 h a b] at parAux_4
  have signE : cPair x (W.K Z a) + (ε : ℝ)⁻¹ * cPair x (W.K Z b) ≤ W.limTop 𝔭 x (W.ν 𝔭 (W.K Z (a + ε⁻¹ • b))) := by
    refine le_trans ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogeneousComponent)
    rw [W.addEq_24 h, W.combEqFamEq h, ← NNReal.coe_inv, ← MetricCone.matrixEq_90]
    exact MetricCone.hMatrixBound_8 _ _ _
  have hMvPEqLeTrans := mul_le_mul_of_nonneg_left signE ε.coe_nonneg
  rw [mul_add, mul_inv_cancel_left₀ ne] at hMvPEqLeTrans
  linarith
end LocalGeometry
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {σ : Type} [Fintype σ] {𝔭 : valSr}
/-- 整理多项式得W.D恒等式。 -/
theorem matrixEq_245 (hn : 0 < R.n) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, (t α : ℝ) = R.logLeRk2 (z α)) {w : σ × Fin R.n → ℝ≥0} (hw : ∀ α j, o α < j → w (α, j) = 0 ∨ t α = 0) :
    W.D (W.K Z w) = cPair (W.K Z w) (W.K Z (elimAux_19 o t)) := by
  rw [W.sumEq_75 hn h, W.toLocalGeometry.matrixEqMin (.famAux_2 h)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eNNRealLeMetric, Finset.sum_mul, ← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (o α) (fun j' _ hj' => by simp [elimAux_19, elim7, hj']) (by simp)]
  simp only [elimAux_19, elim7, ite_true]
  rcases le_or_gt j (o α) with hj | hj
  · rw [min_eq_left (Fin.le_def.1 hj)]
    ring
  · rcases hw α j hj with e | e <;> simp [e]
/-- 由线性关系推出Top。 -/
theorem topAux_21 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ (t α : ℝ) = R.logLeRk2 (z α)) :
    W.toLocalGeometry.Top 𝔭 (W.K Z (elimAux_19 o t)) := by
  intro x
  have height := W.matrixEq_245 hn h o (fun α => (ht α).2) (w := elimAux_19 o t) fun α j hj => by simp [elimAux_19, elim7, hj.ne']
  set w := W.K Z (elimAux_19 o t) with hw
  have polyMvP2 : ∀ ς : ℝ≥0, W.D w + W.D (ς • x) - W.D ((APF.Ultralimits.MetricCone.box (w) (ς • x))) ≤ ς * (W.D x - cPair x w) := fun ς => by
    have low := W.distNonnegLeOfForallPosLeAddLe h o (fun α => ⟨(ht α).1, (ht α).2.le⟩) ((APF.Ultralimits.MetricCone.box (w) (ς • x)))
    have add := MetricCone.hMatrixBound_8 w w (ς • x)
    rw [MetricCone.matrixEq_90, MetricCone.matE w x, MetricCone.matE w ((APF.Ultralimits.MetricCone.box (w) (ς • x)))] at add
    rw [W.natAbsEqMul2, height]
    linarith
  have bound := W.toLocalGeometry.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent) Subsingleton.pairwise w x _
    (Eventually.of_forall polyMvP2) fun _ => 1
  rw [Fintype.sum_unique, one_smul, hd, one_mul, LocalGeometry.contEqFderiv, MetricCone.matE w x] at bound
  linarith
/-- 由线性关系推出距离的上界。 -/
private theorem distLeMul_78 (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (o : Fin R.n) {Z Y : smVarieties} {z}
    (hZImpl : R.MesUnif Z z) {ρ : ℕ} (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν 𝔭 (W.toLocalGeometry.elimAux_26 o ρ Z)) (W.ν 𝔭 (W.toLocalGeometry.elimAux_26 o ρ (Z + (𝔭.finInf ^ ρ) • Y))) ≤
      4 * (o : ℕ) * √W.toLocalGeometry.z2A :=
  W.toLocalGeometry.distLeMul_23 hWeightedHomogeneousComponent (W.univAux_4 hn hWeightedHomogeneousComponent hd) (AsymptoticsMeasureRealNonneg.univA W hn hWeightedHomogeneousComponent hd (hZImpl.2.1 ()) hρ) (AsymptoticsMeasureRealNonneg.zEq_31.symm ▸ hZImpl) hY hi
    (AsymptoticsMeasureRealNonneg.belowGtExp hb (AsymptoticsMeasureRealNonneg.tendstoGtFilter_2 hWeightedHomogeneousComponent (hZImpl.2.1 ()) ρ) (by linarith))
/-- 由线性关系推出距离的上界。 -/
private theorem distLeAdd_43 (hn : 0 < R.n) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) {r : ℝ≥0}
    (hd : r * (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z)
    (hZ' : R.MesUnif (Z + Y) z) {t : ℝ≥0} (htzCore : t ≤ R.logLeRk2 z) (hrtCore : 2 ≤ r * t) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    dist (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t (Z + Y))) (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t Z)) ≤
      (4 * (o : ℕ) + 6) * √W.toLocalGeometry.z2A := by
  have pos := hu.2.2 u rfl
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_add_of_le' (Nat.le_floor (n := 2) (a := (r * t : ℝ)) (by exact_mod_cast hrtCore))
  have low : (ρ : ℝ) + 2 ≤ r * t := by exact_mod_cast hρ ▸ Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t)
  have up : (r : ℝ) * t < ρ + 3 := by
    have := Nat.lt_floor_add_one (r * t : ℝ)
    rw [hρ] at this
    push_cast at this
    linarith
  have depth : (ρ + 1) * (valSr.inf u).depth R < R.logLeRk2 z := by
    calc (ρ + 1) * (valSr.inf u).depth R < r * t * (valSr.inf u).depth R := by gcongr; linarith
      _ = t := by rw [mul_right_comm, hd, one_mul]
      _ ≤ R.logLeRk2 z := htzCore
  have step := W.distLeMul_78 hn hu pos o hZImpl depth hY hi hb
  rw [valSr.finInf, one_pow, one_smul] at step
  have opTgt : ∀ {X}, R.MesUnif X z → dist (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t X))
      (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ X)) ≤ 3 * √W.toLocalGeometry.z2A := fun {X} hX => by
    refine (W.hDistBound _ _ _ hu).trans ?_
    rw [← W.toLocalGeometry.mulEq_332 hX, ← mul_one (r * t), ← mul_one (ρ : ℝ≥0), W.toLocalGeometry.mulEq_332 hX,
      W.toLocalGeometry.mulEq_332 hX ρ, MetricCone.distEq_41]
    refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (by simpa using W.toLocalGeometry.mulBoundAux_40 hX 1) dist_nonneg (by norm_num) <;>
      push_cast <;> linarith
  have sum := dist_triangle4_right (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t (Z + Y)))
    (W.ν (.inf u) (r • W.toLocalGeometry.elimAux_26 o t Z)) (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ (Z + Y)))
    (W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o ρ Z))
  rw [dist_comm] at step
  linarith [opTgt hZImpl, opTgt hZ']
/-- 清分母后证明和式恒等式。 -/
theorem infEq_2 (hn : 0 < R.n) (hs : W.toLocalGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R)
    (hd : (valSr.inf u).depth R = 1) (o : Fin R.n) {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) {t : ℝ≥0} (ht : 0 < t)
    (htzCore : t ≤ R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o t (Z + Y)) = W.ν (.inf u) (W.toLocalGeometry.elimAux_26 o t Z) := by
  have ht' : (0 : ℝ) < t := ht
  have hZ' := AsymptoticsMeasureRealNonneg.indMono hZImpl (ht'.trans_le htzCore) hY hi hb
  have norm : radius (W.toLocalGeometry.elimAux_26 o t (Z + Y)) = radius (W.toLocalGeometry.elimAux_26 o t Z) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, W.toLocalGeometry.powEq_73 hZ', W.toLocalGeometry.powEq_73 hZImpl]
  refine W.toLocalGeometry.distLeAntisymmEq hu norm ?_
  rw [← norm]
  set x := W.toLocalGeometry.elimAux_26 o t (Z + Y) with hx
  set C := (4 * (o : ℕ) + 6) * √W.toLocalGeometry.z2A with hC
  refine AsymptoticsMeasureRealNonneg.xLeY_5 (t / 2 * (radius x * C)) fun ε pos le => ?_
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨v, hvAux, natBd⟩ := AsymptoticsMeasureRealNonneg.valEqS (R := R) (s := ε * t / 2) (by positivity)
  set r : ℝ≥0 := 2 / (ε * t) with hr
  have inv : r * (valSr.inf v).depth R = 1 := by
    rw [natBd, hr]
    push_cast
    field_simp
  have largeAux : 2 ≤ r * t := by
    rw [hr, div_mul_eq_mul_div, mul_div_mul_right _ _ ht.ne', le_div_iff₀ pos]
    exact mul_le_of_le_one_right zero_le_two le
  have opTgt := W.distLeAdd_43 hn hvAux inv o hZImpl hZ' htzCore largeAux hY hi hb
  have evalBd := W.toLocalGeometry.lamLeDist hvAux x (W.ν _ (r • x)) (W.ν _ (r • W.toLocalGeometry.elimAux_26 o t Z))
  rw [W.toLocalGeometry.powEq_77 hvAux] at evalBd
  have low : r * radius x ^ 2 - radius x * C ≤ W.limTop _ x (W.ν (.inf v) (r • W.toLocalGeometry.elimAux_26 o t Z)) := by
    linarith [mul_le_mul_of_nonneg_left opTgt (dist_nonneg : 0 ≤ radius x)]
  have scale := hs v u r 1 x (W.toLocalGeometry.elimAux_26 o t Z) hvAux hu (by rw [inv, hd, mul_one, NNReal.coe_one])
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_left low (hvAux.2.2 v rfl).le
  rw [scale, hd, one_mul, one_smul, mul_sub, ← mul_assoc, mul_comm _ (r : ℝ), inv, natBd] at optionEquivLeftNeAeval
  linarith
/-- 由线性关系推出系数恒等式。 -/
theorem finEq_3 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R) {o : Fin R.n} (ho : (o : ℕ) = 0)
    {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 2 * (valSr.fin u).depth R < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) :
    W.ν (.fin u) (W.toLocalGeometry.elimAux_26 o 1 (Z + coeffEqSupp u • Y)) = W.ν (.fin u) (W.toLocalGeometry.elimAux_26 o 1 Z) := by
  have step := W.distLeMul_78 o.pos hu hd o hZImpl (ρ := 1) (by push_cast; linarith) hY hi hb
  rw [ho, valSr.finInf, pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul] at step
  exact (dist_le_zero.1 step).symm
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M87873 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {M : FMS.{0} ℚ} {a c : ℕ}
/-- 改写后证明RMA.radius的上界。 -/
private theorem lowPowBoundLe (hM : M.mass = 1) {z : M.F} {ρ : ℕ} (h : BinFm.IntStep z ρ) : RMA.radius z ≤ ρ := by
  obtain ⟨-, low, high⟩ := suppMonomialIff.2 h
  have sq := L2F.powBd60 low high
  rw [show APF.totalRank (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (valNN z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq
/-- 由det构造castEqV。 -/
def castEqV (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, BinFm.IntStep (z v) (ρ v)) :
    BinFm.Data M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_point_ne v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h
variable (ha : 0 < a) (hac : a < c)
/-- 逐点验证castEqV恒等式。 -/
theorem finCasesGt_3 (z : Fin 4 → M.F) (ρ h) : (fun v => (castEqV ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl
/-- 化简后证明castEqV。 -/
theorem finCasesSupportMonomial (z : Fin 4 → M.F) (ρ h) : (castEqV ha hac z ρ h).saMvP (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [BinFm.Data.degNeEval, castEqV, this.ne']
/-- 逐点验证RMA.radius的上界。 -/
theorem onePointBound (hM : M.mass = 1) {z₀ z₁ existsEqNegOfNatSmul y : M.F} (ρ) (h : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (ρ v)) :
    RMA.radius ((castEqV ha hac _ ρ h).rHBd (1, -1)) ≤
      RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have rangeInt : ∀ v : Fin 3, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have rev3 : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, BinFm.IntStep.aevalIff.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := equivFinE (injectiveOnePoint (K := ℚ)) rangeInt
  have drop : (castEqV ha hac _ ρ rev3).saturatedFil.fiber (1, -1) = D.saturatedFil.fiber (1, -1) := by
    have e := BinFm.natAbs4 D (castEqV ha hac _ ρ rev3) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [castEqV, onePt2, BinFm.toZeroMat]
    · rw [hz]
      fin_cases v <;> simp [castEqV]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : RMA.radius (D.saturatedFil.fiber (1, -1)) = RMA.radius (suppMonomialD3 hM (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) := by
    have e : suppMonomialD3 hM (onePt2 ℚ) D.z (1, -1) = D.saturatedFil.fiber (1, -1) := suppMonomialEq hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact dataEqHsEq hM injectiveOnePoint (fun v => ⟨_, rangeInt v⟩) p0 (by simp)
  have evalBd := BinFm.distBd11 (castEqV ha hac _ ρ h) (castEqV ha hac _ ρ rev3) rfl (1, -1) p0
  rw [drop, BinFm.Data.stepVarEq _ (finCasesSupportMonomial ha hac _ ρ h)] at evalBd
  have sum : ∑ v, dist (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![z₀, z₁, existsEqNegOfNatSmul, 0] v) = RMA.radius y := by
    simp [Fin.sum_univ_four, RMA.radius]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left evalBd _)
/-- 化简后证明BinFm.IntStep。 -/
theorem supportMonomial_32 (z : Fin 4 → M.F) (ρ h) :
    BinFm.IntStep ((castEqV ha hac z ρ h).rHBd (1, -1)) (∑ v, ρ v) :=
  BinFm.Data.stepVarEq _ (finCasesSupportMonomial ha hac z ρ h) ▸ (castEqV ha hac z ρ h).oneInfty (by simp)
/-- 由线性关系推出所需的h'存在。 -/
theorem supportMonomialLeSupp {A : AGG} {d : ArakDeg A} {C : ℝ} (hubAux : d.SuppMonomialH C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ existsEqNegOfNatSmul y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneBound_25 : 1 ≤ ρ₀) (hSizeLePow : 1 ≤ ρ₁)
    (fin : ∀ v, A.IsFinGenerated (![z₀, z₁, existsEqNegOfNatSmul, y] v)) (int : ∀ v, BinFm.IntStep (![z₀, z₁, existsEqNegOfNatSmul, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : AGG.CharZeroInj A) : ∃ h' : A.M.F, A.IsFinGenerated h' ∧ BinFm.IntStep h' (3 * ρ₀ + ρ₁) ∧
      RMA.radius h'.negShift ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.suppLog ν y + A.mvP4 a y z₀ + A.mvP4 b y z₁ + A.mvP4 c y existsEqNegOfNatSmul + d.logBd16 y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (RMA.radius y.negShift * (RMA.radius (suppMonomialD3 A.mass (onePt2 ℚ) ![z₀, z₁, existsEqNegOfNatSmul] (0, 1)) + RMA.radius y) +
          9 * ρ₁ ^ 2) + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - d.suppLog ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, isRelBind⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have lab := range ▸ supportMonomial_32 ha hac _ _ int
  have negShift := L2F.rBd2 (L := A.M.Sub Unit) A.mass ((castEqV ha hac _ _ int).rHBd (1, -1))
  refine ⟨_, AGG.imSubset _ fin _, lab, negShift.trans (lowPowBoundLe A.mass lab), fun hν => ?_⟩
  have ub := hubAux a b c (castEqV ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc isRelBind hOneBound_25 hSizeLePow fin rfl (finCasesGt_3 ha hac _ _ int) hν
  rw [show (castEqV ha hac _ _ int).sumR = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (negShift.trans (onePointBound ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (valNN y.negShift))
  refine ub.trans ?_
  change _ * RMA.radius y.negShift * _ + _ + (d.suppLog ν z₀ + d.suppLog ν z₁ + d.suppLog ν existsEqNegOfNatSmul) - _ + _ ≤ _
  linarith
end APF.Ultralimits
end
end

/- P.M07202 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits FramesWeights
/-- 定义zMembership_2的取值规则。 -/
def zMembership_2 (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : mat2 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.submatId * R.J i
  | (_, true) => R.logA17
variable {R : UFTopUnif} {τ : Fin 7 → ℝ≥0} {Z : mat2 R.n → smVarieties} {y : Pt unifOnA}
/-- 由exacts推出R.FilterLogCond等条件同时成立。 -/
private theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 R.n) :
    R.FilterLogCond (zMembership_2 R τ α) ∧ R.logLeRk2 (zMembership_2 R τ α) = comapEqVal (fun β => τ β.submatId) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ β.submatId).1 (hτ β.submatId).2, logEqZero]
/-- 由hZImpl推出所需的Z存在。 -/
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.LocMeasureCond_2 Z (zMembership_2 R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 hτ α).1
  exact ⟨Z, hZImpl⟩
/-- 由UFTopUnif.cGt推出IntLog。 -/
theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : Pt ℤ) : IntLog R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (hτ l)
/-- 由transLtGt推出IntLog。 -/
theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : IntLog R τ 0 := transLtGt hτ 0
/-- 化简后证明R.LocMeasureCond_2。 -/
private theorem depAux_69 (hy : IntLog R τ y) {V : mat2 R.n → smVarieties} (h : R.LocMeasureCond_2 V (zMembership_2 R τ)) (β : InrD R.n) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMono.mvPDvdEval (β, false) (β, true) (y β.submatId) V) (zMembership_2 R τ) :=
  MeasureRealNonnegMeasureRealMono.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy β.submatId).1) (hy β.submatId).2)
/-- 由finrankEqDep_3推出R.LocMeasureCond_2。 -/
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y) : R.LocMeasureCond_2 (column y Z) (zMembership_2 R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ)) h fun _ β hV => depAux_69 hy hV β
/-- 逐点验证R.FilterPrimesPrimes。 -/
theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) : R.FilterPrimesPrimes (column y Z) fun p => column (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := column y Z) (fun p => matrixAux_388 (rkBd p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjectiveDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matrixAux_388, column, rkBd]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 取该量为W.K (column y Z) (wt s t)。 -/
def existsFiniteDimensionalFinrank (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : W.X := W.K (column y Z) (wt s t)
/-- 逐点定义submatrixEq_2。 -/
def submatrixEq_2 (τ : Fin 7 → ℝ≥0) (Z : mat2 R.n → smVarieties) (y : Pt unifOnA) : W.X := existsFiniteDimensionalFinrank W Z y (fun β => τ β.submatId) 0
variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (zMembership_2 R τ)) (hy : IntLog R τ y)
include hn hτ h
section
include hy
/-- 改写后证明秩恒等式。 -/
theorem depEq_26 (s s' t t' : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t')) := by
  rw [existsFiniteDimensionalFinrank, depAux_22, W.toLocalGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank]
/-- 改写后证明秩恒等式。 -/
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : existsFiniteDimensionalFinrank W Z y (ξ • s) (ξ • t) = ξ • existsFiniteDimensionalFinrank W Z y s t := by
  rw [existsFiniteDimensionalFinrank, depAux_36, W.toLocalGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), existsFiniteDimensionalFinrank]
/-- 改写后证明秩恒等式。 -/
theorem depIff_2 {s t : InrD R.n → ℝ≥0} : existsFiniteDimensionalFinrank W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hn]
  refine ⟨aEqZero_7 W.toLocalGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [existsFiniteDimensionalFinrank, e, W.toLocalGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
/-- 改写后证明秩恒等式。 -/
theorem depEq_20 {s t : InrD R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : existsFiniteDimensionalFinrank W Z y s t = existsFiniteDimensionalFinrank W Z 0 s t := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMono.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y β.submatId) (wt s t) (by simp) (LocalGeometry.GradedFam.famAux_2 hV).1 hV.cardCompTendsto
      (UFTopUnif.cGt 1) (hy β.submatId).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hn, depEqElim_2 hn] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
/-- 改写后证明秩恒等式。 -/
theorem depEq_21 (s t : InrD R.n → ℝ≥0) : W.D (existsFiniteDimensionalFinrank W Z y s t) = cPair (existsFiniteDimensionalFinrank W Z y s t) (submatrixEq_2 W τ Z y) := by
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, depAux_40 hn (fun β => τ β.submatId) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hn]
  exact ite_eq_right hj.ne'
/-- 改写后证明秩为零。 -/
theorem depEqZero_5 (s t : InrD R.n → ℝ≥0) : cPair (existsFiniteDimensionalFinrank W Z y s 0) (existsFiniteDimensionalFinrank W Z y 0 t) = 0 := by
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, W.toLocalGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
/-- 改写后证明Top。 -/
theorem topDep {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 𝔭.depth R = 1) : W.toLocalGeometry.Top 𝔭 (submatrixEq_2 W τ Z y) := by
  let e : InrD R.n ↪ mat2 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.submatId) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [submatrixEq_2, existsFiniteDimensionalFinrank, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hn]
  exact W.topAux_21 hn hWeightedHomogeneousComponent hd ((finrankEqDep_2 h hy).comp e) (valIdL hn) (t := fun β => τ β.submatId)
    fun β => ⟨(hτ β.submatId).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
/-- 由matrixPos_3推出SmMat3。 -/
theorem depAux_44 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (s s' t t' : InrD R.n → ℝ≥0) :
    W.toLocalGeometry.SmMat3 𝔭 (existsFiniteDimensionalFinrank W Z y s t) (existsFiniteDimensionalFinrank W Z y s' t') :=
  W.toLocalGeometry.matrixPos_3 hWeightedHomogeneousComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogeneousComponent hd _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
/-- 改写后证明秩恒等式。 -/
theorem finEq_2 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (e : y 6 = coeffEqSupp u) {s : InrD R.n → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    W.ν (.fin u) (existsFiniteDimensionalFinrank W Z y s 0) = W.ν (.fin u) (existsFiniteDimensionalFinrank W Z 0 s 0) := by
  have small : R.MatDer (Z (none, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (none, true)) 1
  have indep := prodGt_11 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hd (o := valIdL hn none) rfl (h.addGtLog (none, false))
    (h2.trans_eq (depEq_51 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14, elimEq_20 hn hs, W.toLocalGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLocalGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
/-- 改写后证明W.ν恒等式。 -/
theorem infEq_5 (hs : W.toLocalGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hd : (valSr.inf u).depth R = 1)
    (y : Pt ℤ) : W.ν (.inf u) (submatrixEq_2 W τ Z fun l => (y l : unifOnA)) = W.ν (.inf u) (submatrixEq_2 W τ Z 0) := by
  have hy := transLtGt (R := R) (fun l => (hτ l).1) y
  rw [submatrixEq_2, submatrixEq_2, existsFiniteDimensionalFinrank, existsFiniteDimensionalFinrank, zEq_14]
  set w := wt (fun β : InrD R.n => τ β.submatId) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (zMembership_2 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hd (valIdL hn β) (hV.addGtLog (β, false)) (hτ β.submatId).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.submatId * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y β.submatId)) (filterUpwardsExpBound (hV.addGtLog (β, true)) _)
  have all := W.toLocalGeometry.distLePow_8 hu (W.univAux_4 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy hV β) w (depEqElim hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMono.mvPDvdEval]
  simpa using all
end APF.PPM
end
end

/- P.M61670 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeights (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero
  mulEqT
  prodGt_11 filterUpwardsExpBound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 定义matrixDep_10的取值规则。 -/
def matrixDep_10 (R : UFTopUnif) (τ : ι → ℝ≥0) : mat2 dep → ℕ → ℝ
  | (β, false) => fun i => τ (InrD.submatId β) * R.J i
  | (_, true) => R.logA17
variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMin R τ y)
include hn hd hτ h
end Arithmetic.G
end
end

/- P.M46456 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 汇集exact、normal等数据。 -/
structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a,
    LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal
end APF.PPM
end
end

/- P.M40448 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
namespace MemComplMemFinsetProd
section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
/-- 化简后证明idlEqP恒等式。 -/
theorem supportEq_5 (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end gen
section qMemSubmDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 分情形证明属于smDep。 -/
theorem qMemSubmDep_18 {Q : psIdl K (arithAux_2 r m)} (ω : LtA r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ smDep p (arithAux_2 r m) K (valLtOne2 {LtA.aevalEqCoeff}) A)
    (h2 : Q ∈ smDep p (arithAux_2 r m) K (valLtOne2 {LtA.b0A}) A)
    (h3 : Q ∈ smDep p (arithAux_2 r m) K (valLtOne2 {LtA.coeffGt}) B)
    (h4 : Q ∈ smDep p (arithAux_2 r m) K (valLtOne2 {LtA.equivPerm_2}) B)
    (h5 : Q ∈ smDep p (arithAux_2 r m) K (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) 0) :
    Q ∈ smDep p (arithAux_2 r m) K ω (ω LtA.aevalEqCoeff * A + ω LtA.b0A * A + ω LtA.coeffGt * B + ω LtA.equivPerm_2 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2
      {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω LtA.aevalEqCoeff) (SigDep.valNonneg21 {LtA.aevalEqCoeff} x)
    have n2A := mul_nonneg (hω LtA.b0A) (SigDep.valNonneg21 {LtA.b0A} x)
    have toNNRealSubm := mul_nonneg (hω LtA.coeffGt) (SigDep.valNonneg21 {LtA.coeffGt} x)
    have powBdA3 := mul_nonneg (hω LtA.equivPerm_2) (SigDep.valNonneg21 {LtA.equivPerm_2} x)
    have addLePow := mul_nonneg hS (SigDep.valNonneg21 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x)
    by_cases hx : x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2} : Finset (LtA r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : valLtOne2 {LtA.aevalEqCoeff} (LtA.aevalEqCoeff : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n1 ⊢; linarith
      · have : valLtOne2 {LtA.b0A} (LtA.b0A : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at n2A ⊢; linarith
      · have : valLtOne2 {LtA.coeffGt} (LtA.coeffGt : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at toNNRealSubm ⊢; linarith
      · have : valLtOne2 {LtA.equivPerm_2} (LtA.equivPerm_2 : LtA r) = 1 := by simp [valLtOne2]
        rw [this] at powBdA3 ⊢; linarith
    · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x = 1 := by
        show (if x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupp.2 fun a ha => ?_
  have e : idlEqP p (fun x => ω LtA.aevalEqCoeff * valLtOne2 {LtA.aevalEqCoeff} x + ω LtA.b0A * valLtOne2 {LtA.b0A} x + ω LtA.coeffGt * valLtOne2
      {LtA.coeffGt} x +
      ω LtA.equivPerm_2 * valLtOne2 {LtA.equivPerm_2} x + (∑ y, ω y) * valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) x) a =
      ω LtA.aevalEqCoeff * idlEqP p (valLtOne2 {LtA.aevalEqCoeff}) a + ω LtA.b0A * idlEqP p (valLtOne2 {LtA.b0A}) a + ω LtA.coeffGt * idlEqP p
          (valLtOne2 {LtA.coeffGt}) a +
      ω LtA.equivPerm_2 * idlEqP p (valLtOne2 {LtA.equivPerm_2}) a + (∑ y, ω y) * idlEqP p
          (valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ)) a := by
    simp only [supportEq_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1A := mul_le_mul_of_nonneg_left (depIffSupp.1 h1 a ha) (hω LtA.aevalEqCoeff)
  have k2A := mul_le_mul_of_nonneg_left (depIffSupp.1 h2 a ha) (hω LtA.b0A)
  have k3 := mul_le_mul_of_nonneg_left (depIffSupp.1 h3 a ha) (hω LtA.coeffGt)
  have k4 := mul_le_mul_of_nonneg_left (depIffSupp.1 h4 a ha) (hω LtA.equivPerm_2)
  have k5 := mul_le_mul_of_nonneg_left (depIffSupp.1 h5 a ha) hS
  have := suppLeSumLe (p := p) hle a
  rw [e] at this
  linarith
end qMemSubmDep_18
end MemComplMemFinsetProd
end Arithmetic.A
end
end

/- P.M80970 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 用幂运算定义mvPolyAux_269。 -/
def mvPolyAux_269 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2))
/-- 用幂运算定义mvPolyAux_246。 -/
def mvPolyAux_246 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2))
end Arithmetic.A
end
end
