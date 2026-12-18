import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences2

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

/- P.M51086 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
open TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {k : ℕ}
/-- 汇集exIsFac、adm等数据。 -/
structure OneMod (E : ℕ → AGG.SuppDeg S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  exIsFac : ∀ i v, (E i).exIsFac v = exMvIdeal (N v)
  adm : ∀ v, S.IntLog fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H
/-- 由线性关系推出乘积的上界。 -/
theorem lamBd12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]
/-- 沿滤子验证S.lam恒等式。 -/
theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJA (by norm_num)).trans (le_abs_self _))
/-- 由线性关系推出幂恒等式。 -/
theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJA (by norm_num)
  have expE := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UFTopUnif.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expE.congr_left fun i => by simp only [Function.comp]; ring)
/-- 由线性关系推出ht恒等式。 -/
theorem filterEq_36 {s₁ s₂ : unifOnA} (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJA
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))
variable {S} {E : ℕ → AGG.SuppDeg S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : unifOnA}
namespace OneMod
/-- 由of_bound推出sumR恒等式。 -/
theorem filterEq_22 (h : OneMod S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])
/-- 改写后证明对数恒等式。 -/
theorem logEqFilter (h : OneMod S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterEq_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterEq_22.pow 2).const_mul_left C).mul log)
/-- 由2推出saMvP。 -/
theorem outsidePartL (h : OneMod S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).saMvP (atTopElim (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mul160 _ (h.exIsFac i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩
/-- 沿滤子验证所需的x存在。 -/
theorem filterE2 (h : OneMod S E N H c) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.RepresentsFn y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i)) ∧ BinFm.IntStep (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).saMvP (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.outsidePartL hi.1 hi.2.2
  have fin := fun i => AGG.imSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).rHBd (atTopElim (s₁ i, s₂ i))).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepVarEq hi, (E i).sum3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).rHBd (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterEq_22.pow 2).mul (filterEq_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valNonneg4 (fin i))]
    exact ((S.hA.clsA (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepH.supportMonomialEq _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepVarEq hi ▸ (E i).oneInfty hi.1⟩)
    (h.filterEq_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBd2
    ⟨c, h.range.mono fun i hi => ((lab i).exComputableCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lam5 c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepH.lam5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OneMod
/-- 由比值定义val5。 -/
abbrev val5 (s₁ s₂ : unifOnA) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)
/-- 逐点定义powLeDist。 -/
abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorH) (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  evalE7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => oneCl (N v : ZMod p.2)) (fun v => u v p) (oneCl (val5 s₁ s₂ p))
/-- 由filterPrimes_2推出p.1非零。 -/
theorem zNeZero3 {u : unifOnA} (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
/-- 用反证法证明Function.Injective。 -/
theorem injectiveGtZMod_2 (R : UFTopUnif) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have mat15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zNeZero3 (UFTopUnif.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (mat15 v)] with p hp v w e
  by_contra hNeA
  exact hp v w hNeA (by rw [Int.cast_sub, sub_eq_zero]; exact e)
/-- 沿滤子验证S.KillingSm。 -/
theorem OneMod.lowDigits (h : OneMod S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExp2 s₁) (h₂ : R.FilterExp2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.RepresentsFn y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).rHBd (atTopElim (s₁ i, s₂ i))) :
    S.KillingSm x (powLeDist N (fun v p => S.A.reduceFil p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalA2 nonneg sum completionE using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterEq_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundAux_58 evalA2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zNeZero3 (h₁.add ((UFTopUnif.cGt (N v)).mul h₂).exAlgClos)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filterEq_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepH.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zNeZero3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJA
  have opTgt := distRes (E p.1) (h.exIsFac p.1) p.2 (fun E' red => (completionE p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalA2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJA))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact opTgt.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))
end APF.Ultralimits.PrimesMass
end
end

/- P.M05683 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.PrimesMass
variable {R : UFTopUnif} (S : IndepH R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties}
  (E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)
/-- 逐点定义updateZMod_2。 -/
abbrev updateZMod_2 (u : ℤ) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
/-- 逐点定义updateZMod。 -/
abbrev updateZMod (s₁ s₂ : unifOnA) : S.TorH := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w
variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : unifOnA}
/-- 化简后证明R.FilterPrimesPrimes。 -/
theorem updateGt_5 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (u : ℤ) :
    R.FilterPrimesPrimes (Function.update Z α (Z α + (fun _ => u : unifOnA) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.mvPDvdEval hNeA (β := 1) (χ := fun _ => u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
/-- 由hN推出距离的上界。 -/
theorem distBound_135 (hN : Function.Injective N) (u u' : Fin k → S.TorH) (s₁ s₂ : unifOnA) : ∀ᶠ p in R.filterPrimes,
    dist (powLeDist N u s₁ s₂ p) (powLeDist N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      RMA.radius (powLeDist N u s₁ s₂ p) ≤ ∑ v, RMA.radius (u v p) :=
  (injectiveGtZMod_2 R hN).mono fun p hp =>
    distBd22 p.2 (injGtMod.comp hp) (fun v => u v p) (fun v => u' v p) (oneCl (val5 s₁ s₂ p))
/-- 沿滤子验证RMA.radius的上界。 -/
theorem univBd2 (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.filterPrimes,
    RMA.radius (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) ≤ k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [distBound_135 S hN (fun v => updateZMod_2 S E α γ w (N v)) 0 s₁ s₂, S.lam3,
    eventually_all.2 fun v => (updateGt_5 hE hNeA (N v)).1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1] with p evalBd zeta node point
  refine evalBd.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => sqEqNonnegEq2 zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
/-- 沿滤子验证幂的上界。 -/
theorem updateZModBound (hn : 0 < R.n) (hE : R.FilterPrimesPrimes Z E) (hNeA : α ≠ γ) (hN : Function.Injective N)
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.FilterExp2 s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
    k * RMA.radius (updateZMod S E α γ w s₁ s₂ p) ^ 2 -
        (eNNRealLeMetric R.n (S.mvPolynomialIff p.1) (fun j => w (α, j)) - eNNRealLeMetric R.n (S.mvPolynomialIff p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      RMA.cPair (powLeDist N (fun v => updateZMod_2 S E α γ w (N v)) s₁ s₂ p) (updateZMod S E α γ w s₁ s₂ p) := by
  filter_upwards [S.rangeAux_3 α γ w k ε hNeA hw hε, S.lam3, hE.1, (hE.mvPDvdEval hNeA (χ := s₁) h₂ unit).1,
    injectiveGtZMod_2 R hN, zNeZero3 h₂ unit, R.filterPrimes_2 s₂ h₂ unit] with p c2 zeta valE2 point inj ne oneDivisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 oneDivisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (val5 s₁ s₂ p) valE2
    (by simpa only [zMod37 hn] using inj) isUnit
    (by rw [zMod37 hn, zMod37 hn, div_mul_cancel₀ _ ne])
  simp only [zMod37 hn] at bound
  rwa [sqEqNonnegEq2 zeta point valE2 w]
end APF.Ultralimits.PrimesMass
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

/- P.M74841 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 汇集F、mono等数据。 -/
structure TotalTop (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
/-- 由MvPolynomial构造mvPolyWittVector_2。 -/
abbrev mvPolyWittVector_2 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
/-- 按条件分段定义该量。 -/
def mvPolynomialWittVector_3 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
/-- 用幂运算定义analyticAtMatrix。 -/
def analyticAtMatrix {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
/-- 由eval₂构造evalIffAeval_2。 -/
def evalIffAeval_2 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
/-- 由eval₂构造wittVec22。 -/
def wittVec22 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WVD.coeffEqSupp p K A) x P
/-- 按条件分段定义inlE。 -/
def inlE {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
/-- 汇集i₀、P等数据。 -/
structure MvPolyWittVectorDegJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (y : R)
    (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
/-- 逐点定义M。 -/
def MvPolyWittVectorDegJacData.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R}
    {ξ : Fin s → R} (E : MvPolyWittVectorDegJacData p K Φ g y ξ) : R :=
        -(E.u * evalIffAeval_2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
/-- 汇集ξ、finIdx等数据。 -/
structure RootParFinrankBoundJacData {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ)
    (B : Type) where
  ξ : B → Fin s → R
  finIdx : B → Fin s → R
  inv : ∀ β i, ξ β i * finIdx β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ finIdx β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → MvPolyWittVectorDegJacData p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  genEqOne : jac root = 1
  genEq_5 : ∀ β h, jac β = jac (par β) * (E β h).M
/-- 汇集f、x等数据。 -/
structure RootParFinrankBoundJacData.Pt {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ}
    {B : Type} (𝒯 : RootParFinrankBoundJacData p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  subMemL : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_eq_proof_type : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β))
      (𝒯.E β h).P).coeff j = 0
/-- 按条件分段定义aevalInlEq。 -/
def aevalInlEq (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    mvPolyWittVector_2 R s m →ₐ[R] mvPolyWittVector_2 R s m :=
  aeval fun v => ((inlE p (A := mvPolyWittVector_2 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else inlE p (A := mvPolyWittVector_2 R s m) 1 fun j => X (v.1, j)) :
        WittVector p (mvPolyWittVector_2 R s m))).coeff (v.2 + 1)
end Arithmetic.submoduleMatrix.elim2
end
end
end

/- P.M23488 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain
/-- 取PrA为HeightOneSpectrum (𝓞 L)。 -/
abbrev PrA (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
/-- 由WithZero.log构造valIdL。 -/
def valIdL (w : PrA L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
/-- 要求q.Prime等条件同时成立。 -/
def Over (w : PrA L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
/-- 由比值定义pMemIdeal。 -/
def pMemIdeal (w : PrA L) (q : ℕ) (y : L) : ℝ := (valIdL w y : ℝ) / (valIdL w (q : L) : ℝ)
/-- 要求赋值小于一。 -/
def ValuationCond_2 (w : PrA L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
/-- 要求两项恒等式。 -/
def ValRingIdealCond (w : PrA L) (y : L) : Prop := ∀ g, ValuationCond_2 w g → g y = y
end
/-- 逐点定义该量。 -/
def polynomialAlgebraicNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
/-- 由a.eval₂构造sub4。 -/
def sub4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgebraicNumbers c x) Θ
/-- 要求系数恒等式。 -/
def rowAux {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
/-- 要求所需的H存在。 -/
def ValSMon {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroH κ m J H ∧ aeval t H = 0
/-- 汇集D、W等数据。 -/
structure AlgA (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polyMvP : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzA : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgA
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
/-- 要求IsUnit等条件同时成立。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgebraicNumbers c x 𝒜.D) →
    sub4 c x Θ 𝒜.W = 0 →
  IsUnit (sub4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.idealMvPolynomial f i) = 0
/-- 要求ev恒等式。 -/
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgebraicNumbers c x 𝒜.D).coeff 0) → rowAux n (sub4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * Y i = (sub4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowAux n (polynomialAlgebraicNumbers c x 𝒜.D * Z i) (sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.zzA f i))) →
    (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * β = (sub4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end AlgA
/-- 汇集dl、W等数据。 -/
structure BinGauss (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace BinGauss
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (c : γ → ℤ)
/-- 逐点定义arg。 -/
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
/-- 要求IsUnit等条件同时成立。 -/
def ValConj : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (polynomialAlgebraicNumbers c T 𝓜.dl) →
  sub4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgebraicNumbers c T 𝓜.dl * v f = sub4 c T Θ (𝓜.el f)) →
  IsUnit (sub4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ sub4 c T (sub4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgebraicNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
/-- 逐点定义val。 -/
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  sub4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgebraicNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
/-- 按条件分段定义inlEqOne。 -/
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrA L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end BinGauss
end Arithmetic.submoduleMatrix.Core
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明null的上界。 -/
theorem nullBound_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤
      smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))
end Arithmetic.submoduleMatrix.Core
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.RationalPointAux
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
/-- 逐点定义MatCoeffCarrier。 -/
abbrev MatCoeffCarrier (ι : Type) : Type := psIdl K fun _ : ι => n
/-- 由eval₂Hom构造mvPolyWittVector。 -/
def mvPolyWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
/-- 逐点定义pull。 -/
def pull {σ ι : Type} (e : σ → ι) : MatCoeffCarrier K n σ →ₐ[K] MatCoeffCarrier K n ι := ev K _ fun s => aevalId p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 逐点定义rel。 -/
def rel : Pt p β (MatCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den * aevalId p _ K (.inr l) - mvPolyWittVector p K
      (fun a => aevalId p _ K (.inl a)) (num l)
/-- 逐点定义aevalEqInl。 -/
def aevalEqInl : MatCoeffCarrier K n (α ⊕ β) := (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
/-- 要求ev为零。 -/
def EvalCond (A : MatCoeffCarrier K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolyWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
/-- 逐点定义maxIdealId。 -/
def maxIdealId {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap
/-- 要求所需的T存在。 -/
def CharZeroIsAlgClosedCond_16 [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalEqInl p K n (β := β) den ≠ 0 → ∃ T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        aevalEqInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
      T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
      aevalEqInl p K n den ^ (n * (b - t)) * T A ∈ maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1
          (b + n * c * b : ℕ)
/-- 要求属于maxIdealId。 -/
def MvPolyWittVectorCond : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjH fun _ : ι => n) (A : MatCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maxIdealId p K n t k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 b →
  D p K I A ∈ maxIdealId p K n (t - idlEqP p 1 I) k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1
      (b + c * k)
/-- 要求属于Submodule.span。 -/
def MvPolyWittVectorCond_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : MatCoeffCarrier K n ι)
  (I : ProjH fun _ : ι => n), 0 < n → F.totalDegree ≤ c → idlEqP p 1 I < e →
  let g := (mvPolyWittVector p K (aevalId p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
      smDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ smDep p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p _ K 1 (b + c * e)
/-- 要求smDep等条件同时成立。 -/
def InjectiveSubmDepCond : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ smDep p _ K (τ ∘ e) γ → pull p K n e A ∈ smDep p _ K τ γ) ∧
  (∀ I, ∃ I', idlEqP p 1 I' = idlEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ)) (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (sm15 p K n k r).map (pull p K n e).toLinearMap ≤ sm15 p K n k r'
/-- 要求所需的R'存在。 -/
def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k →
  ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 逐点定义aevalEqInl_2。 -/
def aevalEqInl_2 (a : α) : MatCoeffCarrier K n (α ⊕ β) := (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end
/-- 要求Fintype等条件同时成立。 -/
def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCond_16 p K n den num) ∧ MvPolyWittVectorCond p K n ∧ MvPolyWittVectorCond_2 p K n ∧ InjectiveSubmDepCond p K n ∧ AvoidsCenters p K n
end Arithmetic.submoduleMatrix.RationalPointAux
end
end
end

/- P.M61759 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.CoreNatAbs
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
/-- 以求和定义supportCoeff。 -/
def supportCoeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 要求P.totalDegree的上界。 -/
def MatDer (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ supportCoeff P ≤ X ^ b
/-- 要求q.natDegree的上界。 -/
def NatDegreeCoeffCond (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatDer X b (q.coeff k)
/-- 要求MatDer等条件同时成立。 -/
def ArithSubmMatrixCond_8 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) : Prop :=
  MatDer X b 𝓜.dl ∧ NatDegreeCoeffCond X b 𝓜.W ∧ (∀ f, NatDegreeCoeffCond X b (𝓜.el f) ∧ NatDegreeCoeffCond X b (𝓜.mp f)) ∧ ∀ β,
      MatDer X b (𝓜.P β)
section Symbols
variable {L : Type} [Field L]
/-- 逐点定义arithSubmMatrix_2。 -/
def arithSubmMatrix_2 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]
/-- 逐点定义arithSubmMatrix_5。 -/
def arithSubmMatrix_5 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]
/-- 汇集perm、coord等数据。 -/
structure PermEquivPermData (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  algMap17 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype
variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
/-- 要求b.algMap17为零。 -/
def PermEquivPermData.ShiftCond (b : PermEquivPermData d) : Prop := b.shift = true → (b.algMap17 : ℕ) = 0
/-- 按条件分段定义algMap。 -/
def PermEquivPermData.algMap (b : PermEquivPermData d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.algMap17 : ℕ)) * arithSubmMatrix_2 b.coord
      (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0
/-- 取val为b.algMap ζ x ^ d.factorial。 -/
def PermEquivPermData.val (b : PermEquivPermData d) : L := b.algMap ζ x ^ d.factorial
/-- 以求和定义evalLeUniv。 -/
def PermEquivPermData.evalLeUniv (b : PermEquivPermData d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algMap17 : ℕ)) * arithSubmMatrix_5 b.coord (x ((b.perm ^ j) b.start))) • g
        ((b.perm ^ j) b.start)
/-- 逐点定义matrixDependent。 -/
def matrixDependent (H : Fin s → PermEquivPermData d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).algMap ζ x) • (H a).evalLeUniv ζ x g).det
/-- 汇集prim、ne等数据。 -/
structure FilterCond : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  hValueNeZero_9 : ∀ b : PermEquivPermData d, b.evalLeUniv ζ x g ≠ 0 → b.algMap ζ x ≠ 0
/-- 要求两项恒等式。 -/
def SubmCond_5 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop :=
  γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)
end Symbols
section primeAlgebraicNumbers
variable {L : Type} [Field L] [NumberField L]
/-- 按条件分段定义valuationAux_6。 -/
def valuationAux_6 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L) (H : Fin s → PermEquivPermData d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algMap ζ x) = 1 then 0 else 1
/-- 要求ValuationCond_2等条件同时成立。 -/
def SubgroupZpowersCond (w : PrA L) (γ : L ≃ₐ[ℚ] L) : Prop :=
  ValuationCond_2 w γ ∧ ∀ h, ValuationCond_2 w h → h ∈ Subgroup.zpowers γ
end primeAlgebraicNumbers
/-- 要求所需的w存在。 -/
def NumberFieldIsGaloisCond_2 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterCond ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → PrA L) (H : Nat.Primes → Fin s → PermEquivPermData d) (τ : L →+* ℂ)
        (SmIndepH : Fin s → PermEquivPermData d),
      (∀ q : Nat.Primes, Over (w q) q ∧ matrixDependent ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧
          (∀ a, (H q a).ShiftCond) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, SubgroupZpowersCond (w q) γ ∧ SubmCond_5 ζ (fun i => σ i x₀) γ π ∧ ∀ a,
            (H q a).perm = π)) ∧
      matrixDependent ζ (fun i => σ i x₀) g SmIndepH ≠ 0 ∧ (∀ a, (SmIndepH a).perm = 1 ∧ (SmIndepH a).ShiftCond) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-pMemIdeal (w q) q (matrixDependent ζ (fun i => σ i x₀) g (H q)) -
          valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (matrixDependent ζ (fun i => σ i x₀) g SmIndepH)‖
/-- 要求b.val恒等式。 -/
def NumberFieldIsPrimitiveRootCond : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L)
      (b : PermEquivPermData d),
    IsPrimitiveRoot ζ d.factorial → b.ShiftCond → SubmCond_5 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x
/-- 由Fin构造Frame。 -/
abbrev Frame (d s : ℕ) := Fin s → Option (PermEquivPermData d)
/-- 由Bool构造该量。 -/
abbrev ArithSubmMatrixCarrier_2 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ PermEquivPermData d ⊕ PermEquivPermData d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)
/-- 汇集theoremProved、ne等数据。 -/
structure ModelEmptyNumberFieldPermData {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type)
    [Field L]
    [NumberField L] (ϑ : L) : Prop where
  theoremProved : 𝓜.ValConj Empty.elim
  ne : polynomialAlgebraicNumbers Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (polynomialAlgebraicNumbers Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers Empty.elim fun i => (t i : L))).Splits
  root : sub4 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0
/-- 要求ValSMon。 -/
def MvPolyCardCond_4 (d : ℕ) (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (ArithSubmMatrixCarrier_2 d s S) S) (X b m : ℕ) (J : ℝ)
      (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L)
    (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ArithSubmMatrixCond_8 X b 𝓜 → rkBd3 b m * Real.log X ≤ J →
        ModelEmptyNumberFieldPermData 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i,
        ValRingIdealCond (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
    ValSMon (zilberHeights b) m J t
/-- 逐点定义lmulCharpoly。 -/
def lmulCharpoly {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i
/-- 要求所需的H存在。 -/
def MvPolyAevalCond_2 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer X κ H ∧ aeval t H = 0
/-- 汇集left、right等数据。 -/
structure RationalChart (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j,
      (right i j).natAbs ≤ X ^ b
  scale : ℤ
  hScaleDistinct : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqnMonic : ∀ i, (eqn i).Monic ∧ NatDegreeCoeffCond X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0
/-- 以求和定义imEqLm。 -/
def RationalChart.imEqLm {X b s r d : ℕ} {a : Fin d → ℚ} (S : RationalChart X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l
/-- 要求对数高度的上界。 -/
def NumberFieldLmulCharpolyCond_2 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S : RationalChart X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.imEqLm i) ≤ G b * AbcStatement.ht x₀
/-- 要求MvPolyAevalCond_2等条件至少一项成立。 -/
def NumberFieldLmulCharpolyCond_3 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
      (S₀ : RationalChart X b s r (lmulCharpoly d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L))
        (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s))
      (𝓜 : BinGauss Empty s (ArithSubmMatrixCarrier_2 d s S) S),
      ArithSubmMatrixCond_8 X (G b) 𝓜 ∧ ModelEmptyNumberFieldPermData 𝓜 (G b) S₀.imEqLm L ϑ ∧ FilterCond ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → PermEquivPermData d, matrixDependent ζ (fun i => σ i x₀) g H ≠ 0 →
          ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.imEqLm ϑ (𝓜.primrecGtUnpair2 β) * matrixDependent ζ (fun i => σ i x₀) g H) ^ 2 = 1
end Arithmetic.submoduleMatrix.CoreNatAbs
end
end
section
namespace Arithmetic.submoduleMatrix.CoreNatAbs
/-- 由hX推出幂的上界。 -/
theorem powBoundAux_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ec2 b')
/-- 由h.1.trans推出MatDer。 -/
theorem MatDer.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatDer X b P) (hX : 1 ≤ X)
    (ec2 : X ≤ X') (hb : b ≤ b') : MatDer X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundAux_352 hX ec2 hb)⟩
/-- 由h.1.trans推出NatDegreeCoeffCond。 -/
theorem NatDegreeCoeffCond.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCond X b q) (hX : 1 ≤ X) (ec2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCond X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ec2 hb⟩
/-- 逐点定义mono。 -/
def RationalChart.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : RationalChart X b s r a) (hX : 1 ≤ X)
    (ec2 : X ≤ X')
    (hb : b ≤ b') : RationalChart X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundAux_352 hX ec2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundAux_352 hX ec2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundAux_352 hX ec2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ec2 hb, (S.eqnMonic i).2.2⟩
end Arithmetic.submoduleMatrix.CoreNatAbs
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.CoreNatAbs
open MvPolynomial IntermediateField
/-- 取mvPolyFractionRing_2为MvPolynomial (Fin s) ℤ。 -/
abbrev mvPolyFractionRing_2 (s : ℕ) := MvPolynomial (Fin s) ℤ
/-- 由FractionRing构造该量。 -/
abbrev fractionRingAlgebraicClosure (s : ℕ) := FractionRing (mvPolyFractionRing_2 s)
/-- 由AlgebraicClosure构造该量。 -/
abbrev algebraicClosureIntegralClosure (s : ℕ) := AlgebraicClosure (fractionRingAlgebraicClosure s)
/-- 由IntermediateField构造该量。 -/
abbrev intermediateFieldAux_17 (s : ℕ) := IntermediateField (fractionRingAlgebraicClosure s) (algebraicClosureIntegralClosure s)
/-- 由algebraMap构造algebraMapMvPoly。 -/
def algebraMapMvPoly {s : ℕ} (K : intermediateFieldAux_17 s) (i : Fin s) : K :=
  algebraMap (fractionRingAlgebraicClosure s) K (algebraMap (mvPolyFractionRing_2 s) (fractionRingAlgebraicClosure s) (MvPolynomial.X i))
/-- 汇集D、coord等数据。 -/
structure IntermediateFieldDerivationCoordData {s : ℕ} (K : intermediateFieldAux_17 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (algebraMapMvPoly K j) = if i = j then 1 else 0
/-- 逐点定义det。 -/
def IntermediateFieldDerivationCoordData.det {s : ℕ} {K : intermediateFieldAux_17 s} (𝒟 : IntermediateFieldDerivationCoordData K) (v : Fin s → K) : K :=
  (Matrix.of fun a i => 𝒟.D i (v a)).det
end Arithmetic.submoduleMatrix.CoreNatAbs
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.CoreNatAbs
open MvPolynomial
variable {σ : Type}
/-- 改写后证明supportCoeff恒等式。 -/
theorem supportCoeffEqCoeff_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_2 (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_2 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _
/-- 化简后证明supportCoeff恒等式。 -/
theorem supportCoeffEq (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]
/-- 改写后证明supportCoeff恒等式。 -/
theorem supportCoeffLeNatAbs (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]
/-- 化简后证明supportCoeff为零。 -/
theorem supportCoeffEqZero : supportCoeff (0 : MvPolynomial σ ℤ) = 0 := by simp [supportCoeff]
/-- 改写后证明supportCoeff为一。 -/
theorem supportCoeffEqOne : supportCoeff (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs]; rfl
/-- 改写后证明和式的上界。 -/
theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqZero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)
/-- 逐步推得乘积的上界。 -/
theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q)
      = supportCoeff (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
    _ ≤ ∑ a ∈ P.support, supportCoeff (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs _ _))
    _ = supportCoeff P * supportCoeff Q := by
        unfold supportCoeff
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]
/-- 用归纳法证明幂的上界。 -/
theorem supportCoeffBound_7 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff (P ^ k) ≤ supportCoeff P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 改写后证明乘积的上界。 -/
theorem supportCoeffBound_5 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 逐步推得求值的上界。 -/
theorem aevalLeSum {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, MatDer X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs]
    refine Nat.mul_le_mul_left _ ((supportCoeffBound_5 _ _).trans ?_)
    calc ∏ i ∈ m.support, supportCoeff (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
end Arithmetic.submoduleMatrix.CoreNatAbs
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.RationalPointAux
/-- 定义maximalEqLog的取值规则。 -/
def maximalEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
/-- 要求所需的u存在。 -/
def ClsPrimesCond : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧
      lam f * B f * d f + mu f * u f = 1 ∧
      intHt (u f) ≤ intHt (a f) ∧ intHt (A f) ≤ intHt (a f) ∧ intHt (B f) ≤ intHt b ∧ intHt (lam f) ≤ intHt (a f) ∧
               intHt (mu f) ≤ intHt b + intHt (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intHt (u f)
/-- 由Option构造LeadInlCarrier。 -/
abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
/-- 以乘积定义optionLeftEqZero。 -/
def optionLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
end
end Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6
end
end
end

/- P.M80580 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
/-- 汇集gen、fr等数据。 -/
structure GenFrRootJacData (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
      (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  genEqOne : jac root = 1
  genEq_5 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOneEq_2 : ω 0 = 1
  hIsUnitLeG : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b,
        aeval (fun i => gen (fr root i)) (μ b) * ω b
namespace GenFrRootJacData
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
end GenFrRootJacData
/-- 由Option构造jacAux。 -/
abbrev jacAux (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s
variable (p : ℕ) [Fact p.Prime]
/-- 逐点定义smoothTransitionLog。 -/
def smoothTransitionLog {s m : ℕ} : jacAux s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1
/-- 逐点定义elimCoeff。 -/
def elimCoeff {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A)
    (t : Fin s → A) :
    jacAux s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t
variable (K : Type) [Field K] [CharP K p]
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 要求存在性。 -/
def SubalgebraEndMvPolyCond {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : mvPolyWittVector_2 R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ subalgebraEnd_3 : MvPolynomial (jacAux s m) R, (∀ a, subalgebraEnd_3.coeff a ∈ V) ∧ PolyH (smoothTransitionLog p) κ subalgebraEnd_3 ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
        (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v =>
          (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (elimCoeff p u u' t) subalgebraEnd_3
/-- 要求该结论。 -/
def SubmCoeffCond_3 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → SubalgebraEndMvPolyCond p K V (2 * W) q 0 0 0
/-- 要求min。 -/
def SubmCoeffCond_2 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    PolyH (mvPolynomialWittVector_3 p i₀) N (aevalInlEq p R m e i₀ q) → SubalgebraEndMvPolyCond p K V (4 * W) q e 0 (min N W)
/-- 要求该结论。 -/
def SubmCoeffCond_4 : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : mvPolyWittVector_2 R s m),
  (∀ b, q.coeff b ∈ V) → PolyH (analyticAtMatrix p) W q → ∀ e : Fin s → ℤ, SubalgebraEndMvPolyCond p K V (2 * W) q e 1 W
/-- 要求系数恒等式。 -/
def CharPWittVectorCond_2 : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ)
    (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
      (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j
/-- 要求幂恒等式。 -/
def MvPolyPolyCond_9 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A)
    (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), PolyH d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support,
      C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)
/-- 要求SubmCoeffCond_3。 -/
def ArithSubmMatrixCond_14 : Prop := MvPolyPolyCond_9 → SubmCoeffCond_3 p K
/-- 要求SubmCoeffCond_2。 -/
def ArithSubmMatrixCond_9 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmCoeffCond_2 p K
/-- 要求SubmCoeffCond_4。 -/
def ArithSubmMatrixCond_7 : Prop := CharPWittVectorCond_2 p → MvPolyPolyCond_9 → SubmCoeffCond_4 p K
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond
end
end
section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond
/-- 用外延性验证x.coeff的等价刻画。 -/
theorem coeffIffWittVector {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x =
        WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
/-- 由线性关系推出幂恒等式。 -/
theorem toNatEq_6 (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow,
      Int.emod_add_emod]
  congr 1
  linarith
/-- 改写后证明乘积恒等式。 -/
theorem mulEqPow_20 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (hvAux : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * hvAux - y * c ^ P * u' *
      v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2
/-- 改写后证明该结论。 -/
theorem primeAux_4 : ∀ (p : ℕ) [Fact p.Prime], CharPWittVectorCond_2 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hv0Aux : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key hv0Aux ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [coeffIffWittVector] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine mulEqPow_20 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WVD.ToIZero.wittVec9 hv0Aux e.toNat,
        WVD.ToIZero.wittVec9 hv0Aux (_ + _),
      toNatEq_6 e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, WVD.wittEqOne hv0Aux]
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open MvPolynomial
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqSupport {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open MvPolynomial in
/-- 整理多项式得MvPolyPolyCond_9。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreCondCond.rangeNatDegree : Arithmetic.submoduleMatrix.SubgroupCoreCondCond.MvPolyPolyCond_9 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm),
        Finset.prod_pow_eq_pow_sum,
      ← Arithmetic.submoduleMatrix.SubgroupCoreCondCond.finsuppEqSupport, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
variable (p : ℕ)
/-- 用幂运算定义mvPolyAux_641。 -/
def mvPolyAux_641 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (jacAux s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)
/-- 用幂运算定义finsuppSingle_33。 -/
def finsuppSingle_33 {s m : ℕ} (v : Fin s × Fin m) : jacAux s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))
/-- 化简后证明mvPolyAux_641恒等式。 -/
theorem mvPolyEqMonomial_11 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (mvPolyAux_641 p v : MvPolynomial (jacAux s m) R) = monomial (finsuppSingle_33 p v) 1 := by
  simp only [mvPolyAux_641, finsuppSingle_33, X, monomial_pow, one_pow, Finsupp.smul_single_one,
      monomial_mul_monomial,
    mul_one]
/-- 整理多项式得Finsupp.weight恒等式。 -/
theorem finsuppEqPow_10 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (smoothTransitionLog p) (finsuppSingle_33 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppSingle_33, map_add, Finsupp.weight_apply, smoothTransitionLog, Fin.val_succ]
  ring
/-- 改写后证明bind₁恒等式。 -/
theorem bindEqSupport {R : Type} [CommRing R] {s m : ℕ} (q : mvPolyWittVector_2 R s m) :
    bind₁ (mvPolyAux_641 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppSingle_33 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, mvPolyEqMonomial_11, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]
/-- 改写后证明属于给定集合。 -/
theorem bindMemV {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : mvPolyWittVector_2 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : jacAux s m →₀ ℕ) :
    (bind₁ (mvPolyAux_641 p) q).coeff a ∈ V := by
  rw [bindEqSupport, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem
/-- 由整数约束推出PolyH。 -/
theorem bindMvPoly_3 {R : Type} [CommRing R] {s m W : ℕ} (q : mvPolyWittVector_2 R s m)
    (hW : PolyH (analyticAtMatrix p) W q) :
    PolyH (smoothTransitionLog p) (2 * W) (bind₁ (mvPolyAux_641 p) q) := by
  intro a ha
  rw [bindEqSupport] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, finsuppEqPow_10, smul_eq_mul, smul_eq_mul, analyticAtMatrix]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega
end Arithmetic.submoduleMatrix.SubgroupCoreCondCond
/-- 逐点验证该结论。 -/
theorem Arithmetic.submoduleMatrix.SubgroupCoreCondCond.primeCharP_5 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic.submoduleMatrix.SubgroupCoreCondCond.ArithSubmMatrixCond_14 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic.submoduleMatrix.SubgroupCoreCondCond.mvPolyAux_641 p) q,
    Arithmetic.submoduleMatrix.SubgroupCoreCondCond.bindMemV p V q hq,
    Arithmetic.submoduleMatrix.SubgroupCoreCondCond.bindMvPoly_3 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [Arithmetic.submoduleMatrix.SubgroupCoreCondCond.mvPolyAux_641, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic.submoduleMatrix.SubgroupCoreCondCond.elimCoeff, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
end
end
end

/- P.M25012 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 要求属于Φ.F。 -/
def CoeffCond_6 {S : Type} [CommRing S] (Φ : MulSubgroups S) (α : ℕ) (γ : ℤ) (m : ℕ)
    (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)
/-- 要求MulSubgroups等条件同时成立。 -/
def CharPMonotoneCond : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : MulSubgroups S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : MulSubgroups (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ CoeffCond_6 p Φ α γ m a) ∧
  (∀ γ a, AnalyticAtH Φ γ m a → CoeffCond_6 p Φ α γ m a ∧ (a.coeff 0 = 0 → CoeffCond_6 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, CoeffCond_6 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)
/-- 要求属于Ψ.F。 -/
def MvPolyMonotoneCond : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]
    (c : Λ →+* W)
  (Ψ : MulSubgroups W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i,
        eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))
/-- 要求系数恒等式。 -/
def CharPWittVectorCond : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ]
    [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff
      (j + 1) +
    (eval₂ c (fun i => depSR.algIndepEqZero j (a i)) P).coeff (j + 1)
/-- 要求CharPWittVectorCond。 -/
def ArithSubmMatrixCond_17 : Prop := MvPolyMonotoneCond → CharPWittVectorCond p
/-- 要求PolyH等条件同时成立。 -/
def SubmCoeffCond : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s) (Q : mvPolyWittVector_2 R s m),
  (∀ N, PolyH (analyticAtMatrix p) N Q → PolyH (analyticAtMatrix p) N (aevalInlEq p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (aevalInlEq p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
      eval₂ f v' (aevalInlEq p R m e i₀ Q) =
    eval₂ f (fun v => ((inlE p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else inlE p 1 fun j => v' (v.1, j)) :
          WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q
open Classical in
/-- 按条件分段定义eNNReal_3。 -/
def eNNReal_3 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0
/-- 要求所需的x存在。 -/
def ENNRealENNRealCond_4 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤
/-- 要求幂的上界。 -/
def ENNRealENNRealCond_3 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求幂的上界。 -/
def ENNRealENNRealCond_2 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
    x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的x存在。 -/
def ENNRealENNRealCond : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧
    x ^ p ^ 2 ^ l = 2⁻¹ ∧
  eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧
      eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * eNNReal_3 p (m := 2 ^ l) x (fun b =>
        Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的u存在。 -/
def SubmFinrankCond_5 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R),
      (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0
end Arithmetic.submoduleMatrix.elim2
end
end
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsuppEqInl {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype b (fun i c => c • w i) (fun _ => zero_smul _ _)]
  simp only [smul_eq_mul]
/-- 改写后证明幂恒等式。 -/
theorem finsuppEqProd {σ : Type} [Fintype σ] (x : ℝ≥0∞) (w : σ → ℕ) :
    ∑' b : σ →₀ ℕ, x ^ Finsupp.weight w b = ∏ v, (1 - x ^ w v)⁻¹ := by
  rw [← WVD.prodEq_9, ← (Finsupp.equivFunOnFinite (α := σ) (M := ℕ)).symm.tsum_eq]
  refine tsum_congr fun a => ?_
  rw [finsuppEqInl, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, ← pow_mul, mul_comm]
/-- 改写后证明乘积恒等式。 -/
theorem prodEqRange {M : Type} [CommMonoid M] {s n : ℕ} (i : Fin s) (h : ℕ → M) :
    ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then h v.2 else 1) =
      ∏ j ∈ Finset.range n, h j := by
  rw [Fintype.prod_prod_type, Finset.prod_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
    Fin.prod_univ_castSucc]
  simpa using Fin.prod_univ_eq_prod_range h n
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLePow_3 {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ∑ j ∈ Finset.range n, p ^ (j + 1) ≤
    2 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ p n]
    nlinarith [Nat.mul_le_mul_left (p ^ n) hp]
/-- 借助单调性证明Finsupp.weight。 -/
theorem eNNReal_9 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ y * eNNReal_3 p (m := m) x (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m < l * p ^ m) ≤
      2 ^ l * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b := by
  unfold eNNReal_3
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b =
        Finsupp.weight (analyticAtMatrix p) b + Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      simp only [finsuppEqInl, mul_add, Finset.sum_add_distrib]
    have isUnitAux_123 : (2 : ℝ≥0∞) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal : (2 : ℝ≥0∞) ^ l ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have isUnitAux_124 : (2 : ℝ≥0∞) ^ y ≠ 0 := pow_ne_zero _ two_ne_zero
    have hPowNeENNReal_2 : (2 : ℝ≥0∞) ^ y ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hlowAux : ((2 : ℝ≥0∞) ^ l)⁻¹ ≤ x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
      calc ((2 : ℝ≥0∞) ^ l)⁻¹ = x ^ (l * p ^ m) := by
            rw [mul_comm, pow_mul, hx, ENNReal.inv_pow]
        _ ≤ x ^ (Finsupp.weight (mvPolynomialWittVector_3 p i) b + y * p ^ m) := pow_le_pow_of_le_one zero_le hx1 h.le
        _ = x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * ((2 : ℝ≥0∞) ^ y)⁻¹ := by
            rw [pow_add, mul_comm y, pow_mul, hx, ENNReal.inv_pow]
    have key : (2 : ℝ≥0∞) ^ y ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      calc (2 : ℝ≥0∞) ^ y = 2 ^ y * (2 ^ l * (2 ^ l)⁻¹) := by
            rw [ENNReal.mul_inv_cancel isUnitAux_123 hPowNeENNReal, mul_one]
        _ ≤ 2 ^ y * (2 ^ l * (x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y)⁻¹)) := by gcongr
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * (2 ^ y * (2 ^ y)⁻¹) := by ring
        _ = 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
          rw [ENNReal.mul_inv_cancel isUnitAux_124 hPowNeENNReal_2, mul_one]
    rw [hw, pow_add]
    calc (2 : ℝ≥0∞) ^ y * x ^ Finsupp.weight (analyticAtMatrix p) b
        ≤ 2 ^ l * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b * x ^ Finsupp.weight (analyticAtMatrix p) b := by gcongr
      _ = 2 ^ l * (x ^ Finsupp.weight (analyticAtMatrix p) b * x ^ Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by ring
  · simp
/-- 用归纳法证明Finsupp.weight。 -/
theorem finsuppBound_10 (p : ℕ) [Fact p.Prime] {s m : ℕ} (hm : 0 < m) (hmp : 2 * m ≤ p) {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    (m : ℝ≥0∞) * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + mvPolynomialWittVector_3 p i v) b ≤
      2 * ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
  rw [finsuppEqProd, finsuppEqProd]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp : 0 < p := by omega
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ analyticAtMatrix p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := if_pos h.1
      have hW : analyticAtMatrix p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos hp _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (Nat.succ_pos _) hq)
      rw [if_pos h, if_pos h, hD, hW, show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) +
          p ^ ((v.2 : ℕ) + 1) =
        ((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [if_neg h, if_neg h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  have hfac : ∀ k : ℕ, ∏ j ∈ Finset.range k, (j + 2) = (k + 1).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]; ring
  set E := ∑ j ∈ Finset.range n, (j + 2) * p ^ (j + 1) with hBallEq_2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 2 : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 2) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((n + 1).factorial : ℝ≥0∞) * x ^ E := by
    rw [prodEqRange i (fun j => ((j + 2 : ℕ) : ℝ≥0∞) * x ^ ((j + 2) * p ^ (j + 1)))]
    beta_reduce
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod, hfac]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prodEqRange i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    beta_reduce
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + 1) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + 1) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + 1) * (2 * p ^ n) := Nat.mul_le_mul_left _ (rangeLePow_3 (by omega) n)
      _ = 2 * (n + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ hmp
      _ = p ^ (n + 1) := by ring
  have hXE : (2⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    rw [← hx]; exact pow_le_pow_of_le_one zero_le hx1.le hE
  have hF0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [← ENNReal.mul_le_mul_iff_right hF0 (ENNReal.natCast_ne_top n.factorial)]
  calc _ = ((n + 1).factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1),
        (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹ := by
        rw [Nat.factorial_succ]; push_cast; ring
    _ = 2 * (2⁻¹ * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (x ^ E * (((n + 1).factorial : ℝ≥0∞) *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹)) := by gcongr
    _ = 2 * (((n + 1).factorial : ℝ≥0∞) * x ^ E *
          ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + mvPolynomialWittVector_3 p i v))⁻¹) := by ring
    _ ≤ 2 * ((n.factorial : ℝ≥0∞) * ∏ v : Fin s × Fin (n + 1), (1 - x ^ analyticAtMatrix p v)⁻¹) :=
        by first | (gcongr; done) | (gcongr; exact hprodA)
    _ = _ := by ring
end Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
open Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 in
/-- 改写后证明ENNRealENNRealCond_2。 -/
theorem Arithmetic.submoduleMatrix.elim2.primeArith_5 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2 p := by
  intro p _
  unfold Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
  intro s l x hp _ hx1 hx i y
  have h1 := eNNReal_9 p (l := l) (y := y) hx1.le hx i
  have h2 := finsuppBound_10 p (Nat.two_pow_pos l) hp hx1 hx i
  have h3 : Arithmetic.submoduleMatrix.elim2.eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (Arithmetic.submoduleMatrix.elim2.analyticAtMatrix p) b := by
    simp [Arithmetic.submoduleMatrix.elim2.eNNReal_3]
  rw [h3]
  refine h1.trans ?_
  rw [show (2 : ℝ≥0∞) ^ l = ((2 ^ l : ℕ) : ℝ≥0∞) by norm_num]
  exact h2
end
end
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeft
/-- 取countA为∑' a, A.indicator 1 a。 -/
def countA {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a
/-- 逐步推得A.ncard的上界。 -/
theorem ncardLeCount {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ countA A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, countA]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp
/-- 改写后证明A.ncard恒等式。 -/
theorem ncardEqCount {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = countA A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, countA,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp
/-- 分情形证明和式的上界。 -/
theorem sumBound_23 {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a,
    (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp
/-- 分情形证明和式恒等式。 -/
theorem sumEqPow_2 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn
/-- 由整数约束推出和式恒等式。 -/
theorem sumEq_225 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
/-- 整理多项式得和式恒等式。 -/
theorem sumEqPow_4 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [sumEq_225 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), sumEqPow_2,
    ENNReal.one_sub_inv_two, inv_inv]
  ring
/-- 由整数约束推出和式的上界。 -/
theorem natAbsBound_3 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have hdivAux : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ,
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [hdivAux]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ
        (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := sumEqPow_4 0
        simpa using this
/-- 验证乘积恒等式。 -/
theorem sumEq_33 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i,
        g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sumEq_33 g s, pow_succ]
    try ring
/-- 借助单调性证明乘积的上界。 -/
theorem mulBoundAux_68 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr
/-- 借助单调性证明乘积的上界。 -/
theorem mulBoundAux_56 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr
/-- 改写后证明幂为一。 -/
theorem powEqOne_13 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
/-- 改写后证明幂恒等式。 -/
theorem powEq_177 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t),
      powEqOne_13,
    one_mul]
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_124 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j]
  gcongr
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_104 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [powEq_177 a k j, powEq_177 b j k, add_comm k j] at h
  have h2 := mulBoundAux_68 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, powEqOne_13, mul_one, mul_one] at h2
  exact_mod_cast h2
/-- 借助单调性证明幂的上界。 -/
theorem aLePow_4 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, powEqOne_13, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _
/-- 借助单调性证明幂的上界。 -/
theorem powBoundAux_244 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _
/-- 用反证法证明所需的w存在。 -/
theorem existsPushNegENNReal {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (hAevalGtElim : Q ≠ 0) (elimAux_170 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞))
    (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w =>
        mulBoundAux_56 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := mulBoundAux_68 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hAevalGtElim elimAux_170, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)
end Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeft
end
end
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
/-- 由hl推出ENNRealENNRealCond。 -/
theorem arithSubmMatrix_33 (hN : ENNRealENNRealCond_4 p) (hU : ENNRealENNRealCond_3 p) (hL : ENNRealENNRealCond_2 p) :
    ENNRealENNRealCond p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hNeA, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hNeA, htop, fun i y =>
      ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩
end Arithmetic.submoduleMatrix.elim2
end
end
end

/- P.M83604 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 要求Monotone等条件同时成立。 -/
def ValH (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b
/-- 取jumpCore为G^[G^[99] b] b。 -/
def jumpCore (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b
/-- 要求ValH等条件同时成立。 -/
def Lift (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, G^[99] b ≤ G' b
/-- 要求ValH等条件同时成立。 -/
def ClosedCondDimCond (i : ℕ) (G G' : ℕ → ℕ) : Prop := ValH G ∧ ∀ b, jumpCore^[i] G b ≤ G' b
/-- 要求G'。 -/
def ChainValid (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'
/-- 要求P.totalDegree的上界。 -/
def BddDegA (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
/-- 要求q.natDegree的上界。 -/
def PolyDegreeBound (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, BddDegA g (q.coeff k)
/-- 要求所需的H存在。 -/
def ExceptionalCore (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ BddDegA e H ∧ aeval t H = 0
/-- 要求ExceptionalCore。 -/
def AlgOfSizeCore (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  ExceptionalCore g fun o : Option τ => o.elim x y
/-- 要求所需的a存在。 -/
def QuotOfSizeCore (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, BddDegA g a ∧ BddDegA g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a
/-- 要求aeval等条件同时成立。 -/
def AevalPderivCond {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0
/-- 要求求值为零。 -/
def SpecialisesCore {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0
/-- 要求g'等条件同时成立。 -/
def PolyBounds : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → BddDegA g P → BddDegA g' P) ∧ BddDegA g (0 : MvPolynomial σ ℤ) ∧
      (∀ i : σ, BddDegA 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → BddDegA g (C m : MvPolynomial σ ℤ)) ∧
      (BddDegA g P → BddDegA g (-P)) ∧
  (BddDegA g P → BddDegA g Q → BddDegA (g + 1) (P + Q)) ∧
      (BddDegA g P → BddDegA g' Q → BddDegA (g + g') (P * Q)) ∧
  (BddDegA g P → ∀ k, BddDegA (k * g) (P ^ k)) ∧ (BddDegA g P → ∀ i, BddDegA (2 * g) (pderiv i P)) ∧
  (BddDegA g P → ∀ f : σ → τ, BddDegA g (rename f P)) ∧ (BddDegA g P → P.support.card ≤ 2 ^ g) ∧
  (BddDegA g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, BddDegA g' (f i)) →
      BddDegA (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, BddDegA g (f i)) →
    BddDegA (g + s.card) (∑ i ∈ s, f i) ∧ BddDegA (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, BddDegA g (M i j)) →
    BddDegA (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, BddDegA g R → ∀ a, BddDegA g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, BddDegA g R → PolyDegreeBound g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, PolyDegreeBound g (optionEquivLeft ℤ σ R) → BddDegA (2 * g + 1) R
end Arithmetic.V.EffectiveForm
end
end

/- P.M18533 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
namespace Arithmetic.V.SubIffFam
/-- 取arithAux为(a + b + 2) ^ (a + 10) ^ 2。 -/
def arithAux (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2
/-- 要求Monotone等条件同时成立。 -/
def MonotoneCond (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, arithAux a b ≤ G b
/-- 要求MonotoneCond等条件同时成立。 -/
def MatIsSymmCases (a : ℕ) (G G' : ℕ → ℕ) : Prop := MonotoneCond a G ∧ ∀ b, G^[9] b ≤ G' b
/-- 要求MonotoneCond等条件同时成立。 -/
def MonotoneCondCond : Prop := ∀ a : ℕ, MonotoneCond a (arithAux a) ∧
    (∀ i b, (arithAux a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, MonotoneCond a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → MatIsSymmCases a G^[9 ^ i] G'
end Arithmetic.V.SubIffFam
end
end

/- P.M25788 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
/-- 用幂运算定义depAux_2。 -/
def depAux_2 (j : ℕ) : ℕ := p ^ j * (m + 1 - j)
/-- 要求Finsupp.weight的上界。 -/
def HermiteH {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => depAux_2 p m v.1.2) a
/-- 逐点定义zRange。 -/
def zRange {ι S : Type} [CommRing S] (w : ℕ) (P : psIdl S fun _ : ι => m + 1) : psIdl S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => depAux_2 p m v.1.2) w P
/-- 以求和定义degNeEval。 -/
def degNeEval {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (psIdl S fun _ : ι => m + 1) →ₐ[S] psIdl S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩
/-- 逐点定义shift。 -/
def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    psIdl S fun _ : ι => m + 1 := ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
/-- 要求HermiteH。 -/
def CharZeroIntermediateFieldCond_2 {ι κ S : Type} [Fintype κ] [CommRing S] (x : Pt p ι S) (J : ι → κ → S)
    (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) : Prop :=
        ∀ v : inrE fun _ : ι => m + 1, HermiteH p m (depAux_2 p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - degNeEval p m J (X v))
/-- 要求所需的x'存在。 -/
def HermiteCondCond (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', CharZeroIntermediateFieldCond_2 p m x J x' ∧ ∀ f : MatCoeffCarrier K (m + 1) ι, ev K _ x f = 0 →
        HermiteH p m t (ev K _ x' f)
/-- 逐点定义matrixDependent。 -/
def matrixDependent {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det
/-- 要求所需的E存在。 -/
def AevalEqMatrixDependent (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ^ E * Q ∈
      Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ smDep3 p (fun _ : ν => m + 1) K 1 θ})
/-- 要求所需的R存在。 -/
def SubmDepWittVectorCond (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : MatCoeffCarrier K (m + 1) ι) (D k : ℕ)
    (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ smDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k,
      ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
        (∀ l, rowAux (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R
/-- 要求两项条件等条件至少一项成立。 -/
def IntMetricSpaceMulActionDepClass {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)
/-- 要求和式不等。 -/
def SupportNatAbsCond (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ)
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m) ∧ AevalEqMatrixDependent p m K ρ θ Q ∧
    ∀ e ε N, IntMetricSpaceMulActionDepClass p D W e ε N → SubmDepWittVectorCond p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs
/-- 要求幂的上界。 -/
def PrimeENNRealCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p →
    0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True)
/-- 要求所需的w₀存在。 -/
def ComputableAddSubgroupCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p →
    64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
      {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard
/-- 要求所需的η存在。 -/
def PrimeCharPCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin s) K) s m, (∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * analyticAtMatrix p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin s) A) (v : Fin s × Fin m),
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
            (fun v' => (mvPolyWittVector p K x (f v'.1)).coeff (v'.2 + 1)) (η v)
/-- 要求所需的Q存在。 -/
def PrimeCharPCond_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p]
    [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
      (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, SupportNatAbsCond p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q
/-- 要求HermiteH等条件同时成立。 -/
def PrimeShiftCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (J : ι → κ → S)
      (x' : Pt p ι (psIdl S fun _ : κ => m + 1)) (w : ℕ),
  HermiteH p m w (shift p m x Q) → CharZeroIntermediateFieldCond_2 p m x J x' →
    HermiteH p m w (ev K _ x' Q) ∧ zRange p m w (ev K _ x' Q) = degNeEval p m J (zRange p m w (shift p m x Q))
/-- 要求WittVector.map等条件同时成立。 -/
def PrimeCharPCond_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p]
    [Fintype ι] [Fintype κ]
  (x : Pt p ι S) (J : ι → κ → S), (CharZeroIntermediateFieldCond_2 p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * aevalId p (fun _ : κ => m + 1) S k) ∧
    ∀ x', CharZeroIntermediateFieldCond_2 p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      CharZeroIntermediateFieldCond_2 p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)
/-- 要求所需的x'存在。 -/
def PrimeCharPCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω]
    [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω)
      (J : ι → κ → Ω),
  (∀ i ∉ T, rowAux (m + 1) (eval x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', CharZeroIntermediateFieldCond_2 p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
        HermiteH p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)
/-- 要求HermiteCondCond。 -/
def PrimeCharPCond_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
      (x : Pt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  AevalPderivCond T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    HermiteCondCond p m K x J
/-- 要求和式恒等式。 -/
def PrimeCharPCond_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι Ω)
      (J : ι → κ → Ω) (w : ℕ),
  HermiteH p m w (shift p m x Q) → HermiteCondCond p m K x J →
      ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), degNeEval p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω')) =
          degNeEval p m ν ((zRange p m w (shift p m x Q)).map (algebraMap Ω Ω'))
/-- 要求幂的上界。 -/
def PrimeCharPCond_61 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K]
    [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), AevalEqMatrixDependent p m K ρ θ Q →
      (∀ i, rowAux (m + 1) (mvPolyWittVector p K x (ρ i)) 0) →
  (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) →
      HermiteH p m w (shift p m x Q) →
    ∀ I ∈ (degNeEval p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0)
        (zRange p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, domDeg p I (.inr k)
/-- 要求系数恒等式。 -/
def FromBlocksDetCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S]
    (P : psIdl S fun _ : Fin n => m + 1)
  (I : ProjH fun _ : Fin n => m + 1) (a : Fin n → Fin n → S),
      (∀ I' ∈ P.support, toLex (domDeg p I') ≤ toLex (domDeg p I)) →
  (∀ i j, j < i → a i j = 0) → (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I
/-- 要求所需的R存在。 -/
def PrimeCharPCond_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p]
    [Fintype ι]
  [Fintype μ] (Q : MatCoeffCarrier K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : ProjH fun _ : μ => m + 1),
  SubmDepWittVectorCond p m K Q D k e ε N → idlEqP p 1 I ≤ θ →
      ∃ R ∈ smDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
        (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      HermiteH p m w (shift p m x Q) → Finsupp.weight (fun v => depAux_2 p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (degNeEval p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0))
              (zRange p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _
            (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R
/-- 由Option构造LeadCarrier。 -/
abbrev LeadCarrier (ι : Type) (r' r : ℕ) : Type :=
  ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)
/-- 要求inl等条件同时成立。 -/
def IsAdaptedBasis {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω)
    (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a,
          ν l a * b' a + Sum.elim (fun _ => 0) c l
/-- 要求所需的Q'存在。 -/
def PrimeCharPCond_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p]
    [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
  (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), SupportNatAbsCond p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, mvPolyWittVector p K x (ρ i) = 0) → (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 ≠ 0 →
      (∀ l, (x l).coeff 0 ≠ 0) →
  (HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a,
      (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ smDep p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ),
      ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), IntMetricSpaceMulActionDepClass p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ smDep p (fun _ : LeadCarrier (σ ⊕ Fin r) r' r => m + 1) K 1
          (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω']
            (u' t : Pt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := Pt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          IsAdaptedBasis (fun l k => algebraMap Ω Ω' (A l k))
              (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim
                (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R
/-- 要求该结论。 -/
def PrimeCharPCond_69 : Prop := (∀ (p : ℕ) [Fact p.Prime], ENNRealENNRealCond p) → PrimeENNRealCond → ComputableAddSubgroupCond
/-- 要求PrimeCharPCond_24。 -/
def PrimeCharPCond_40 : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    SubmCoeffCond p K ∧
  SubmCoeffCond_3 p K ∧ SubmCoeffCond_2 p K ∧ SubmCoeffCond_4 p K) → ComputableAddSubgroupCond → PrimeCharPCond_29 →
      PrimeCharPCond_24
/-- 要求PrimeCharPCond_58。 -/
def ArithCond_51 : Prop := PrimeCharPCond_4 → PrimeCharPCond_58
/-- 要求PrimeCharPCond_9。 -/
def ArithCond_28 : Prop := PrimeCharPCond_58 → PrimeCharPCond_9
/-- 要求PrimeCharPCond_13。 -/
def ValuationCondFilterCond : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_13
/-- 要求PrimeCharPCond_61。 -/
def ArithCond_59 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_58 → PrimeCharPCond_61
/-- 要求PrimeCharPCond_12。 -/
def ArithCond_61 : Prop := PrimeCharPCond_4 → PrimeShiftCond → PrimeCharPCond_12
/-- 要求PrimeCharPCond_7。 -/
def ArithCond_52 : Prop := PrimeCharPCond_13 → PrimeCharPCond_61 → FromBlocksDetCond → PrimeCharPCond_12 →
    PrimeCharPCond_7
end Arithmetic.V.SubIffFam
end
end
end

/- P.M82205 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial
/-- 汇集K、τ等数据。 -/
structure IndependentFamily : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y
/-- 给出Field的实例。 -/
instance (obj : IndependentFamily) : Field obj.K := obj.field
/-- 给出CharZero的实例。 -/
instance (obj : IndependentFamily) : CharZero obj.K := obj.charZero
/-- 给出Fintype的实例。 -/
instance (obj : IndependentFamily) : Fintype obj.τ := obj.fintype
/-- 要求基数的上界。 -/
def IndependentFamily.GradedFam (E : IndependentFamily) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSizeCore g E.y (w l)
/-- 由adjoin构造gen。 -/
abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)
namespace CardAbs
variable (G : ℕ → ℕ)
/-- 要求AlgOfSizeCore等条件同时成立。 -/
def AlgOfSizeNatAbsCond : Prop := ∀ (E : IndependentFamily) (g : ℕ) (a b : E.K), AlgOfSizeCore g E.y a → AlgOfSizeCore g E.y b →
  AlgOfSizeCore (G g) E.y (a + b) ∧ AlgOfSizeCore (G g) E.y (a * b) ∧ AlgOfSizeCore (G g) E.y (-a) ∧
      AlgOfSizeCore (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSizeCore (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSizeCore (G g) E.y (m : E.K)
/-- 要求E.K等条件同时成立。 -/
def AlgOfSizeQuotOfSizeCond : Prop := ∀ (E : IndependentFamily) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSizeCore g E.y (w l)) → QuotOfSizeCore g w x →
      AlgOfSizeCore (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g →
      (∀ i j, AlgOfSizeCore g E.y (M i j)) →
    AlgOfSizeCore (G g) E.y M.det
/-- 要求ExceptionalCore。 -/
def InrInlCarrier : Prop := ∀ (E : IndependentFamily) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.GradedFam g z →
  ¬ AlgebraicIndependent ℚ z → ExceptionalCore (G g) z
/-- 要求所需的P存在。 -/
def FamAlgebraicIndependentCond_2 : Prop := ∀ (E : IndependentFamily) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K),
  E.GradedFam g c → E.GradedFam g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ,
      BddDegA (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0
/-- 要求所需的c存在。 -/
def MatrixMvPolyCond_2 : Prop := ∀ (E : IndependentFamily) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι]
    (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSizeCore g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧
      AlgOfSizeCore g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSizeCore (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m
/-- 要求QuotOfSizeCore。 -/
def Quot : Prop := ∀ (E : IndependentFamily) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.GradedFam g w →
  AlgOfSizeCore g E.y x → x ∈ gen w → QuotOfSizeCore (G g) w x
/-- 要求所需的a存在。 -/
def Span : Prop := ∀ (E : IndependentFamily) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K) (x : E.K),
  E.GradedFam g c → E.GradedFam g z → AlgOfSizeCore g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSizeCore (G g) E.y (a j)) ∧ x = ∑ j, a j * z j
/-- 要求所需的P存在。 -/
def SmCol : Prop := ∀ (E : IndependentFamily) (g : ℕ) (x : E.K), AlgOfSizeCore g E.y x → ∃ P :
    MvPolynomial (Option E.τ) ℤ,
  BddDegA (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0
/-- 要求AlgOfSizeCore。 -/
def DerivationFamCond : Prop := ∀ (E : IndependentFamily) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K),
    E.GradedFam g (fun i => D (E.y i)) →
  AlgOfSizeCore g E.y x → AlgOfSizeCore (G g) E.y (D x)
/-- 要求所需的H存在。 -/
def MvPolyAlgOfSizeCond : Prop := ∀ (E : IndependentFamily) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι)
    (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSizeCore g E.y (w l)) → BddDegA g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧
      BddDegA (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), SpecialisesCore w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0
/-- 要求AlgOfSizeCore。 -/
def CharZeroMvPolyCond_2 : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, BddDegA g (ρ i)) →
      AevalPderivCond T ρ x →
    ∀ l, AlgOfSizeCore (G g) (fun t : T => x t) (x l)
/-- 要求所需的W存在。 -/
def Integral : Prop := ∀ (E : IndependentFamily) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (z : ι → E.K)
  (x : E.K), E.GradedFam g c → E.GradedFam g z → AlgOfSizeCore g E.y x →
      IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSizeCore (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0
/-- 要求所需的ϑ存在。 -/
def FamIsAlgebraicCond : Prop := ∀ (E : IndependentFamily) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
    (w : ι → E.K),
  E.GradedFam g c → E.GradedFam g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSizeCore (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l,
        w l ∈ IntermediateField.adjoin (gen c) {ϑ}
/-- 要求AlgOfSizeNatAbsCond等条件同时成立。 -/
def ColumnAxioms : Prop := AlgOfSizeNatAbsCond G ∧ AlgOfSizeQuotOfSizeCond G ∧ InrInlCarrier G ∧ FamAlgebraicIndependentCond_2 G ∧ Quot G ∧ Span G ∧
    SmCol G ∧ DerivationFamCond G ∧
  MvPolyAlgOfSizeCond G ∧ CharZeroMvPolyCond_2 G ∧ Integral G ∧ FamIsAlgebraicCond G
end CardAbs
end Arithmetic.V.EffectiveForm
end
end
end
