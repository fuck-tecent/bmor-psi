import Conjectures.Goldbach.AlreadRationalRadical.CoordinateMasks
import Conjectures.Goldbach.AlreadRationalRadical.SamplePathDecomposition

/-! 结合整数的素因子赋值和实对数，估计二元线性变换引起的滤过偏差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M45441 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
section
namespace ArakDeg
end ArakDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) {y z:A.M.F} {δ R:ℝ} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 证明y.step a可积 -/
theorem ArakDeg.intgGtDeg (h:A.IsFinGenerated y):Integrable fun a => d.deg (y.step a) :=
  L2F.intgGtStep3 h.1 d.deg d.degEqZero d.degEqZero2
/-- 算术度数中有0≤d.D y -/
theorem ArakDeg.valNonneg4 (h:A.IsFinGenerated y):0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
/-- 化简得d.D 0=0 -/
theorem ArakDeg.depEqOne:d.D 0 = 0 := by
  simp only [D, L2F.stepEqBot, apply_ite d.deg, d.degEqZero2, d.degEqZero, ite_self, integral_zero, neg_zero]
/-- 逐点得d.D (L2F.ofLatEl S)=-d.deg S -/
theorem ArakDeg.degE {S:A.M.Sub Unit}:d.D (L2F.ofLatEl S) = -d.deg S := by
  have e:(fun a => d.deg ((L2F.ofLatEl S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop S h₀, d.degEqZero2, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0:ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 S h₁, d.degEqZero, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0:ℝ) 1) => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 化简证核对actFil对D的影响 -/
theorem ArakDeg.actAbsEq (g:renamingGroup MAI) (h:A.IsFinGenerated y):d.D (A.toGsGeo.actFil g y) = d.D y := by
  simp only [D, GsGeo.stepEqAct, d.act g _ (h.2 _)]
/-- 推出d.D ((ξ•y).shift c)=ξ*d.D y -/
theorem ArakDeg.natAbsEqMul2 (ξ:ℝ≥0) (c:ℝ) (y:A.M.F):d.D ((ξ • y).shift c) = ξ*d.D y := by
  have shift:d.D ((ξ • y).shift c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', d.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2F.stepBd hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
/-- 比较D第1参数的影响 -/
theorem ArakDeg.mul24 (h:A.IsFinGenerated y) (hδ:0 < δ): ∃ θ ∈ Set.Ico 0 δ, d.D (y.discretize δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using L2F.inlBdLeStep h.1 hδ (fun S => -d.deg S) (by rw [d.degEqZero, neg_zero])
    (by rw [d.degEqZero2, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
/-- 分类得d.D (y.truncate a)≤d.D y -/
theorem ArakDeg.negLeNegMonoLe (h:A.IsFinGenerated y) (a:ℝ≥0):d.D (y.truncate a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.intgGtDeg h) (d.intgGtDeg (h.inlLeDist a)) fun b => ?_)
  simp only [L2F.stepE]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degEqZero2.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degEqZero.symm
include d in
/-- 分类时用b控制和 -/
theorem ArakDeg.scalarBd3 (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (ℓ:Nat.Primes) (n:A.X ℓ) (hn:(A.pl ℓ).intE n = 0) :
    (A.pl ℓ).b y n+(A.pl ℓ).b z n-A.scalarIm ℓ y z ≤ (A.pl ℓ).b (APF.RMA.box y z) n := by
  classical
  have log:0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.stepBd10 hδ (le_max_right R δ) xEqZero sr8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.grpPrimes ℓ S n) (subEqZero5 ℓ n) (subEqZero4 ℓ hn)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun hMap_8 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [stepE5 ℓ xEqZero.1 hn, stepE5 ℓ sr8.1 hn, stepE5 ℓ (xEqZero.box sr8).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [addBd86 ℓ d hS hS' n]
include d in
/-- 线性组合合并积与和的条件 -/
theorem ArakDeg.distLeIm (hδ:0 < δ) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z) (hy:StepLog y δ R) (hz:StepLog z δ R) (P:Nat.Primes) :
    dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z))^2 ≤ 8*R*A.scalarIm P y z ∧
      cPair (A.reduceFil P y) (A.reduceFil P z) ≤ cPair y z+4*R*A.scalarIm P y z := by
  have hR:0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg FMS.rank (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [FMS.rank_bot, ← FMS.mass, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := L2F.distLeMes (res11 P (hy.box hδ hz)).exComputableCase
    ((res11 P hy).box hδ (res11 P hz)).exComputableCase
  have h₃ := mul_le_mul_of_nonneg_left (d.mesLeIm hδ xEqZero sr8 hy hz P) (by linarith:0 ≤ 2*(R+R))
  rw [res3, powEqMat, powEqMat, res3, res3] at h₂
  constructor <;> linarith
variable (ν:CharZeroInj A) {S:A.M.Sub ι}
include d in
/-- 线性组合证A.evalNeSupp非负 -/
theorem ArakDeg.valNonneg180 (ℓ:Nat.Primes) (t:Matrix κ ι ℤ) (hS:A.StepGen S) (n:A.X ℓ) :
    0 ≤ A.evalNeSupp ℓ t S n := by
  have pure := (A.isPurerank ℓ (restrictedKernel t S)).1
  rw [sms4] at pure
  have h := CSys.smsBd2 t (A.isPurerank ℓ S).1 pure (A.isPurerank ℓ (AGG.ratIm t S)).1 (A.map_realize_le ℓ t S)
    (matNe ℓ (d.summable t S hS)) n.pt.2
  simp only [evalNeSupp, localDefect, grpPrimes, sms4]
  linarith
/-- 化简得A.evalNeSupp ℓ t S n=0 -/
theorem AGG.valEqZero742 [DecidableEq ι] (ℓ:Nat.Primes) {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ}
    (h:s*t = 1) (S:A.M.Sub ι) (n:A.X ℓ):A.evalNeSupp ℓ t S n = 0 := by
  rw [evalNeSupp, toRealE, localImInverse ℓ h, bot19 h, subEqZero5, evalNe6 ℓ h]
  simp
/-- 环化简，将d.intDefect化为和 -/
theorem ArakDeg.intEqEvalNe (t:Matrix κ ι ℤ) (hS:A.StepGen S) :
    d.intDefect S t = d.degSupp ν S-d.degSupp ν (restrictedKernel t S)-d.degSupp ν (AGG.ratIm t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ*A.evalNeSupp ℓ t S (ν.n ℓ) +
        ∑' ℓ:{ℓ:Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1*A.localDefect ℓ.1 t S) := by
  rw [intDefect, AGG.globalDefect, ← (summGtLog (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [degSupp, evalNeSupp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
/-- 用d.intDefect控制对数 -/
theorem ArakDeg.evalNeLeInt (t:Matrix κ ι ℤ) (hS:A.StepGen S) (s:Finset Nat.Primes) (hs:Disjoint s ν.supp) :
    d.degSupp ν S-d.degSupp ν (restrictedKernel t S)-d.degSupp ν (AGG.ratIm t S) + ∑ ℓ ∈ s, Real.log ℓ*A.localDefect ℓ t S ≤
      d.intDefect S t := by
  classical
  have tau: ∑ ℓ ∈ s, Real.log ℓ*A.localDefect ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ*A.localDefect ℓ t S ≤ A.globalDefect t S := by
    rw [← Finset.sum_union hs]
    exact (summGtLog (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have domDeg:0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ*A.evalNeSupp ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.valNonneg180 ℓ t hS _)
  simp only [evalNeSupp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at domDeg
  simp only [intDefect, degSupp]
  linarith
/-- 将degSupp值化为d.deg S -/
theorem ArakDeg.trivEqDeg (S:A.M.Sub ι):d.degSupp (CharZeroInj.triv A) S = d.deg S := by simp [degSupp, CharZeroInj.triv]
/-- 将suppLog值化为d.D y -/
theorem ArakDeg.trivE (y:A.M.F):d.suppLog (CharZeroInj.triv A) y = d.D y := by simp [suppLog, CharZeroInj.triv]
/-- 化简证d.degSupp为零 -/
theorem ArakDeg.subEqZero9:d.degSupp ν (⊥ : A.M.Sub ι) = 0 := by simp [degSupp, d.degEqZero, subEqZero5]
/-- 化简证d.degSupp为零 -/
theorem ArakDeg.subEqZero11:d.degSupp ν (⊤ : A.M.Sub ι) = 0 := by simp [degSupp, d.degEqZero2, subEqZero4 _ (ν.intE _)]
/-- 将d.intDefect化为差 -/
theorem ArakDeg.intEqDeg [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (hS:A.StepGen S) :
    d.intDefect S t = d.degSupp ν S-d.degSupp ν (AGG.ratIm t S) := by
  rw [d.intEqEvalNe ν t hS, bot19 h, d.subEqZero9]
  simp [valEqZero742 _ h, toRealE, localImInverse _ h]
/-- 环化简，将d.degSupp化为和 -/
theorem ArakDeg.add140 {S':A.M.Sub κ} (hS:A.StepGen S) (hS':A.StepGen S') :
    d.degSupp ν (dirSp S S') = d.degSupp ν S+d.degSupp ν S' := by
  simp only [degSupp, d.directSum S S' hS hS', add266, mul_add, Finset.sum_add_distrib]
  ring
/-- 将d.degSupp展开为求和 -/
theorem ArakDeg.suppEqSum2 {U:ι → A.M.Sub Unit} (h: ∀ j, A.StepGen (U j)) :
    d.degSupp ν (BinFm.piSp U) = ∑ j, d.degSupp ν (U j) := by
  simp only [degSupp, d.deg3 h, sum69, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
/-- 环化简，把d.suppLog化为积分 -/
theorem ArakDeg.step41 (h:A.IsFinGenerated y):d.suppLog ν y = -∫ a, d.degSupp ν (y.step a) := by
  have int: ∀ ℓ:Nat.Primes, Integrable fun a => Real.log ℓ*A.grpPrimes ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (L2F.intgGtStep3 h.1 (fun S => A.grpPrimes ℓ S (ν.n ℓ)) (subEqZero5 ℓ _) (subEqZero4 ℓ (ν.intE ℓ))).const_mul _
  simp only [suppLog, D, degSupp, stepE5 _ h.1 (ν.intE _)]
  rw [integral_add (d.intgGtDeg h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
/-- 把d.suppLog化为和式 -/
theorem ArakDeg.ioc2 (h:A.IsFinGenerated y) {R:ℕ} (hy:BinFm.IntStep y R) :
    d.suppLog ν y = -∑ i ∈ Finset.Ioc (-(R:ℤ)) R, d.degSupp ν (y.step i) := by
  rw [d.step41 ν h, (suppMonomialIff.2 hy).stepEqIoc one_pos (d.degSupp ν) (d.subEqZero9 ν)
    (d.subEqZero11 ν) (mul_one _).ge]
  simp
/-- 将(A.pl ℓ).b y n展开为有限和 -/
theorem AGG.ioc3 (ℓ:Nat.Primes) {R:ℕ} (hy:BinFm.IntStep y R) (n:A.X ℓ)
    (hn:(A.pl ℓ).intE n = 0):(A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R:ℤ)) R, A.grpPrimes ℓ (y.step i) n := by
  have hy' := suppMonomialIff.2 hy
  rw [stepE5 ℓ (hy'.finFldRange one_pos) hn,
    hy'.stepEqIoc one_pos (fun S => A.grpPrimes ℓ S n) (subEqZero5 ℓ n) (subEqZero4 ℓ hn) (mul_one _).ge]
  simp
/-- 用对数控制d.suppLog -/
theorem ArakDeg.logBd30 {C:ℝ} (hC:d.LogLog C) (hδ:0 < δ) (hR:δ ≤ R) (xEqZero:A.IsFinGenerated y) (sr8:A.IsFinGenerated z)
    (hy:StepLog y δ R) (hz:StepLog z δ R) :
    d.suppLog ν (APF.RMA.box y z) ≤ d.suppLog ν y+d.suppLog ν z+C*R*Real.log (2*R/δ) := by
  have box := hC y z δ R hδ hR xEqZero sr8 hy hz
  have part := (d.summGtLog2 hδ xEqZero sr8 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_:ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.scalarBd3 hδ xEqZero sr8 hy hz ℓ (ν.n ℓ) (ν.intE ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [primesLog] at box
  simp only [suppLog]
  linarith
/-- 将A.mvP4 u y z展开为有限和 -/
theorem AGG.mvPEqSum2 {u:ℤ} (_hu:u ≠ 0) (y z:A.M.F) (s:Finset Nat.Primes)
    (hs: ∀ ℓ:Nat.Primes, ((ℓ:ℕ):ℤ) ∣ u → ℓ ∈ s):A.mvP4 u y z = ∑ ℓ ∈ s, A.logInt ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.logInt ℓ u y z = 0
  rw [logInt, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).intgIdL z z).2.2.2.1, GeoPlace.valEqZero16, mul_zero]
/-- 用对数控制绝对值 -/
theorem AGG.mvPLog {u:ℤ} (hu:u ≠ 0) (y z:A.M.F) :
    |A.mvP4 u y z| ≤ Real.log |(u:ℝ)| * (radius z.negShift*radius y.negShift) := by
  have fin:{ℓ:Nat.Primes | ((ℓ:ℕ):ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one: ∀ ℓ:Nat.Primes, |A.logInt ℓ u y z| ≤
      Real.log ℓ*padicValInt ℓ u*(radius z.negShift*radius y.negShift) := fun ℓ => by
    obtain ⟨-, -, mvPEqLam, base, -⟩ := (A.pl ℓ).intgIdL z z
    have h := (A.pl ℓ).distBd13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z))
    rw [← base, mvPEqLam (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [logInt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [mvPEqSum2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valNN _) (valNN _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasInt u)
end
end APF
end
end

/- P.M24916 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace RedEmptyLeft
open BinFm SMS.Sub
variable {k:ℕ}
/-- 通过Σ构造TruncCarrier -/
abbrev TruncCarrier (R:Fin k → ℕ):Type := Σ v, Fin (2*R v)
/-- 将Fintype.card化为积 -/
theorem cardEqSum2 (R:Fin k → ℕ):Fintype.card (TruncCarrier R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]
/-- 构造矩阵co -/
def co (exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R:Fin k → ℕ) (e:ℕ):Matrix (TruncCarrier R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2*R i.1) e*symMat (exIsFac i.1).adjugate e) i.2 j
section Field
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由piSp构造lam -/
def lam (z:Fin k → M.F) (R:Fin k → ℕ):M.Sub (TruncCarrier R) := piSp fun i => (z i.1).step (R i.1-i.2)
/-- 用外延性，把matZ化为mat66 -/
theorem trunc12 {g:Matrix (Fin 2) (Fin 2) ℤ} (hg:g.det = 1) (q e:ℕ) :
    matZ K (trunc ℤ q e*symMat g.adjugate e) = mat66 (matZ K g) q e := by
  have inv:symMat g.adjugate e*symMat g e = 1 := by
    rw [← matE16, Matrix.mul_adjugate, hg, one_smul, matEqOne3]
  have hCastHom12 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), mat35 _ g] at hCastHom12
  have cut:(trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [mat66, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv hCastHom12).symm)
variable (D:Data M k) {exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ}
/-- 用外延性，把matZ化为Matrix.of -/
theorem mat817 (hg: ∀ v, D.g v = matZ K (exIsFac v)) (one: ∀ v, (exIsFac v).det = 1) (e:ℕ) :
    matZ K (co exIsFac D.R e) = Matrix.of fun i j => mat66 (D.g i.1) (2*D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← trunc12 (one i.1)]
  rfl
/-- 按定义，把D.sections化为逆像 -/
theorem lam7 (hg: ∀ v, D.g v = matZ K (exIsFac v)) (one: ∀ v, (exIsFac v).det = 1) (e:ℕ) :
    D.sections e = (lam D.z D.R).comap (matZ K (co exIsFac D.R e)) := by
  refine aEqB fun x => ?_
  simp only [D.comapSm11, mat817 D hg one, FMS.iffInfLeFin, sysActIff, mulEqPr, lam, iffEquiv, Sigma.forall]
  rfl
/-- 改写证映射为顶元 -/
theorem subEqTop12 (hg: ∀ v, D.g v = matZ K (exIsFac v)) (one: ∀ v, (exIsFac v).det = 1) {e:ℕ} (he:2*D.sumR ≤ e) :
    (⊤ : M.Sub (Fin e)).map (matZ K (co exIsFac D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩: ∃ e', e = e' + ∑ v, 2*D.R v :=
    ⟨e-2*D.sumR, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [mat817 D hg one]
  exact (mat160 D.g D.det D.pairwise_point_ne (fun v => 2*D.R v) e).1
end Field
/-- 分情形时用B*(2*H)控制绝对值 -/
theorem coeffLeMul5 {p:ℤ[X]} {B H a b:ℤ} (hp: ∀ i, |p.coeff i| ≤ B) (ha: |a| ≤ H) (hb: |b| ≤ H)
    (i:ℕ): |(p*(C a*X+C b)).coeff i| ≤ B*(2*H) := by
  have hB:0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term: ∀ {c:ℤ} (_: |c| ≤ H) j, |p.coeff j*c| ≤ B*H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have mvPPoly4: |(p*C a*X).coeff i| ≤ B*H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p*C a*X).coeff i) (p.coeff i*b), term hb i]
/-- 归纳时用B*(2*H)^n控制绝对值 -/
theorem coeffLePow4 {p:ℤ[X]} {B H a b:ℤ} (hp: ∀ i, |p.coeff i| ≤ B) (ha: |a| ≤ H) (hb: |b| ≤ H)
    (n i:ℕ): |(p*(C a*X+C b)^n).coeff i| ≤ B*(2*H)^n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact coeffLeMul5 ih ha hb i
/-- 推出|symMat g e i j|≤(2*H)^(e-1) -/
theorem coeffOne {g:Matrix (Fin 2) (Fin 2) ℤ} {H:ℤ} (hg: ∀ i j, |g i j| ≤ H) (e:ℕ) (i j:Fin e) :
    |symMat g e i j| ≤ (2*H)^(e-1) := by
  have one: ∀ i, |(1:ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeffLePow4 (coeffLePow4 one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e-1-j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h
open AGG hiding X
variable {A:AGG} (E:SuppDeg A k)
/-- 改写得|E.exIsFac v i j|≤E.H -/
theorem natAbsLeLe (v:Fin k) (i j:Fin 2): |E.exIsFac v i j| ≤ E.H := by
  have le:(E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
    Finset.le_sup (f := fun p:Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)
/-- 用外延性得1≤E.H -/
theorem oneBd4 (hR:1 ≤ E.sumR):1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero:E.exIsFac v = 0 := by
    ext i j
    simpa [h] using natAbsLeLe E v i j
  simpa [zero] using E.one v
/-- 构造StepLog2所需见证 -/
theorem adjAdjugate (e:ℕ):StepLog2 (matZ ℚ (co E.exIsFac E.R e)) ((2*E.H)^(e-1)) := by
  rintro ⟨v, i⟩ j
  have adj: ∀ a b, |(E.exIsFac v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natAbsLeLe E v _ _
  have int: |co E.exIsFac E.R e ⟨v, i⟩ j| ≤ (2*E.H)^(e-1) := by
    rw [co, Matrix.mul_apply]
    by_cases h:(i:ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using coeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int
/-- 推出A.StepGen (lam E.z E.R) -/
theorem lam20:A.StepGen (lam E.z E.R) := submSys fun i => (E.fin i.1).2 _
/-- 把A.red化为lam -/
theorem redEqLam (P:Nat.Primes):A.red P (lam E.z E.R) = lam (fun v => A.reduceFil P (E.z v)) E.R := redEqMonomial P _
/-- 由sum_nbij'推得iocEqRange -/
theorem iocEqRange (R:ℕ) (f:ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R:ℤ)) R, f i = ∑ j ∈ Finset.range (2*R), f (R-j) := by
  refine Finset.sum_nbij' (fun i => (R-i).toNat) (fun j => R-j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R-i:ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp
/-- 逐项，将d.degSupp展开为求和 -/
theorem lamEqSum (d:ArakDeg A) (ν:CharZeroInj A):d.degSupp ν (lam E.z E.R) = ∑ v, -d.suppLog ν (E.z v) := by
  rw [lam, d.suppEqSum2 ν fun i:TruncCarrier E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.ioc2 ν (E.fin v) (E.int v), neg_neg, iocEqRange _ fun a => d.degSupp ν ((E.z v).step a),
    Finset.sum_range]
end RedEmptyLeft
end APF
end
end

/- P.M79814 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace ResTriv
open BinFm SMS.Sub
variable {k:ℕ}
/-- 由polyMat构造mat95 -/
def mat95 (e e':ℕ):Matrix (Fin e') (Fin e × Fin (e'-e+1)) ℤ :=
  fun r p => polyMat (X^(p.2:ℕ)) e e' r p.1
/-- 用连乘定义matMat9 -/
def matMat9 (exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R:Fin k → ℕ):ℤ[X] := ∏ v, rowPoly (exIsFac v) 0^(2*R v)
section Field
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 逐点，把映射化为上确界 -/
theorem smsEqSub3 {ι κ J:Type} [Fintype ι] [Fintype κ] [Fintype J] (t:J → Matrix κ ι K)
    (S:J → M.Sub ι) :
    ((SMS.Sub.pi S).map (Matrix.of fun r p => t p.2 r p.1):M.Sub κ) = ⨆ j, ((S j).map (t j):M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split:arAct M.W (Matrix.of fun r (p:ι × J) => t p.2 r p.1) x =
        ∑ j, arAct M.W (t j) fun i => x (i, j) := by
      funext r
      simp [arEqSum, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j):M.Sub κ)) j :) ⟨_, smsIff.1 hx j, rfl⟩
  · have block:t j =
        (Matrix.of fun r (p:ι × J) => t p.2 r p.1)*(mat76 K fun i:ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, mat76]
    rw [block, ← SMS.Sub.hIdL]
    exact SMS.Sub.monoE _ (matLeProdSubms S j)
variable (D:Data M k) {exIsFac:Fin k → Matrix (Fin 2) (Fin 2) ℤ}
/-- 由mat95推得sms19 -/
theorem sms19 (e e':ℕ) :
    D.generatedSections e e' = (SMS.Sub.pi fun _:Fin (e'-e+1) => D.sections e).map (matZ K (mat95 e e')) := by
  rw [Data.generatedSections, ← smsEqSub3]
  congr 1
  ext r p
  simpa [mat95] using (congrFun₂ (matE66 (Int.castRingHom K) (X^(p.2:ℕ)) e e') r p.1).symm
/-- 把matZ化为polyMat -/
theorem mat809 (hg: ∀ v, D.g v = matZ K (exIsFac v)) (e e':ℕ) :
    matZ K (polyMat (matMat9 exIsFac D.R) e e') = polyMat D.vanPoly e e' := by
  refine (matE66 (Int.castRingHom K) _ e e').trans (congrArg (polyMat · e e') ?_)
  simp [matMat9, Data.vanPoly, rowPoly, hg, Polynomial.map_prod]
/-- 把阶梯值化为映射 -/
theorem stepEqSubmSys2 [Infinite K] (hg: ∀ v, D.g v = matZ K (exIsFac v)) {p:ℤ × ℤ} (hp:((p.1:K), (p.2:K)) ≠ 0)
    {j:ℕ} (hj:j < 2*D.sumR) :
    (D.saturatedFil.fiber (p.1, p.2)).step (D.sumR-j) =
      (((SMS.Sub.pi fun _ => D.sections (j+1)).map (matZ K (mat95 (j+1) (j+1+2*D.sumR)))).comap
        (matZ K (polyMat (matMat9 exIsFac D.R) (j+1) (j+1+2*D.sumR)))).map (matZ K (monomialRow p (j+1))) := by
  have idx:D.sectionAt (D.sumR-j) = j+1 := by
    rw [Data.sectionAt, show (D.sumR-j:ℝ) = ((D.sumR-j:ℤ):ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.stepE4, idx, D.isSaturatedE _ hp, Data.saturatedFam, min_eq_left (by omega), ← sms19, mat809 D hg]
  exact congrArg (SMS.Sub.map · _) (mat69 (Int.castRingHom K) p _).symm
end Field
/-- 分类验证StepLog2 -/
theorem mat300 (e e':ℕ):StepLog2 (matZ ℚ (mat95 e e')) 1 := by
  intro r p
  simp only [mat95, polyMat, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp
/-- 转换数域验证StepLog2 -/
theorem maxNatAbsA (p:ℤ × ℤ) (j:ℕ) :
    StepLog2 (matZ ℚ (monomialRow p (j+1))) ((max p.1.natAbs p.2.natAbs:ℕ)^j) := by
  intro u i
  have nat:(monomialRow p (j+1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs^j := by
    rw [monomialRow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat
variable {A:AGG} (E:AGG.SuppDeg A k)
/-- 用(2*E.H)的幂控制绝对值 -/
theorem matMatLePow (i:ℕ): |(matMat9 E.exIsFac E.R).coeff i| ≤ (2*E.H)^(2*E.sumR) := by
  have part: ∀ (s:Finset (Fin k)) (i:ℕ),
      |(∏ v ∈ s, rowPoly (E.exIsFac v) 0^(2*E.R v)).coeff i| ≤ (2*E.H)^(2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s hvAux ih =>
      intro i
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux, mul_comm, mul_add, add_comm, pow_add]
      exact RedEmptyLeft.coeffLePow4 ih (RedEmptyLeft.natAbsLeLe E v 0 0) (RedEmptyLeft.natAbsLeLe E v 0 1) _ i
  exact part Finset.univ i
/-- 用matMatLePow推出StepLog2 -/
theorem matMatMat (e e':ℕ) :
    StepLog2 (matZ ℚ (polyMat (matMat9 E.exIsFac E.R) e e')) ((2*E.H)^(2*E.sumR)) := by
  intro r i
  have int: |polyMat (matMat9 E.exIsFac E.R) e e' r i| ≤ (2*E.H)^(2*E.sumR) := by
    rw [polyMat, coeff_mul_X_pow']
    split_ifs
    · exact matMatLePow E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int
end ResTriv
end APF
end
end

/- P.M78848 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open RMA AGG
/-- 由mem_range推得iocEqRange -/
theorem iocEqRange (R:ℕ) (f:ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R:ℤ)) R, f i = ∑ j:Fin (2*R), f (R-j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R-j)]
  refine (Finset.sum_nbij (fun j:ℕ => (R:ℤ)-j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R-i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl
/-- 通过subtype构造idealNeZero -/
def idealNeZero (u:ℕ):Finset Nat.Primes := u.primeFactors.subtype Nat.Prime
/-- 用(ℓ:ℕ)∣u刻画ℓ -/
theorem asIdealIff {u:ℕ} (hu:u ≠ 0) {ℓ:Nat.Primes}:ℓ ∈ idealNeZero u ↔ (ℓ:ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)
/-- 验证filterDisjoint -/
theorem filterDisjoint {u v:ℕ} (hu:u ≠ 0) (hvAux:v ≠ 0) (h:u.Coprime v):Disjoint (idealNeZero u) (idealNeZero v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((asIdealIff hu).1 h₁) ((asIdealIff hvAux).1 h₂))
/-- 将对数和化为Real.log u -/
theorem logE18 {u:ℕ} (hu:u ≠ 0) :
    ∑ ℓ ∈ idealNeZero u, Real.log ℓ*padicValInt ℓ u = Real.log u := by
  have h := hasInt u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((asIdealIff hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]
variable {A:AGG}
/-- 将A.mvP4 u y z展开为有限和 -/
theorem mvPEqIco {u:ℕ} (hu:u ≠ 0) (y z:A.M.F):A.mvP4 u y z = ∑ ℓ ∈ idealNeZero u, A.logInt ℓ u y z :=
  mvPEqSum2 (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (asIdealIff hu).2 (Int.natCast_dvd_natCast.1 h)
variable {z:A.M.F} {R:ℕ}
/-- 算术度数中有radius z≤R -/
theorem filterLeB (hz:BinFm.IntStep z R):radius z ≤ R :=
  (suppMonomialIff.2 hz).exComputableCase.filterLeB R.cast_nonneg A.mass.le
/-- 推出radius z.negShift≤R -/
theorem rBd2 (hz:BinFm.IntStep z R):radius z.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.mass z).trans (filterLeB hz)
/-- 算术度数中有|z.mom1|≤R -/
theorem rBd5 (hz:BinFm.IntStep z R): |z.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.mass z).trans (filterLeB hz)
/-- 用差定义sub50 -/
def sub50 (z:A.M.F) (R:ℕ) (j:Fin (2*R)):ℝ := 1-FMS.rank (z.step (R-j))
/-- sub50 z R j属于Set.Icc -/
theorem iccMem11 (j:Fin (2*R)):sub50 z R j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ((FMS.powSucc le_top).trans_eq A.mass), sub_le_self _ (FMS.valNonneg5 _)⟩
/-- 环化简得∑j,sub50 z R j=R-z.mom1 -/
theorem range61 (hz:BinFm.IntStep z R): ∑ j, sub50 z R j = R-z.mom1 := by
  have h := hz.addEqRange
  rw [← Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R-i)), A.mass] at h
  simp only [sub50, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
/-- 用有限和定义schemeSetting -/
def schemeSetting (z:A.M.F) (R:ℕ):ℝ := ∑ j:Fin (2*R), sub50 z R j*j
/-- 推出0≤schemeSetting z R -/
theorem schemeNonneg:0 ≤ schemeSetting z R := Finset.sum_nonneg fun j _ => mul_nonneg (iccMem11 j).1 (Nat.cast_nonneg _)
/-- 环化简得schemeSetting z R≤2*R^2 -/
theorem schemeLePow:schemeSetting z R ≤ 2*R^2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (iccMem11 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j:ℝ), ← Nat.cast_sum]
  have h:(∑ i ∈ Finset.range (2*R), i)*2 ≤ 2*R^2*2 := (Finset.sum_range_id_mul_two (2*R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos
/-- 环化简，把求和化为差 -/
theorem sumEqSetting (hz:BinFm.IntStep z R) {f:Fin (2*R) → ℝ} (α β:ℝ) (hf: ∀ j, f j = α-β*j) :
    ∑ j, sub50 z R j*f j = α*(R-z.mom1)-β*schemeSetting z R := by
  rw [← range61 hz, schemeSetting, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring
/-- 用对数控制lamBinEnt m -/
theorem logBd25 {m n:ℕ} (hn:1 ≤ n) (h:m ≤ 8*n^2):lamBinEnt m ≤ 32*n^2*Real.log (2*n) := by
  have hn:(1:ℝ) ≤ n := by exact_mod_cast hn
  refine (monotone4 h).trans ?_
  have:Real.log (2*(8*n^2)) ≤ 4*Real.log (2*n) :=
    calc Real.log (2*(8*n^2)) ≤ Real.log ((2*n)^4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4*Real.log (2*n) := by rw [Real.log_pow]; norm_num
  rw [lamBinEnt]
  push_cast
  nlinarith [sq_nonneg (n:ℝ)]
end FromColsSubTh
end APF
end
end

/- P.M32238 -/
section
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
section Lattice
variable {L:Type} [CRL L] {δ:ℝ}
/-- 用discretize定义inlAbs2 -/
def inlAbs2 (hδ:0 < δ) (w:L2F L):L2F L := ((1/2:ℝ≥0) • w).discretize δ 0 hδ
/-- 用discretize定义natAbsInlBd2 -/
def natAbsInlBd2 (hδ:0 < δ) (w:L2F L):L2F L := (((1/2:ℝ≥0) • w).shift (δ/2)).discretize δ 0 hδ
/-- 将阶梯值写作w.step值 -/
theorem step65 (hδ:0 < δ) (w:L2F L) (a:ℝ) :
    (inlAbs2 hδ w).step a = w.step ((2 * ⌈a/δ⌉ : ℤ)*δ) := by
  rw [inlAbs2, L2F.inlEqStep, L2F.stepBd (by norm_num), sub_zero]
  congr 1; push_cast; ring
/-- 将阶梯值写作w.step值 -/
theorem step77 (hδ:0 < δ) (w:L2F L) (a:ℝ) :
    (natAbsInlBd2 hδ w).step a = w.step ((2 * ⌈a/δ⌉ - 1:ℤ)*δ) := by
  rw [natAbsInlBd2, L2F.inlEqStep, L2F.natAbsEqStep, L2F.stepBd (by norm_num), sub_zero]
  congr 1; push_cast; ring
/-- 改写得⌈(i*δ)/δ⌉=i -/
theorem mulEqI (hδ:0 < δ) (i:ℤ): ⌈(i*δ)/δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
/-- 多项式估算得StepLog y δ (r*δ) -/
theorem mulEqTopIff (hδ:0 < δ) {r:ℕ} {w y:L2F L} (hw:StepLog w δ (r*δ+r*δ)) {j:ℤ} (h₀:0 ≤ j)
    (h₁:j ≤ 1) (hy: ∀ a, y.step a = w.step ((2 * ⌈a/δ⌉ - j:ℤ)*δ)):StepLog y δ (r*δ) := by
  have j₀:(0:ℝ) ≤ j := by exact_mod_cast h₀
  have j₁:(j:ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, mulEqI hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r*δ) = ((-r:ℤ):ℝ)*δ by push_cast; ring, mulEqI hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt:(r:ℤ) < ⌈a/δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le:(r:ℝ)+1 ≤ ⌈a/δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
/-- 改写传递StepLog条件 -/
theorem leZeroLeOne (hδ:0 < δ) {r:ℕ} {w:L2F L} (hw:StepLog w δ (r*δ+r*δ)) :
    StepLog (inlAbs2 hδ w) δ (r*δ) :=
  mulEqTopIff hδ hw le_rfl zero_le_one fun a => by rw [step65, sub_zero]
/-- 算术度数中传递StepLog条件 -/
theorem zeroLeOneLeRfl2 (hδ:0 < δ) {r:ℕ} {w:L2F L} (hw:StepLog w δ (r*δ+r*δ)) :
    StepLog (natAbsInlBd2 hδ w) δ (r*δ) :=
  mulEqTopIff hδ hw zero_le_one le_rfl (step77 hδ w)
/-- 双射换元核对两个和式 -/
theorem ioc12 (f:ℤ → ℝ) (r:ℕ) :
    ∑ i ∈ Finset.Ioc (-(r:ℤ)) r, f (2*i) + ∑ i ∈ Finset.Ioc (-(r:ℤ)) r, f (2*i-1) =
      ∑ i ∈ Finset.Ioc (-((2*r:ℕ):ℤ)) (2*r:ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2*r:ℕ):ℤ)) (2*r:ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2*i) (fun i _ => i/2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2*i-1) (fun i _ => (i+1)/2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
/-- 线性组合，将和展开为积分 -/
theorem step83 (hδ:0 < δ) {r:ℕ} {w:L2F L} (hw:StepLog w δ (r*δ+r*δ)) (χ:L → ℝ)
    (h₀:χ ⊥ = 0) (h₁:χ ⊤ = 0) :
    (∫ a, χ ((inlAbs2 hδ w).step a)) + ∫ a, χ ((natAbsInlBd2 hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(leZeroLeOne hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl, (zeroLeOneLeRfl2 hδ hw).stepEqIoc hδ χ h₀ h₁ le_rfl,
    hw.stepEqIoc hδ χ h₀ h₁ (r := 2*r) (by push_cast; linarith), ← mul_add,
    ← ioc12 (fun i => χ (w.step (i*δ))) r]
  simp only [step65, step77, mulEqI hδ]
/-- 将数乘写作mid值 -/
theorem mid16 (y z:L2F L):(1/2:ℝ≥0) • (APF.RMA.box y z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
variable (hm:totalRank L = 1)
include hm
/-- 用和控制半径 -/
theorem inlLeAdd (hδ:0 < δ) (x:L2F L):radius (x.discretize δ 0 hδ).negShift ≤ radius x.negShift+δ := by
  have opTgt := (L2F.distBd2 hm _ _).trans (L2F.distLeMul (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at opTgt
  linarith [dist_triangle (x.discretize δ 0 hδ).negShift x.negShift 0, show radius x.negShift = dist x.negShift 0 from rfl,
    show radius (x.discretize δ 0 hδ).negShift = dist (x.discretize δ 0 hδ).negShift 0 from rfl]
/-- 改写得radius y.negShift≤R -/
theorem rBd7 {y:L2F L} {R:ℝ} (hR:0 ≤ R) (hy:StepLog y δ R):radius y.negShift ≤ R := by
  have := L2F.powBd60 hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (L2F.rBd2 hm y).trans (abs_le_of_sq_le_sq' this hR).2
/-- 用和控制幂 -/
theorem powLeDist8 {y z u:L2F L} {R:ℝ} (hδ:0 < δ) (hR:δ ≤ R) (hy:StepLog y δ R) (hz:StepLog z δ R)
    (hu:radius u.negShift ≤ radius (mid y z).negShift+δ) :
    radius u.negShift^2 ≤ (radius y.negShift^2+radius z.negShift^2)/2-dist y.negShift z.negShift^2/4+3*R*δ := by
  have midFrame:0 ≤ R := hδ.le.trans hR
  have cn := L2F.midLeDist hm y z
  have ry := pow_le_pow_left₀ (valNN _) (rBd7 hm midFrame hy) 2
  have algebraMapEqSingle := pow_le_pow_left₀ (valNN _) (rBd7 hm midFrame hz) 2
  have zMod_10:radius (mid y z).negShift ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.negShift z.negShift)]) midFrame).2
  have := pow_le_pow_left₀ (valNN _) hu 2
  nlinarith
/-- 用和控制半径 -/
theorem midBd3 (hδ:0 < δ) (y z:L2F L):radius (inlAbs2 hδ (APF.RMA.box y z)).negShift ≤ radius (mid y z).negShift+δ := by
  rw [inlAbs2, mid16]; exact inlLeAdd hm hδ _
/-- 用和控制半径 -/
theorem midBd4 (hδ:0 < δ) (y z:L2F L):radius (natAbsInlBd2 hδ (APF.RMA.box y z)).negShift ≤ radius (mid y z).negShift+δ := by
  rw [natAbsInlBd2, mid16, ← L2F.natAbs6 hm (mid y z) (δ/2)]; exact inlLeAdd hm hδ _
end Lattice
variable {A:AGG} (d:ArakDeg A) (ν:A.CharZeroInj)
/-- 用条件集定义TendstoSum -/
def TendstoSum (A:AGG) (δ R:ℝ):Set A.M.F := {y | A.IsFinGenerated y ∧ StepLog y δ R}
/-- 用差定义maxLeRange -/
def maxLeRange (Λ:ℝ) (y:A.M.F):ℝ := -d.suppLog ν y-Λ/2*radius y.negShift^2
/-- 推出totalRank (A.M.Sub Unit)=1 -/
theorem matE7 (A:AGG):totalRank (A.M.Sub Unit) = 1 := A.mass
/-- inlAbs2 hδ w满足A.IsFinGenerated -/
theorem smSmul {δ:ℝ} (hδ:0 < δ) {w:A.M.F} (sm37:A.IsFinGenerated w):A.IsFinGenerated (inlAbs2 hδ w) :=
  (sm37.smul _).inlBd 0 hδ
/-- 传递A.IsFinGenerated条件 -/
theorem smSmul2 {δ:ℝ} (hδ:0 < δ) {w:A.M.F} (sm37:A.IsFinGenerated w):A.IsFinGenerated (natAbsInlBd2 hδ w) :=
  ((sm37.smul _).natAbsA _).inlBd 0 hδ
/-- 将和写作d.suppLog值 -/
theorem add603 {δ:ℝ} (hδ:0 < δ) {r:ℕ} {w:A.M.F} (sm37:A.IsFinGenerated w) (hw:StepLog w δ (r*δ+r*δ)) :
    d.suppLog ν (inlAbs2 hδ w)+d.suppLog ν (natAbsInlBd2 hδ w) = d.suppLog ν w := by
  rw [d.step41 ν sm37, d.step41 ν (smSmul hδ sm37), d.step41 ν (smSmul2 hδ sm37),
    ← step83 hδ hw (d.degSupp ν) (d.subEqZero9 ν) (d.subEqZero11 ν), neg_add]
/-- 选取u控制对数 -/
theorem distBd152 {C δ Λ:ℝ} (hC:d.LogLog C) (hδ:0 < δ) (hΛ:0 ≤ Λ) {r:ℕ} (hr:δ ≤ r*δ)
    {y z:A.M.F} (hy:y ∈ TendstoSum A δ (r*δ)) (hz:z ∈ TendstoSum A δ (r*δ)) :
    ∃ u ∈ TendstoSum A δ (r*δ), (maxLeRange d ν Λ y+maxLeRange d ν Λ z)/2+Λ*dist y.negShift z.negShift^2/8 -
      (C*(r*δ)*Real.log (2*(r*δ)/δ)/2+3/2*Λ*(r*δ)*δ) ≤ maxLeRange d ν Λ u := by
  have sm37 := hy.1.box hz.1
  have hw := StepLog.box hδ hy.2 hz.2
  have box := d.logBd30 ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have sum11 := add603 d ν hδ sm37 hw
  have even := mul_le_mul_of_nonneg_left
    (powLeDist8 (matE7 A) hδ hr hy.2 hz.2 (midBd3 (matE7 A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (powLeDist8 (matE7 A) hδ hr hy.2 hz.2 (midBd4 (matE7 A) hδ y z)) hΛ
  rcases le_total (d.suppLog ν (inlAbs2 hδ (APF.RMA.box y z))) (d.suppLog ν (natAbsInlBd2 hδ (APF.RMA.box y z))) with le | le
  · refine ⟨_, ⟨smSmul hδ sm37, leZeroLeOne hδ hw⟩, ?_⟩
    simp only [maxLeRange]
    linarith
  · refine ⟨_, ⟨smSmul2 hδ sm37, zeroLeOneLeRfl2 hδ hw⟩, ?_⟩
    simp only [maxLeRange]
    linarith
end CastSeparable
end APF
end
end

/- P.M66684 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace RedEmptyLeft
open AGG SMS.Sub Matrix
variable {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- 取evalNeElim为fromCols t (-1) -/
def evalNeElim {R:Type} [CommRing R] (t:Matrix κ ι R):Matrix κ (ι ⊕ κ) R := fromCols t (-1)
omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
/-- 化简证matZ与evalNeElim换序 -/
theorem oneApplyEq (R:Type) [CommRing R] (t:Matrix κ ι ℤ):matZ R (evalNeElim t) = evalNeElim (matZ R t) := by
  ext k (i | j) <;> simp [Matrix.one_apply, evalNeElim]
section Graph
variable {K:Type} [Field K] {M:FMS.{0} K} (t:Matrix κ ι K) (Λ:M.Sub κ)
/-- 用交定义evalNeEqSm -/
abbrev evalNeEqSm:M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).directSum Λ ⊓ comap (evalNeElim t) ⊥
omit [DecidableEq ι] in
/-- 化简证属于evalNeEqSm的判据 -/
theorem comapIffInr {x:ι ⊕ κ → M.W}:x ∈ (evalNeEqSm t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ arAct M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [iffIff, dirIffInl, xMemSub, true_and, sysActIff, subIff3, evalNeElim, arAct6, arAct11, arEqEval,
    (add_neg_eq_zero)]
/-- 按定义，把映射化为Λ.comap t -/
theorem fromEqSm:(evalNeEqSm t Λ).map (fromCols (1:Matrix ι ι K) (0:Matrix ι κ K)) = Λ.comap t := by
  refine aEqB fun y => ?_
  simp only [specIffTop, comapIffInr, sysActIff, arAct6, arEqEval, arEqZero, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (arAct M.W t y), ⟨hy, rfl⟩, rfl⟩
/-- 逐点证交为底元 -/
theorem comapEqBot8:evalNeEqSm t Λ ⊓ comap (fromCols (1:Matrix ι ι K) (0:Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => subIff3.2 ?_
  obtain ⟨hx, h₀⟩ := iffIff.1 hx
  rw [sysActIff, subIff3, arAct6, arEqEval, arEqZero, add_zero] at h₀
  have h₁ := ((comapIffInr t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm
/-- 将FMS.rank化为秩 -/
theorem selLeRfl:FMS.rank (evalNeEqSm t Λ) = FMS.rank (M := M) (Λ.comap t) := by
  rw [FMS.rankMapKer (fromCols (1:Matrix ι ι K) (0:Matrix ι κ K)), fromEqSm, comapEqBot8, FMS.rank_bot, add_zero]
omit [DecidableEq ι] in
/-- 改写证映射为顶元 -/
theorem subEqTop14 (h:(⊤ : M.Sub ι).map t = ⊤):((⊤ : M.Sub ι).directSum Λ).map (evalNeElim t) = ⊤ := by
  rw [evalNeElim, directSumSubmsId, h, top_sup_eq]
end Graph
variable {A:AGG} (t:Matrix κ ι ℤ) {Λ:A.M.Sub κ}
omit [DecidableEq ι] in
/-- 改写求restrictedKernel的值 -/
theorem topEqMat4 (Λ:A.M.Sub κ):restrictedKernel (evalNeElim t) (dirSp ⊤ Λ) = evalNeEqSm (matZ ℚ t) Λ := by
  rw [restrictedKernel, oneApplyEq]
/-- 用A.localDefect控制差 -/
theorem resRed4 (d:ArakDeg A) (hΛ:A.StepGen Λ) (P:Nat.Primes) :
    FMS.rank (M := (A.res P).M) ((A.red P Λ).comap (matZ _ t))-FMS.rank (M := A.M) (Λ.comap (matZ ℚ t)) ≤
      A.localDefect P (evalNeElim t) (dirSp ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.map_red_le_and_rel_le P (evalNeElim t) (dirSp ⊤ Λ)
  have image := ENNReal.toReal_mono (matNe P (d.summable (evalNeElim t) _ (smsSubmodules sub24 hΛ))) hrel
  have below := FMS.rankMapKer (matZ ℚ (evalNeElim t)) (dirSp (⊤ : A.M.Sub ι) Λ)
  have above := FMS.rankMapKer (matZ (AlgClosZMod P) (evalNeElim t)) (A.red P (dirSp (⊤ : A.M.Sub ι) Λ))
  rw [FMS.relEqSub hle, A.rank_red, ← toRealE] at image
  rw [A.rank_red] at above
  rw [← selLeRfl, ← selLeRfl, evalNeEqSm, evalNeEqSm, ← oneApplyEq, ← oneApplyEq, ← redEqTop P, ← A.red_directSum]
  linarith
variable (d:ArakDeg A) (ν:CharZeroInj A)
/-- 用基数控制d.degSupp -/
theorem topLeSm (hΛ:A.StepGen Λ):d.degSupp ν (restrictedKernel (evalNeElim t) (dirSp ⊤ Λ)) ≤
    d.degSupp ν (Λ.comap (matZ ℚ t):A.M.Sub ι)+lamBinEnt (Fintype.card ι+Fintype.card κ) := by
  have hK := subSubmSys (evalNeElim t) (smsSubmodules sub24 hΛ)
  have cast:matZ ℚ (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  have intE := d.evalNeLeInt ν (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.matLeCard hK
  rw [← cast, d.int4 hK] at cut
  rw [topEqMat4] at intE cut ⊢
  rw [restrictedKernel, ratIm, cast, comapEqBot8, fromEqSm, d.subEqZero9, Finset.sum_empty] at intE
  linarith
/-- 用和定义powLeAdd -/
def powLeAdd (m n:ℕ) (N:ℝ):ℝ := n*Real.log N+3*lamBinEnt (m+2*n)
/-- 分类时用d.degSupp控制基数 -/
theorem evalNeLeSm (hΛ:A.StepGen Λ) {N:ℝ} (hN:1 ≤ N) (ht:StepLog2 (matZ ℚ t) N) (s:Finset Nat.Primes)
    (hs:Disjoint s ν.supp) :
    d.degSupp ν Λ-d.degSupp ν (ratIm (evalNeElim t) (dirSp ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ*A.localDefect ℓ (evalNeElim t) (dirSp ⊤ Λ) -
      powLeAdd (Fintype.card ι) (Fintype.card κ) N ≤ d.degSupp ν (Λ.comap (matZ ℚ t):A.M.Sub ι) := by
  have hS:A.StepGen (dirSp (⊤ : A.M.Sub ι) Λ) := smsSubmodules sub24 hΛ
  have norm:StepLog2 (matZ ℚ (evalNeElim t)) N := by
    rintro k (i | j)
    · simpa [evalNeElim] using ht k i
    · by_cases h:k = j
      · simpa [evalNeElim, h] using hN
      · simpa [evalNeElim, h] using zero_le_one.trans hN
  have intE := d.evalNeLeInt ν (evalNeElim t) hS s hs
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) norm
  have cut := topLeSm t d ν hΛ
  have rank:FMS.rank (ratIm (evalNeElim t) (dirSp ⊤ Λ)) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono:lamBinEnt (Fintype.card ι+Fintype.card κ) ≤ lamBinEnt (Fintype.card ι+2*Fintype.card κ) := monotone4 (by omega)
  rw [d.int4 hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.add140 ν sub24 hΛ, d.subEqZero11, zero_add] at intE
  rw [powLeAdd]
  linarith
end RedEmptyLeft
end APF
end
end

/- P.M40518 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace RedEmptyLeft
open AGG BinFm SMS.Sub
/-- 用对数控制powLeAdd -/
theorem logBd9 {e R H m:ℕ} (he:e ≤ 3*m) (hR:R ≤ m) (hm:1 ≤ m) (hH:1 ≤ H) :
    powLeAdd e (2*R) ((2*H)^(e-1)) ≤ 90*m^2*Real.log (2*H*m) := by
  have hm':(1:ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hHAux:(1:ℝ) ≤ H := Nat.one_le_cast.2 hH
  have facBd:(2*m:ℝ) ≤ 2*H*m := by nlinarith
  have hLogEqLogNonneg_60:0 ≤ Real.log (2*H) := Real.log_nonneg (by linarith)
  have hLogEqLogLeLog_22:Real.log (2*H) ≤ Real.log (2*H*m) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqBy_339:Real.log (2*(7*m:ℕ)) ≤ 4*Real.log (2*H*m) := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) facBd 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count:((2*R:ℕ)*(e-1:ℕ):ℝ) ≤ 6*m^2 := by
    have:2*R*(e-1) ≤ 2*m*(3*m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this:((2*R:ℕ)*(e-1:ℕ):ℝ) ≤ 2*m*(3*m)).trans_eq (by ring)
  have first := mul_le_mul count hLogEqLogLeLog_22 hLogEqLogNonneg_60 (by positivity)
  have second:lamBinEnt (e+2*(2*R)) ≤ 28*m^2*Real.log (2*H*m) := by
    refine (monotone4 (show e+2*(2*R) ≤ 7*m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hLogEqBy_339 (Nat.cast_nonneg (7*m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (hLogEqLogNonneg_60.trans hLogEqLogLeLog_22)
    rw [lamBinEnt]
    push_cast at h₁ ⊢
    linarith
  rw [powLeAdd, Real.log_pow, ← mul_assoc]
  linarith
variable {A:AGG} {k:ℕ} (E:SuppDeg A k)
/-- 取值为dirSp⊤(lam E.z E.R) -/
abbrev numSpan (e:ℕ):A.M.Sub (Fin e ⊕ TruncCarrier E.R) := dirSp ⊤ (lam E.z E.R)
/-- 由evalNeElim构造generalAdj -/
abbrev generalAdj (e:ℕ):Matrix (TruncCarrier E.R) (Fin e ⊕ TruncCarrier E.R) ℤ := evalNeElim (co E.exIsFac E.R e)
/-- 把E.sections化为逆像 -/
theorem lam21 (e:ℕ):E.sections e = (lam E.z E.R).comap (matZ ℚ (co E.exIsFac E.R e)) :=
  lam7 E.toData E.cast E.one e
/-- 逐点，把E'.sections化为逆像 -/
theorem red17 {P:Nat.Primes} {E':Data (A.res P).M k} (h:E.ResH P E') (e:ℕ) :
    E'.sections e = (A.red P (lam E.z E.R)).comap (matZ _ (co E.exIsFac E.R e)) := by
  rw [lam7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
/-- 用E'.sections e控制A.red -/
theorem resBd {P:Nat.Primes} {E':Data (A.res P).M k} (h:E.ResH P E') (e:ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := by
  rw [lam21, red17 E h, ← top_inf_eq (comap _ (lam E.z E.R))]
  exact (redBd P _ ⊤ _).trans inf_le_right
variable (d:ArakDeg A)
include d in
/-- 用A.localDefect控制差 -/
theorem subBd10 {P:Nat.Primes} {E':Data (A.res P).M k} (h:E.ResH P E') (e:ℕ) :
    FMS.rank (E'.sections e)-FMS.rank (E.sections e) ≤ A.localDefect P (generalAdj E e) (numSpan E e) := by
  rw [lam21, red17 E h]
  exact resRed4 _ d (lam20 E) P
/-- 用d.degSupp控制对数和 -/
theorem evalNeBd (ν:CharZeroInj A) {e m:ℕ} (hR:1 ≤ E.sumR) (he:e ≤ 3*m) (hm:E.sumR ≤ m)
    (s:Finset Nat.Primes) (hs:Disjoint s ν.supp) :
    ∑ v, -d.suppLog ν (E.z v)-d.degSupp ν (ratIm (generalAdj E e) (numSpan E e)) + ∑ ℓ ∈ s, Real.log ℓ*A.localDefect ℓ (generalAdj E e) (numSpan E e) -
      90*m^2*Real.log (2*E.H*m) ≤ d.degSupp ν (E.sections e) := by
  have hH := oneBd4 E hR
  have one:(1:ℝ) ≤ (2*E.H)^(e-1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := evalNeLeSm (co E.exIsFac E.R e) d ν (lam20 E) one (adjAdjugate E e) s hs
  rw [lamEqSum, Fintype.card_fin, cardEqSum2, ← Data.sumR, ← lam21] at law
  linarith [logBd9 he hm (hR.trans hm) hH]
/-- 用d.degSupp控制对数和 -/
theorem logBd59 (ν:CharZeroInj A) {e:ℕ} (he:2*E.sumR ≤ e) :
    ∑ v, -d.suppLog ν (E.z v)-90*e^2*Real.log (2*E.H*e) ≤ d.degSupp ν (E.sections e) := by
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have empty:IsEmpty (TruncCarrier E.R) := Fintype.card_eq_zero_iff.1 (by rw [cardEqSum2, ← Data.sumR, hR])
    have top:lam E.z E.R = ⊤ := by rw [lam, ← subEqTop, Subsingleton.elim (fun _:TruncCarrier E.R => _) _]
    have log:0 ≤ Real.log (2*E.H*e) := by exact_mod_cast Real.log_natCast_nonneg (2*E.H*e)
    rw [← lamEqSum, lam21, top, subEqTop2, d.subEqZero11, d.subEqZero11, zero_sub, neg_nonpos]
    positivity
  · have law := evalNeBd E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [ratIm, oneApplyEq, subEqTop14 _ _ (subEqTop12 E.toData E.cast E.one he), d.subEqZero11, sub_zero,
      Finset.sum_empty, add_zero] at law
/-- 用d.deg控制对数和 -/
theorem logLeDeg (hR:1 ≤ E.sumR) {e:ℕ} (he:e ≤ 2*E.sumR+1) (s:Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localDefect P (generalAdj E e) (numSpan E e)*Real.log P -
      90*E.sumR^2*Real.log (2*E.H*E.sumR) ≤ d.deg (E.sections e) := by
  have law := evalNeBd E d (CharZeroInj.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.trivEqDeg, d.trivE, mul_comm (Real.log _) (A.localDefect _ _ _)] at law
  linarith [d.nonpos _ (sub16 (matZ ℚ (generalAdj E e)) (smsSubmodules sub24 (lam20 E)))]
end RedEmptyLeft
end APF
end
end

/- P.M35098 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF
namespace RedEmptyLeft
open RMA AGG BinFm SMS.Sub
variable {A:AGG} {k:ℕ} (E:SuppDeg A k) {P:Nat.Primes} {E' E'':Data (A.res P).M k}
/-- 逐点得E'=E'' -/
theorem eE11 (h:E.ResH P E') (h':E.ResH P E''):E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl:g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl:z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl:R = R' := h.2.2.trans h'.2.2.symm
  rfl
/-- 改写得E'.sumR=E.sumR -/
theorem dEq (h:E.ResH P E'):E'.sumR = E.sumR := by rw [Data.sumR, h.2.2, Data.sumR]
/-- 转换数域得E.saMvP (atTopElim p) -/
theorem extIffInt (h:E.ResH P E') {p:ℤ × ℤ} (hp:E'.saMvP (p.1, p.2)):E.saMvP (atTopElim p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩:p.1 = 0 ∧ p.2 = 0 := by simpa [atTopElim, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int:E.exIsFac v 0 0*p.1+E.exIsFac v 0 1*p.2 = 0 := by
      simp only [Data.degNeEval, E.cast, atTopElim, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [Data.degNeEval, h.1] using congrArg (Int.cast:ℤ → AlgClosZMod P) int
/-- 用差定义polyMvP2 -/
def polyMvP2 (E':Data (A.res P).M k) (e:ℕ):ℝ := FMS.rank (E'.sections e)-FMS.rank (E.sections e)
/-- 推出0≤polyMvP2 E E' e -/
theorem valNonneg28 (h:E.ResH P E') (e:ℕ):0 ≤ polyMvP2 E E' e :=
  sub_nonneg.2 (A.rank_red P (E.sections e) ▸ FMS.powSucc (resBd E h e))
open Classical in
/-- 按条件分段定义evalA2 -/
def evalA2 (P:Nat.Primes):ℝ :=
  if h: ∃ E', E.ResH P E' then ∑ j ∈ Finset.range (2*E.sumR), polyMvP2 E h.choose (j+1) else 0
/-- 将evalA2 E P展开为有限和 -/
theorem evalEqRange7 (h:E.ResH P E'):evalA2 E P = ∑ j ∈ Finset.range (2*E.sumR), polyMvP2 E E' (j+1) := by
  have ex: ∃ E', E.ResH P E' := ⟨E', h⟩
  rw [evalA2, dite_eq_left ex, eE11 E ex.choose_spec h]
/-- 分类得0≤evalA2 E P -/
theorem evalNonnegA (P:Nat.Primes):0 ≤ evalA2 E P := by
  rw [evalA2]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => valNonneg28 E h.choose_spec _, le_rfl]
/-- 分类时用和式控制evalA2 E P -/
theorem evalLeRange (d:ArakDeg A) (P:Nat.Primes) :
    evalA2 E P ≤ ∑ j ∈ Finset.range (2*E.sumR), A.localDefect P (generalAdj E (j+1)) (numSpan E (j+1)) := by
  rw [evalA2]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => subBd10 E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]
/-- 线性组合，把幂化为和 -/
theorem powEqEval (h:E.ResH P E') {p:ℚ × ℚ} {p':AlgClosZMod P × AlgClosZMod P} (hp:p ≠ 0) (hp':p' ≠ 0) :
    radius (E'.saturatedFil.fiber p')^2 = radius (E.saturatedFil.fiber p)^2+2*evalA2 E P := by
  have below := E.rangeEqSum hp
  have above := E'.rangeEqSum hp'
  simp only [dEq E h, h.2.1, resE2, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [evalEqRange7 E h, polyMvP2, Finset.sum_sub_distrib]
  linarith
/-- 用polyMvP2控制RLat.rel -/
theorem relBd16 (h:E.ResH P E') (p:ℤ × ℤ) (e:ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow ((p.1:AlgClosZMod P), (p.2:AlgClosZMod P)) e):(A.res P).M.Sub Unit)
      (A.red P ((E.sections e).map (monomialRow (atTopElim p) e))) ≤ polyMvP2 E E' e := by
  have low := (A.map_red_le_and_rel_le P (monomialRow p e) (E.sections e)).1
  rw [show matZ ℚ (monomialRow p e) = monomialRow (atTopElim p) e from mat69 (Int.castRingHom ℚ) p e,
    show matZ (AlgClosZMod P) (monomialRow p e) = monomialRow ((p.1:AlgClosZMod P), (p.2:AlgClosZMod P)) e from
      mat69 (Int.castRingHom (AlgClosZMod P)) p e] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, polyMvP2, ← A.rank_red P (E.sections e), ← FMS.relEqSub (resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 把阶梯值化为映射 -/
theorem stepEqAdd {K:Type} [Field K] {M:FMS.{0} K} (D:Data M k) {p:K × K} (hp:D.saMvP p) (j:ℕ) :
    (D.rHBd p).step (D.sumR-j) = (D.sections (j+1)).map (monomialRow p (j+1)) := by
  have idx:D.sectionAt (D.sumR-j) = j+1 := by
    rw [Data.sectionAt, show (D.sumR-j:ℝ) = ((D.sumR-j:ℤ):ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.stepEqComapNe hp]
  exact congrArg (fun e => (D.sections e).map (monomialRow p e)) idx
/-- 以乘4的积约束幂 -/
theorem dist31 (h:E.ResH P E') {p:ℤ × ℤ} (hp':E'.saMvP (p.1, p.2)) :
    dist (A.reduceFil P (E.rHBd (atTopElim p))) (E'.rHBd (p.1, p.2))^2 ≤ 4*E.sumR*evalA2 E P := by
  have hp := extIffInt E h hp'
  have hx:StepLog (E'.rHBd (p.1, p.2)) 1 E.sumR :=
    suppMonomialIff.2 (dEq E h ▸ E'.stepVarEq hp' ▸ E'.oneInfty hp'.1)
  have hy:StepLog (A.reduceFil P (E.rHBd (atTopElim p))) 1 E.sumR :=
    res11 P (suppMonomialIff.2 (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean:(E'.rHBd (p.1, p.2)).mom1 = (A.reduceFil P (E.rHBd (atTopElim p))).mom1 := by
    rw [resE2, ← E.stepVarEq hp, ← E'.stepVarEq hp', E.sum3 hp.1, E'.sum3 hp'.1]
    simp only [h.2.1, resE2]
  have l1: ∫ a, RLat.rel ((E'.rHBd (p.1, p.2)).step a) ((A.reduceFil P (E.rHBd (atTopElim p))).step a) ≤ evalA2 E P := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR:ℝ) ▸ ha)]; exact le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR:ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [iocEqRange _ fun a => RLat.rel ((E'.rHBd (p.1, p.2)).step a) ((A.reduceFil P (E.rHBd (atTopElim p))).step a), evalEqRange7 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [resEqRed, stepEqAdd E.toData hp, ← dEq E h, stepEqAdd E' hp']
    exact relBd16 E h p _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
end RedEmptyLeft
end APF
end
end

/- P.M54562 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A:AGG} {k:ℕ}
/-- 推出A.StepGen (E.sections e) -/
theorem finA (E:BinFm.Data A.M k) (h: ∀ v, A.IsFinGenerated (E.z v)) (e:ℕ):A.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (h v).2) e e).2
/-- A.IsFinGenerated对fiber的封闭性 -/
theorem massA (E:BinFm.Data A.M k) (h: ∀ v, A.IsFinGenerated (E.z v)) {p:ℚ × ℚ} (hp:p ≠ 0) :
    A.IsFinGenerated ((E.h A.mass).fiber p) := by
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.stepE4, E.isSaturatedE _ hp]
  exact sub16 _ (E.submSys2 (fun v => (h v).2) _ _).1
/-- 分类得A.IsFinGenerated (E.rHBd p) -/
theorem imSubset (E:BinFm.Data A.M k) (h: ∀ v, A.IsFinGenerated (E.z v)) (p:ℚ × ℚ):A.IsFinGenerated (E.rHBd p) := by
  by_cases hp:E.saMvP p
  · exact E.stepVarEq hp ▸ massA E h hp.1
  · rw [BinFm.Data.rHBd, dite_eq_right hp]
    exact IsFinGenerated.aevalIff
/-- 转换数域得∃E',E.ResH P E' -/
theorem SuppDeg.exResInt (E:SuppDeg A k) (P:Nat.Primes)
    (h:Pairwise fun v w => ¬ ((P:ℕ):ℤ) ∣ E.exIsFac v 0 0*E.exIsFac w 0 1-E.exIsFac v 0 1*E.exIsFac w 0 0) :
    ∃ E', E.ResH P E' := by
  refine ⟨⟨fun v => matZ _ (E.exIsFac v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.reduceFil P (E.z v), E.R,
    fun v => suppRes P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgClosZMod P)]
    push_cast
    exact sub_eq_zero.2 e
/-- 用E'.sections e控制A.red -/
theorem resBd (E:SuppDeg A k) (P:Nat.Primes) (E':BinFm.Data (A.res P).M k) (h:E.ResH P E') (e:ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := RedEmptyLeft.resBd E h e
end AGG
namespace ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) (C:ℝ)
/-- 用d.degSupp控制对数和 -/
def Log6:Prop := ∀ {k} (E:SuppDeg A k) (ν:CharZeroInj A) (e:ℕ), 2*E.sumR ≤ e →
  ∑ v, -d.suppLog ν (E.z v)-C*e^2*Real.log (2*E.H*e) ≤ d.degSupp ν (E.sections e)
/-- 用δ P控制差 -/
def LogDeg:Prop := ∀ {k} (E:SuppDeg A k) (e:ℕ), e ≤ 2*E.sumR+1 → 1 ≤ E.sumR →
  ∑ v, -d.D (E.z v)-C*E.sumR^2*Real.log (2*E.H*E.sumR) ≤ d.deg (E.sections e) ∧
  ∃ δ:Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s:Finset Nat.Primes, ∑ P ∈ s, δ P*Real.log P ≤
      ∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR)) ∧
    ∀ P (E':BinFm.Data (A.res P).M k), E.ResH P E' → FMS.rank (E'.sections e)-FMS.rank (E.sections e) ≤ δ P
end ArakDeg
end APF
end
end

/- P.M09890 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace ResTriv
open AGG SMS.Sub Matrix
variable {ι κ J:Type} [Fintype ι] [Fintype κ] [Fintype J]
section Sums
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 将RLat.rkDist化为积 -/
theorem smsEqCard (S T:M.Sub ι) :
    RLat.rkDist (SMS.Sub.pi fun _:J => S:M.Sub (ι × J)) (SMS.Sub.pi fun _:J => T) =
      Fintype.card J*RLat.rkDist S T := by
  simp only [RLat.rkDist, FMS.subCardEq, ← sub10, ← subE8, FMS.smsEqSum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]
/-- 化简证直和保持RLat.rkDist -/
theorem subE125 (S T:M.Sub κ) :
    RLat.rkDist ((⊤ : M.Sub ι).directSum S:M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).directSum T) = RLat.rkDist S T := by
  simp only [RLat.rkDist, FMS.subCardEq, ← dirSubmodules5, dirSubmodules3, FMS.rank_directSum, sup_idem, inf_idem,
    (add_sub_add_left_eq_sub)]
end Sums
/-- 用和定义logA -/
def logA (m n:ℕ) (N:ℝ):ℝ := n*Real.log N+2*lamBinEnt (m+n)
variable {A:AGG} (d:ArakDeg A) {I:Nat.Primes → Type}
/-- 要求SubWord含word及nonneg -/
structure SubWord (S:A.M.Sub ι) (X: ∀ P, I P → (A.res P).M.Sub ι) (ε:Nat.Primes → ℝ) (β:ℝ):Prop where
  word:A.StepGen S
  nonneg: ∀ P, 0 ≤ ε P
  sqrtLeAdd: ∀ s:Finset Nat.Primes, ∑ P ∈ s, ε P*Real.log P-d.deg S ≤ β
  opTgt: ∀ P i, RLat.rkDist (A.red P S) (X P i) ≤ 2*ε P
/-- 用和控制基数 -/
theorem degBd12 {S:A.M.Sub ι} (hS:A.StepGen S) (t:Matrix κ ι ℤ) {N:ℝ} (hN:1 ≤ N)
    (ht:StepLog2 (matZ ℚ t) N) (s:Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.localDefect P t S*Real.log P-logA (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (ratIm t S)+d.deg (restrictedKernel t S) := by
  have intE := d.evalNeLeInt (CharZeroInj.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.logCardLe hS (zero_lt_one.trans_le hN) ht
  have rank:FMS.rank (ratIm t S) ≤ Fintype.card κ :=
    (FMS.powSucc le_top).trans_eq (by rw [FMS.rankmass, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.trivEqDeg, mul_comm (Real.log _) (A.localDefect _ _ _)] at intE
  rw [d.int4 hS] at law
  rw [logA]
  linarith
namespace SubWord
variable {d} {S:A.M.Sub ι} {X: ∀ P, I P → (A.res P).M.Sub ι} {ε:Nat.Primes → ℝ} {β β':ℝ}
/-- 推出SubWord d S X ε β' -/
theorem mono (h:SubWord d S X ε β) (le:β ≤ β'):SubWord d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.sqrtLeAdd s).trans le, h.opTgt⟩
/-- 推出SubWord d S X' ε β -/
theorem congr {X': ∀ P, I P → (A.res P).M.Sub ι} (h:SubWord d S X ε β) (eq: ∀ P i, X' P i = X P i) :
    SubWord d S X' ε β :=
  ⟨h.word, h.nonneg, h.sqrtLeAdd, fun P i => eq P i ▸ h.opTgt P i⟩
/-- 化简得-d.deg S≤β -/
theorem degBd11 (h:SubWord d S X ε β): -d.deg S ≤ β := by simpa using h.sqrtLeAdd ∅
/-- 推出∑P∈s,ε P*Real.log P≤β -/
theorem infLeHt (h:SubWord d S X ε β) (s:Finset Nat.Primes): ∑ P ∈ s, ε P*Real.log P ≤ β := by
  linarith [h.sqrtLeAdd s, d.nonpos S h.word]
/-- 化简传递SubWord条件 -/
theorem exMatDiagonal (h:SubWord d S X ε β) (J:Type) [Fintype J] :
    SubWord d (SMS.Sub.pi fun _:J => S:A.M.Sub (ι × J)) (fun P i => SMS.Sub.pi fun _:J => X P i)
      (fun P => Fintype.card J*ε P) (Fintype.card J*β) where
  word := smsSub3 fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  sqrtLeAdd s := by
    simp only [d.subEqDeg fun _:J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.sqrtLeAdd s) (Nat.cast_nonneg _)
  opTgt P i := by
    rw [redEqSubmSys, smsEqCard, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.opTgt P i) (Nat.cast_nonneg _)
/-- 取直和保持SubWord -/
theorem subGtRes (h:SubWord d S X ε β) (κ:Type) [Fintype κ] :
    SubWord d (dirSp (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).directSum (X P i)) ε β where
  word := smsSubmodules sub24 h.word
  nonneg := h.nonneg
  sqrtLeAdd s := by
    rw [d.directSum _ _ sub24 h.word, d.degEqZero2, zero_add]
    exact h.sqrtLeAdd s
  opTgt P i := by
    rw [dirSp, A.red_directSum, redEqTop, subE125]
    exact h.opTgt P i
variable (t:Matrix κ ι ℤ) {N:ℝ}
/-- 线性组合证映射保持SubWord -/
theorem evalNe (h:SubWord d S X ε β) (hN:1 ≤ N) (ht:StepLog2 (matZ ℚ t) N) :
    SubWord d (ratIm t S) (fun P i => (X P i).map (matZ _ t)) (fun P => ε P+A.localDefect P t S)
      (β+logA (Fintype.card ι) (Fintype.card κ) N) where
  word := sub16 _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sqrtLeAdd s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBd12 d h.word t hN ht s, d.nonpos _ (subSubmSys t h.word)]
  opTgt P i := by
    linarith [redBd5 P t S (X P i) (matNe P (d.summable t S h.word)), h.opTgt P i,
      RLat.valNonneg8 (A.red P (restrictedKernel t S)) (X P i ⊓ comap (matZ _ t) ⊥)]
/-- 线性组合传递SubWord条件 -/
theorem cardEqLinMap (h:SubWord d S X ε β) (hN:1 ≤ N) (ht:StepLog2 (matZ ℚ t) N) :
    SubWord d (restrictedKernel t S) (fun P i => X P i ⊓ comap (matZ _ t) ⊥) (fun P => ε P+A.localDefect P t S)
      (β+logA (Fintype.card ι) (Fintype.card κ) N) where
  word := subSubmSys t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sqrtLeAdd s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sqrtLeAdd s, degBd12 d h.word t hN ht s, d.nonpos _ (sub16 (matZ ℚ t) h.word)]
  opTgt P i := by
    linarith [redBd5 P t S (X P i) (matNe P (d.summable t S h.word)), h.opTgt P i,
      RLat.valNonneg8 (A.red P (AGG.ratIm t S)) ((X P i).map (matZ _ t):(A.res P).M.Sub κ)]
/-- 选取ε满足SubWord -/
theorem comapSm (t:Matrix ι κ ℤ) (h:SubWord d S X ε β) (hN:1 ≤ N) (ht:StepLog2 (matZ ℚ t) N) :
    ∃ ε', SubWord d (S.comap (matZ ℚ t):A.M.Sub κ) (fun P i => (X P i).comap (matZ _ t)) ε'
      (β+logA (Fintype.card κ+Fintype.card ι) (Fintype.card ι) N +
        logA (Fintype.card κ+Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate:StepLog2 (matZ ℚ (RedEmptyLeft.evalNeElim t)) N := by
    rintro k (i | j)
    · simpa [RedEmptyLeft.evalNeElim] using ht k i
    · by_cases h:k = j
      · simpa [RedEmptyLeft.evalNeElim, h] using hN
      · simpa [RedEmptyLeft.evalNeElim, h] using zero_le_one.trans hN
  have cast: ∀ (R:Type) [CommRing R],
      matZ R (fromCols (1:Matrix κ κ ℤ) (0:Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [Matrix.one_apply]
  have proj:StepLog2 (matZ ℚ (fromCols (1:Matrix κ κ ℤ) (0:Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h:k = i <;> simp [h]
    · simp
  have placeForm := ((h.subGtRes κ).cardEqLinMap (RedEmptyLeft.evalNeElim t) hN gate).evalNe _ le_rfl proj
  simp only [AGG.ratIm, RedEmptyLeft.topEqMat4, cast, RedEmptyLeft.oneApplyEq, RedEmptyLeft.fromEqSm, Fintype.card_sum] at placeForm
  exact ⟨_, placeForm⟩
end SubWord
end ResTriv
end APF
end
end

/- P.M47342 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace ResTriv
open AGG BinFm
/-- 用对数控制lamBinEnt n -/
theorem logBd25 {n H m:ℕ} (hn:n ≤ 4*m^2) (hm:1 ≤ m) (hH:1 ≤ H) :
    lamBinEnt n ≤ 12*m^2*Real.log (2*H*m) := by
  have hm':(1:ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hHAux:(1:ℝ) ≤ H := Nat.one_le_cast.2 hH
  have facBd:(2*m:ℝ) ≤ 2*H*m := by nlinarith
  have log:Real.log (2*(4*m^2:ℕ)) ≤ 3*Real.log (2*H*m) := by
    rw [show (3:ℝ) = (3:ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) facBd 3))
    rw [mul_pow]
    push_cast
    linarith [pow_le_pow_right₀ hm' (show 2 ≤ 3 by norm_num)]
  refine (monotone4 hn).trans ((mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)).trans_eq ?_)
  push_cast
  ring
/-- 算术度数中有0≤ht p -/
theorem valNonneg2 (p:ℤ × ℤ):0 ≤ ht p := Real.log_natCast_nonneg _
/-- 用对数控制和 -/
theorem clogLeExp {j R H:ℕ} (hj:j < 2*R) (hH:1 ≤ H) (p:ℤ × ℤ) :
    logA ((j+1)*(j+1+2*R-(j+1)+1)) (j+1+2*R) 1 +
        logA (j+1+(j+1+2*R)) (j+1+2*R) ((2*H)^(2*R)) +
        logA (j+1+(j+1+2*R)) (j+1) 1+logA (j+1) 1 ((max p.1.natAbs p.2.natAbs:ℕ)^j) ≤
      104*(R+1)^2*Real.log (2*H*(R+1))+2*(R+1)*ht p := by
  have hHAux:(1:ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hR:(0:ℝ) ≤ R := Nat.cast_nonneg R
  have hj':(j:ℝ)+1 ≤ 2*R := by exact_mod_cast hj
  have powLeAdd: ∀ n ≤ 4*(R+1)^2, lamBinEnt n ≤ 12*(R+1)^2*Real.log (2*H*(R+1)) := fun n hn => by
    exact_mod_cast logBd25 hn (Nat.le_add_left 1 R) hH
  have sq: ∀ n:ℕ, n ≤ 10*R → n ≤ 4*(R+1)^2 := fun n hn => by nlinarith
  have m₁ := powLeAdd ((j+1)*(j+1+2*R-(j+1)+1)+(j+1+2*R)) (by
    rw [Nat.add_sub_cancel_left]
    nlinarith)
  have m₂ := powLeAdd _ (sq (j+1+(j+1+2*R)+(j+1+2*R)) (by omega))
  have m₃ := powLeAdd _ (sq (j+1+(j+1+2*R)+(j+1)) (by omega))
  have m₄ := powLeAdd _ (sq (j+1+1) (by omega))
  have dEqMul:(j+1+2*R)*(2*R)*Real.log (2*H) ≤ 8*(R+1)^2*Real.log (2*H*(R+1)) :=
    mul_le_mul (by nlinarith) (Real.log_le_log (by positivity) (by nlinarith)) (Real.log_nonneg (by linarith))
      (by positivity)
  have ev:j*ht p ≤ 2*(R+1)*ht p := mul_le_mul_of_nonneg_right (by linarith) (valNonneg2 p)
  simp only [logA, Real.log_one, Real.log_pow, ← ht.eq_1]
  push_cast
  linarith
variable {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k)
/-- 取满足E.ResH P E'的子型 -/
abbrev KillingSm (P:Nat.Primes):Type := {E':Data (A.res P).M k // E.ResH P E'}
/-- 以对数和定义algMap -/
def algMap (C:ℝ):ℝ := ∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR)
/-- 选取ε满足SubWord -/
theorem mulGt36 {C:ℝ} (hC:d.LogDeg C) {e:ℕ} (he:e ≤ 2*E.sumR+1) (hR:1 ≤ E.sumR) :
    ∃ ε, SubWord d (E.sections e) (fun P (E':KillingSm E P) => E'.1.sections e) ε (2*algMap d E C) := by
  obtain ⟨deg, δ, nonneg, sum, opTgt⟩ := hC E e he hR
  rw [Finset.sum_neg_distrib] at deg
  refine ⟨δ, finA E.toData E.fin e, nonneg, fun s => ?_, fun P E' => ?_⟩
  · rw [algMap]
    linarith [sum s]
  · rw [RLat.supInfCommEq, FMS.subE3 (resBd E P E'.1 E'.2 e), A.rank_red]
    linarith [opTgt P E'.1 E'.2, nonneg P]
/-- 由同余性证p.1非零 -/
theorem zNeZero3 (K:Type) [Field K] {p:ℤ × ℤ} (hp:IsCoprime p.1 p.2):((p.1:K), (p.2:K)) ≠ 0 :=
  fun h => (hp.map (Int.castRingHom K)).ne_zero_or_ne_zero.elim (· (congrArg Prod.fst h)) (· (congrArg Prod.snd h))
/-- 改写得E'.1.sumR=E.sumR -/
theorem dEq {P:Nat.Primes} (E':KillingSm E P):E'.1.sumR = E.sumR := by rw [Data.sumR, E'.2.2.2, Data.sumR]
/-- 用和定义exLogCard -/
def exLogCard (C:ℝ) (p:ℤ × ℤ):ℝ := (2*E.sumR+1)*(2*algMap d E C) +
  (104*(E.sumR+1)^2*Real.log (2*E.H*(E.sumR+1))+2*(E.sumR+1)*ht p)
/-- 选取ε满足SubWord -/
theorem stepGt13 {C:ℝ} (hC:d.LogDeg C) {p:ℤ × ℤ} (hp:IsCoprime p.1 p.2) {j:ℕ} (hj:j < 2*E.sumR) :
    ∃ ε, SubWord d ((E.saturatedFil.fiber (atTopElim p)).step (E.sumR-j))
      (fun P (E':KillingSm E P) => (E'.1.saturatedFil.fiber (p.1, p.2)).step (E.sumR-j)) ε (exLogCard d E C p) := by
  have hR:1 ≤ E.sumR := by omega
  have hH := RedEmptyLeft.oneBd4 E hR
  have size:(1:ℝ) ≤ (2*E.H)^(2*E.sumR) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have height:(1:ℝ) ≤ (max p.1.natAbs p.2.natAbs:ℕ)^j := one_le_pow₀ (Nat.one_le_cast.2 (by
    rcases hp.ne_zero_or_ne_zero with h | h
    exacts [le_max_of_le_left (Int.natAbs_pos.2 h), le_max_of_le_right (Int.natAbs_pos.2 h)]))
  obtain ⟨_, start⟩ := mulGt36 d E hC (e := j+1) (by omega) hR
  obtain ⟨_, middle⟩ := ((start.exMatDiagonal _).evalNe _ le_rfl (mat300 (j+1) (j+1+2*E.sumR))).comapSm _ size
    (matMatMat E (j+1) _)
  have placeForm := middle.evalNe _ height (maxNatAbsA p j)
  rw [atTopElim, stepEqSubmSys2 E.toData E.cast (zNeZero3 ℚ hp) hj]
  refine ⟨_, (placeForm.congr fun P E' => ?_).mono ?_⟩
  · have step := stepEqSubmSys2 E'.1 E'.2.1 (zNeZero3 _ hp) (j := j) (by rwa [dEq])
    rwa [E'.2.2.2, dEq] at step
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have count:((j+1+2*E.sumR-(j+1)+1:ℕ):ℝ) = 2*E.sumR+1 := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    rfl
  rw [exLogCard, count]
  linarith [clogLeExp hj hH p]
end ResTriv
end APF
end
end

/- P.M72865 -/
section
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace APF.PadicPure
open SMS SMS.Sub CSys ClA BinFm AGG RMA
section PlaceA
variable {𝔏:Type} [CRL 𝔏] (v:GeoPlace 𝔏) {z:L2F 𝔏}
/-- 推出z.step a≤(q•z).step (q*a) -/
theorem stepBd42 (z:L2F 𝔏) (q:ℝ≥0) (a:ℝ):z.step a ≤ (q • z).step (q*a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [RMA.zero_smul', NNReal.coe_zero, zero_mul, L2F.stepEqBot, ite_eq_left le_rfl]
    exact le_top
  · rw [L2F.stepBd hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]
/-- 由单调性比较v.T.scale的取值 -/
theorem grpLeMul (hz:(Set.range z.step).Finite) (q:ℝ≥0) (R i:ℝ) :
    v.T.scale (i*q) (v.realize (z.step (R-i))) ≤ v.T.scale (R*q) (v.realizeFiltration (q • z)).pt.1 := by
  have mem: ∀ S, v.realize S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.isLUB_realizeFilt _ (L2F.rangeStep3 hz q)).1 ⟨q*(R-i), rfl⟩
  rw [show i*q = R*q + -(q*(R-i)) by ring, CSys.singleEqMul _ _ (mem _),
    monotoneA _ (v.T.scaleC _ _ (mem _)) (v.T.L_le_C _ (v.realizeFiltration (q • z)).pt.2)]
  exact ((monotoneA _ (mem _) (mem _)).2 (v.realize.mono (stepBd42 z q _))).trans h
/-- 用v.T.limTop2控制差 -/
theorem relBd21 {S:v.T.Sub Unit} (hS:v.T.IsPure S) (z:L2F 𝔏) (q:ℝ≥0) (R:ℝ) :
    (R-z.mom1)*q*v.T.locRank S-(v.T.rel S (v.T.scale (R*q) (v.realizeFiltration (q • z)).pt.1)).toReal ≤
      v.T.limTop2 S (v.isUnitIffEval (q • z)).pt.1 := by
  have hL := (v.realizeFiltration (q • z)).pt.2
  have hRHId2 := hSTendstoMem (R*q) hL
  have h := comapNeBd hS hRHId2 (φ := 0) (X := S ⊓ v.T.scale (R*q) (v.realizeFiltration (q • z)).pt.1)
    (inf_le_right.trans_eq (CSys.nId _).symm) (by rw [neg_zero, sId hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf]; exact ZeroNeTopSupMem.relNe hS.1 hRHId2)
  rw [ZeroNeTopSupMem.comapNeEqRel2 inf_le_left, v.T.rel_inf] at h
  rw [v.negNegStepEq, L2F.mul2, show q*z.mom1 = -((R-z.mom1)*q)+R*q by ring, CSys.singleEqMul _ _ (v.T.L_le_C _ hL),
    add30 hS hRHId2]
  linarith
end PlaceA
variable {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k) (ℓ:Nat.Primes) {u:ℤ} {z:A.M.F} {R:ℕ}
/-- 用suppIdeal控制ratIm -/
theorem truncBd2 (e n:ℕ):ratIm (trunc ℤ n e) (E.sections e) ≤ (E.saturatedHull e).suppIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matEqOne3, comapIffVal4, ratIm, trunc2]
  exact monoE _ (E.leMonotoneLe le_rfl)
/-- 将rank值化为E.matZMod e -/
theorem matMod5 (h:E.saMvP (u, 1)) (e:ℕ):FMS.rank (ratIm (ev u e) (E.sections e)) = E.matZMod e := by
  rw [ratIm, mat116]
  exact E.matMod5 h e
include d in
/-- 用A.grpPrimes控制差 -/
theorem padicLeEvalNe (h₀:E.saMvP (0, 1)) (hu:u ≠ 0) (hoff:E.saMvP (u, 1)) (fin:A.IsFinGenerated z) (hz:IntStep z R)
    (e:ℕ):padicValInt ℓ u*((E.saturatedHull e).matUnder 1 z R-z.mom1*E.matZMod e) -
      2*R*A.localDefect ℓ (ev 0 e) (E.sections e) ≤
      A.grpPrimes ℓ (ratIm (ev u e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z)) := by
  have det:(1:Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := relOver7 ℓ hu (n := 2*R) (U := fun i => z.step (R-i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.scale (R*(padicValInt ℓ u:ℝ≥0)) ((A.pl ℓ).realizeFiltration ((padicValInt ℓ u:ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.realize_eq_pl]; exact grpLeMul (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [matMod5 E hoff, matMod5 E (by exact_mod_cast h₀)]) (truncBd2 E e _)
    (by rw [ratIm, shift3]; exact (E.saturatedHull e).chartMatLe det _ _)
  have hMatNe := matNe ℓ (d.summable (ev 0 e) _ (finA E.toData E.fin e))
  have pos: ∀ {n:ℕ} (S:A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u*FMS.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S)
  have gram3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2*R)) hMatNe,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u*FMS.rank ((E.saturatedHull e).suppIdeal 1 (2*R)))⟩
  have keyA := ENNReal.toReal_mono gram3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gram3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gram3).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← toRealE, SatF.mul17 _ det,
    E.isSaturatedEqMod] at keyA
  have low := relBd21 (A.pl ℓ) (A.isPurerank ℓ (ratIm (ev u e) (E.sections e))).1 z (padicValInt ℓ u) R
  rw [(A.isPurerank ℓ _).2, matMod5 E hoff] at low
  rw [SatF.matUnder, mulEqPr, E.isSaturatedEqMod, grpPrimes]
  push_cast at keyA low
  linarith
/-- 由sum_nbij'推得iocEqRange3 -/
theorem iocEqRange3 (f:ℕ → ℝ): ∑ i ∈ Finset.Ioc (-(E.sumR:ℤ)) E.sumR, f (E.sectionAt i) =
    ∑ e ∈ Finset.range (2*E.sumR), f (e+1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR-i).toNat) (fun e => E.sumR-e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)
/-- 把有限和化为和 -/
theorem rangeEqSum2: ∑ e ∈ Finset.range (2*E.sumR), E.matZMod (e+1) = E.sumR + ∑ v, (E.z v).mom1 := by
  have largeAux := E.addEqSum2 0
  have zero:FMS.rank (E.sections 0) = 0 := by rw [sId2 (E.sections 0) ⊥, FMS.rank_bot]
  rw [zero_add (2*E.sumR)] at largeAux
  refine (Finset.sum_range_sub (fun e => FMS.rank (E.sections e)) _).trans ?_
  rw [zero, largeAux, A.mass, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]
/-- 逐点证matUnder为零 -/
theorem valEqZero243 (z:A.M.F) (R:ℕ):(E.saturatedHull 0).matUnder 1 z R = 0 := by
  have e:E.saturatedHull 0 = SatF.const ⊥ := SatF.ext (funext fun e' => (E.bot3 e').trans (SatF.constEqBot2 e').symm)
  rw [e, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqBot6, bot_inf_eq, FMS.rank_bot, FMS.rank_bot,
    mul_zero, sub_zero]
/-- 逐点，把matUnder化为z.mom1 -/
theorem topConstEq (hz:IntStep z R) {e:ℕ} (he:2*E.sumR < e):(E.saturatedHull e).matUnder 1 z R = z.mom1 := by
  have top:E.saturatedHull e = SatF.const ⊤ := SatF.ext (funext fun e' => (E.top5 he e').trans (SatF.constEqTop e').symm)
  rw [top, SatF.matUnder, SatF.constE _ (by simp), SatF.constE3, subEqTop, top_inf_eq, mulEqPr, sum7,
    Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R-i)), ← hz.addEqRange, FMS.mass, add_sub_cancel_right]
/-- 将matUnder展开为有限和 -/
theorem massEqRange (hz:IntStep z R):(E.h A.mass).matUnder 1 z R =
    ∑ e ∈ Finset.range (2*E.sumR), (E.saturatedHull (e+1)).matUnder 1 z R-E.sumR*z.mom1 := by
  have ae:(fun a:ℝ => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R-if a < 0 then z.mom1 else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionAt a)).matUnder 1 z R-if a ≤ 0 then z.mom1 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with a (ha:a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count: ∑ i ∈ Finset.Ioc (-(E.sumR:ℤ)) E.sumR, (if (i:ℝ) ≤ 0 then z.mom1 else 0) = E.sumR*z.mom1 := by
    have:(Finset.Ioc (-(E.sumR:ℤ)) E.sumR).filter (fun i:ℤ => (i:ℝ) ≤ 0) = Finset.Ioc (-(E.sumR:ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [intEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange3 E fun e => (E.saturatedHull e).matUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have: ⌈a⌉ ≤ -(E.sumR:ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq E hz (by rw [Data.sectionAt]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have:(E.sumR:ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionAt a = 0 by rw [Data.sectionAt]; omega, valEqZero243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]
include d in
/-- 用b控制和式 -/
theorem padicValBd2 (h₀:E.saMvP (0, 1)) (hu:u ≠ 0) (hoff:E.saMvP (u, 1)) (fin:A.IsFinGenerated z) (hz:IntStep z R) :
    padicValInt ℓ u*((E.h A.mass).matUnder 1 z R-z.mom1 * ∑ v, (E.z v).mom1) -
      2*R * ∑ e ∈ Finset.range (2*E.sumR), A.localDefect ℓ (ev 0 (e+1)) (E.sections (e+1)) ≤
      (A.pl ℓ).b (E.rHBd (u, 1)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • z)) := by
  have lab := E.oneInfty hoff.1
  rw [E.stepVarEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_:e ∈ Finset.range (2*E.sumR)) =>
    padicLeEvalNe d E ℓ h₀ hu hoff fin hz (e+1)
  rw [ioc3 ℓ lab _ ((A.pl ℓ).intgIdL _ 0).2.1]
  simp only [E.stepEqComapNe hoff, ← mat116]
  rw [iocEqRange3 E fun e => A.grpPrimes ℓ (ratIm (ev u e) (E.sections e)) _, massEqRange E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, rangeEqSum2]
  ring
end APF.PadicPure
end
end

/- P.M88585 -/
section
open scoped NNReal ENNReal
noncomputable section
namespace APF.PadicPure
open SMS SMS.Sub BinFm AGG
variable {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k)
/-- 取renameLeAdd为linMat 1 0 e -/
abbrev renameLeAdd (e:ℕ):Matrix (Fin (e+1)) (Fin e) ℤ := linMat 1 0 e
/-- 将matZ值化为linMat 1 0 e -/
theorem mat388 (e:ℕ):matZ ℚ (renameLeAdd e) = linMat 1 0 e := by
  ext i j
  simp [linMat]
/-- 用外延性证积为一 -/
theorem addEqOne15 (e:ℕ):mat76 ℤ (Fin.succ:Fin e → Fin (e+1))*renameLeAdd e = 1 := by
  rw [matEqSubmat]
  ext i j
  simp [linMat, Matrix.one_apply, Fin.ext_iff]
/-- 化简求restrictedKernel的值 -/
theorem addEqEvalNe2 (h₀:E.saMvP (0, 1)) (e:ℕ) :
    restrictedKernel (ev 0 (e+1)) (E.sections (e+1)) = ratIm (renameLeAdd e) (E.sections e) := by
  have off:E.saMvP (0, -1) := ⟨by simp, fun v => by simpa [Data.degNeEval] using h₀.2 v⟩
  rw [restrictedKernel, ratIm, mat116, mat388, smsSub2 (by simp), ← E.comapSmId5 off e, comapEqSub, inf_comm]
  simp
/-- 用和控制d.deg -/
theorem degBd5 {e:ℕ} {S:A.M.Sub (Fin e)} (hS:A.StepGen S) :
    d.deg (ratIm (renameLeAdd e) S) ≤ d.deg S+2*lamBinEnt (2*e+1) := by
  have div := d.addBd22 hS (p := (0, 1)) isCoprime_one_right
  have split := d.intEqDeg (CharZeroInj.triv A) (addEqOne15 e) hS
  rw [d.trivEqDeg, d.trivEqDeg, ← d.int4 hS, mat388] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith
/-- 以乘2的积约束d.intDefect -/
theorem intLeAdd {e:ℕ} {S:A.M.Sub (Fin e)} (hS:A.StepGen S):d.intDefect S (ev 0 e) ≤ 2*lamBinEnt (e+1) := by
  have norm:StepLog2 (matZ ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [dep2, h]
    · simp [dep2, h.ne']
  simpa [d.int4 hS] using d.logCardLe hS one_pos norm
/-- 用和控制A.globalDefect -/
theorem addLeDeg (h₀:E.saMvP (0, 1)) (e:ℕ):A.globalDefect (ev 0 (e+1)) (E.sections (e+1)) ≤
    d.deg (E.sections e)-d.deg (E.sections (e+1))+4*lamBinEnt (2*e+2) := by
  have word := finA E.toData E.fin
  have h₁ := intLeAdd d (word (e+1))
  have h₂ := degBd5 d (word e)
  have h₃ := d.nonpos _ (sub16 (matZ ℚ (ev 0 (e+1))) (word (e+1)))
  have h₄:lamBinEnt (e+1+1) ≤ lamBinEnt (2*e+2) := monotone4 (by omega)
  have h₅:lamBinEnt (2*e+1) ≤ lamBinEnt (2*e+2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, addEqEvalNe2 E h₀] at h₁
  linarith
/-- 反证得1≤E.H -/
theorem oneBd4 (hR:1 ≤ E.sumR):1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero:E.exIsFac v = 0 := by
    ext i j
    have:(E.exIsFac v i j).natAbs ≤ maxAbs (E.exIsFac v) :=
      Finset.le_sup (f := fun p:Fin 2 × Fin 2 => (E.exIsFac v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v
/-- 用对数控制乘2的积 -/
theorem logBd9 {R H:ℕ} (hR:1 ≤ R) (hH:1 ≤ H) :
    2*R*(4*lamBinEnt (4*R)) ≤ 96*R^2*Real.log (2*H*R) := by
  have hR':(1:ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHAux:(1:ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁:(R:ℝ) ≤ H*R := le_mul_of_one_le_left (by linarith) hHAux
  have h₂:(H*R:ℝ) ≤ (H*R)^3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log:Real.log (2*(4*R:ℕ)) ≤ 3*Real.log (2*H*R) := by
    rw [show (3:ℝ) = (3:ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H:ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity:(0:ℝ) ≤ 32*R^2)
  rw [lamBinEnt]
  push_cast at this ⊢
  linarith
/-- 用有限和定义rangeA2 -/
def rangeA2 (ℓ:Nat.Primes):ℝ := ∑ e ∈ Finset.range (2*E.sumR), A.localDefect ℓ (ev 0 (e+1)) (E.sections (e+1))
/-- 推出0≤rangeA2 E ℓ -/
theorem rangeNonneg2 (ℓ:Nat.Primes):0 ≤ rangeA2 E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
/-- 用和控制对数和 -/
theorem rangeLeDeg (h₀:E.saMvP (0, 1)) (s:Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeA2 E ℓ*Real.log ℓ ≤ -d.deg (E.sections (2*E.sumR))+2*E.sumR*(4*lamBinEnt (4*E.sumR)) := by
  have word := finA E.toData E.fin
  have one: ∀ e ∈ Finset.range (2*E.sumR), ∑ ℓ ∈ s, A.localDefect ℓ (ev 0 (e+1)) (E.sections (e+1))*Real.log ℓ ≤
      d.deg (E.sections e)-d.deg (E.sections (e+1))+4*lamBinEnt (4*E.sumR) := fun e he => by
    have part := (summGtLog (d.summable (ev 0 (e+1)) _ (word (e+1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have powLeAdd:lamBinEnt (2*e+2) ≤ lamBinEnt (4*E.sumR) := monotone4 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((addLeDeg d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.sections e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [rangeA2, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]
/-- 由sum_nonneg推得rangeLeLog -/
theorem rangeLeLog {C₀ C:ℝ} (hC₀:d.LogDeg C₀) (hC:C₀+96 ≤ C) (h₀:E.saMvP (0, 1))
    (s:Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeA2 E ℓ*Real.log ℓ ≤ ∑ v, d.D (E.z v)+C*E.sumR^2*Real.log (2*E.H*E.sumR) := by
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · simpa [rangeA2, hR] using Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  have gam := (hC₀ E (2*E.sumR) (Nat.le_succ _) hR).1
  have log:0 ≤ Real.log (2*E.H*E.sumR) := by exact_mod_cast Real.log_natCast_nonneg (2*E.H*E.sumR)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR:ℝ)) log)
  rw [Finset.sum_neg_distrib] at gam
  linarith [rangeLeDeg d E h₀ s, logBd9 hR (oneBd4 E hR)]
end APF.PadicPure
end
end

/- P.M63701 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF
namespace ResTriv
open RMA AGG BinFm
variable {A:AGG} (d:ArakDeg A) {k:ℕ} (E:SuppDeg A k) {p:ℤ × ℤ}
/-- 将d.D展开为有限和 -/
theorem range70 (hp:IsCoprime p.1 p.2) :
    d.D (E.saturatedFil.fiber (atTopElim p)) = ∑ j ∈ Finset.range (2*E.sumR), -d.deg ((E.saturatedFil.fiber (atTopElim p)).step (E.sumR-j)) := by
  have ne := zNeZero3 ℚ hp
  have sum := d.ioc2 (CharZeroInj.triv A) (massA E.toData E.fin ne) (E.oneInfty ne)
  simp only [d.trivE, d.trivEqDeg] at sum
  rw [Finset.sum_neg_distrib, ← RedEmptyLeft.iocEqRange _ fun a => d.deg ((E.saturatedFil.fiber (atTopElim p)).step a)]
  exact sum
/-- 逐项相加控制距离 -/
theorem oneLeCard (hp:IsCoprime p.1 p.2) {P:Nat.Primes} (E':KillingSm E P) :
    dist (A.reduceFil P (E.saturatedFil.fiber (atTopElim p))) (E'.1.saturatedFil.fiber (p.1, p.2))^2 ≤ 4*E.sumR * ∑ j ∈ Finset.range (2*E.sumR),
      RLat.rkDist (A.red P ((E.saturatedFil.fiber (atTopElim p)).step (E.sumR-j))) ((E'.1.saturatedFil.fiber (p.1, p.2)).step (E.sumR-j)) := by
  have ne:atTopElim p ≠ 0 := zNeZero3 ℚ hp
  have ne' := zNeZero3 (AlgClosZMod P) hp
  have hx:StepLog (A.reduceFil P (E.saturatedFil.fiber (atTopElim p))) 1 E.sumR := res11 P (suppMonomialIff.2 (E.oneInfty ne))
  have hy:StepLog (E'.1.saturatedFil.fiber (p.1, p.2)) 1 E.sumR := suppMonomialIff.2 (dEq E E' ▸ E'.1.oneInfty ne')
  have mean:(A.reduceFil P (E.saturatedFil.fiber (atTopElim p))).mom1 = (E'.1.saturatedFil.fiber (p.1, p.2)).mom1 := by
    simp only [E.sum3 ne, E'.1.sum3 ne', E'.2.2.1, resE2]
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
    (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR:ℝ) ▸ ha)]; exact le_top))
    (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR:ℝ) ▸ ha)]; exact bot_le))] at law
  simp only [one_mul, mul_one] at law
  rw [RedEmptyLeft.iocEqRange _ fun a =>
    RLat.rel ((A.reduceFil P (E.saturatedFil.fiber (atTopElim p))).step a) ((E'.1.saturatedFil.fiber (p.1, p.2)).step a)] at law
  refine (law.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity))
  exact RLat.relBd10 _ _
/-- 用d.log14 C E p控制乘2的积 -/
theorem facBd2 {C₀ C:ℝ} (h₀:0 ≤ C₀) (hC:16*C₀+416 ≤ C) (p:ℤ × ℤ) :
    2*(2*E.sumR*exLogCard d E C₀ p) ≤ d.log14 C E p := by
  have hD:0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  have hh := valNonneg2 p
  have hL:0 ≤ Real.log (2*E.H*(E.sumR+1)) := by exact_mod_cast Real.log_natCast_nonneg (2*E.H*(E.sumR+1))
  rw [ArakDeg.log14, exLogCard, algMap]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have:0 ≤ C := by linarith
    simp only [hR, Nat.cast_zero, mul_zero, zero_mul] at hL ⊢
    positivity
  have hH:(1:ℝ) ≤ E.H := Nat.one_le_cast.2 (RedEmptyLeft.oneBd4 E hR)
  have hR':(1:ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
  have log:Real.log (2*E.H*E.sumR) ≤ Real.log (2*E.H*(E.sumR+1)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqLogNonneg_60:0 ≤ Real.log (2*E.H*E.sumR) := Real.log_nonneg (by nlinarith)
  generalize ∑ v, d.D (E.z v) = D, Real.log (2*E.H*E.sumR) = L₀, Real.log (2*E.H*(E.sumR+1)) = L,
    ht p = h at *
  generalize (E.sumR:ℝ) = R at *
  calc 2*(2*R*((2*R+1)*(2*(D+C₀*R^2*L₀))+(104*(R+1)^2*L+2*(R+1)*h)))
      ≤ 2*(2*(R+1)*((2*(R+1))*(2*(D+C₀*(R+1)^2*L)) +
        (104*((R+1)*(R+1)^2)*L+2*((R+1)*(R+1)^2)*h))) := by
        gcongr <;> nlinarith
    _ = (R+1)^2*(16*D+(R+1)^2*((16*C₀+416)*L+8*h)) := by ring
    _ ≤ (R+1)^2*(C*D+(R+1)^2*(C*L+C*h)) := by gcongr <;> linarith
    _ = _ := by ring
/-- 以乘4的积约束幂 -/
theorem errBd {C₀ C:ℝ} (h₀:0 ≤ C₀) (gam:d.LogDeg C₀) (hC:16*C₀+416 ≤ C)
    (hp:IsCoprime p.1 p.2):d.D (E.saturatedFil.fiber (atTopElim p)) ≤ d.log14 C E p ∧
    ∃ err:Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s:Finset Nat.Primes, ∑ P ∈ s, err P*Real.log P ≤ d.log14 C E p) ∧
      ∀ P (E':Data (A.res P).M k), E.ResH P E' →
        dist (A.reduceFil P (E.saturatedFil.fiber (atTopElim p))) (E'.saturatedFil.fiber (p.1, p.2))^2 ≤ 4*E.sumR*err P := by
  choose! ε placeForm using fun j (hj:j ∈ Finset.range (2*E.sumR)) => stepGt13 d E gam hp (Finset.mem_range.1 hj)
  have total: ∀ {f:ℕ → ℝ}, (∀ j ∈ Finset.range (2*E.sumR), f j ≤ exLogCard d E C₀ p) →
      2 * ∑ j ∈ Finset.range (2*E.sumR), f j ≤ d.log14 C E p := fun {f} hf => by
    have sum := Finset.sum_le_card_nsmul _ _ _ hf
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at sum
    linarith [facBd2 d E h₀ hC p]
  refine ⟨?_, fun P => 2 * ∑ j ∈ Finset.range (2*E.sumR), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (placeForm j hj).nonneg P), fun s => ?_,
    fun P E' h => (oneLeCard E hp ⟨E', h⟩).trans ?_⟩
  · have valuationDistinct_2 := total fun j hj => (placeForm j hj).degBd11
    rw [← range70 d E hp] at valuationDistinct_2
    linarith [d.valNonneg4 (massA E.toData E.fin (show atTopElim p ≠ 0 from zNeZero3 ℚ hp))]
  · simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact total fun j hj => (placeForm j hj).infLeHt s
  · refine mul_le_mul_of_nonneg_left (le_of_le_of_eq ?_ (Finset.mul_sum ..).symm) (by positivity)
    exact Finset.sum_le_sum fun j hj => (placeForm j hj).opTgt P ⟨E', h⟩
end ResTriv
end APF
end
end

/- P.M55782 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open AGG SMS.Sub Matrix
variable {A:AGG} (d:ArakDeg A) {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ:A.M.Sub ι} {S:A.M.Sub κ} (r:Matrix κ ι ℤ)
omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
/-- 化简证matZ与fromCols换序 -/
theorem mat150:matZ ℚ (fromCols r (1:Matrix κ κ ℤ)) = fromCols (matZ ℚ r) 1 := by
  ext k (i | i) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- 将matZ值化为fromCols 1 0 -/
theorem fromColsE4:matZ ℚ (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [Matrix.one_apply]
/-- 验证交满足ratIm -/
theorem evalNeEqSm (Γ:A.M.Sub ι) (S:A.M.Sub κ) :
    ratIm (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) (restrictedKernel (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S)) =
            Γ ⊓ S.comap (matZ ℚ r) ∧
      restrictedKernel (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) (restrictedKernel (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S)) = ⊥ := by
  have hIff_2: ∀ {x}, x ∈ (restrictedKernel (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        arAct A.M.W (matZ ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [restrictedKernel, mat150, iffIff, dirIffInl, sysActIff, subIff3, arAct6, arEqEval,
      eq_neg_iff_add_eq_zero]
  have fst: ∀ x, arAct A.M.W (matZ ℚ (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [fromColsE4, arAct6, arEqEval, arEqZero, add_zero]
  refine ⟨aEqB fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => subIff3.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := hIff_2.1 hx
    rw [fst]
    exact ⟨h₁, sysActIff.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-arAct A.M.W (matZ ℚ r) y), hIff_2.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁:(fun i => x (.inl i)) = 0 := fst x ▸ subIff3.1 (sysActIff.1 hx.2)
    have h₂ := (hIff_2.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]
/-- 线性组合证ratIm为顶元 -/
theorem evalNeEqTop2 (h:FMS.rank Γ+FMS.rank S = FMS.rank (Γ ⊓ S.comap (matZ ℚ r))+Fintype.card κ) :
    ratIm (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S) = ⊤ := by
  have h₁ := FMS.rankMapKer (matZ ℚ (fromCols r (1:Matrix κ κ ℤ))) (dirSp Γ S)
  have h₂ := FMS.rankMapKer (matZ ℚ (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)))
    (restrictedKernel (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S))
  have e₁ := congrArg FMS.rank (evalNeEqSm r Γ S).1
  have e₂ := congrArg FMS.rank (evalNeEqSm r Γ S).2
  rw [FMS.rank_bot] at e₂
  rw [FMS.rank_directSum] at h₁
  refine FMS.aEqB4 le_top ?_
  rw [FMS.rankmass, A.mass]
  linarith
/-- 用d.degSupp控制基数 -/
theorem logLeSm2 (ν:CharZeroInj A) (hΓ:A.StepGen Γ) (hS:A.StepGen S)
    (top:ratIm (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S) = ⊤) (s:Finset Nat.Primes) (hs:Disjoint s ν.supp)
    {q:ℚ} (hq:0 < q) :
    d.degSupp ν Γ+d.degSupp ν S + ∑ ℓ ∈ s, Real.log ℓ*A.localDefect ℓ (fromCols r (1:Matrix κ κ ℤ)) (dirSp Γ S) +
        FMS.rank S*Real.log q-d.ratDefect (dirSp Γ S) (fromCols (matZ ℚ r) (q • 1)) -
        lamBinEnt (Fintype.card ι+Fintype.card κ) ≤ d.degSupp ν (Γ ⊓ S.comap (matZ ℚ r)) := by
  have hsum := smsSubmodules hΓ hS
  have hK := subSubmSys (fromCols r (1:Matrix κ κ ℤ)) hsum
  have h₁ := d.evalNeLeInt ν (fromCols r (1:Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.evalNeLeInt ν (fromCols (1:Matrix ι ι ℤ) (0:Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.mat171 hΓ hS (matZ ℚ r) (1:Matrix κ κ ℚ) hq.ne'
  have cut := d.matLeCard (smsInf hsum (comapSmSub (fromCols (matZ ℚ r) (q • (1:Matrix κ κ ℚ))) sub21))
  rw [top, d.subEqZero11, d.add140 ν hΓ hS, ← d.int4 hsum, mat150] at h₁
  rw [(evalNeEqSm r Γ S).1, (evalNeEqSm r Γ S).2, d.subEqZero9, Finset.sum_empty, ← d.int4 hK, fromColsE4] at h₂
  rw [SMS.Sub.matEqS, abs_of_pos (Rat.cast_pos.2 hq), ← mat150] at scale
  rw [← mat150] at h₁
  linarith
end FromColsSubTh
end APF
end
end

/- P.M01150 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open AGG SMS.Sub Matrix
variable {A:AGG} (d:ArakDeg A) {ι ι' κ J:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]
omit [Fintype ι] [Fintype κ] [Fintype J] in
/-- matZ与blockDiagonal换序 -/
theorem blockDiagonal4 (t:J → Matrix κ ι ℤ) :
    matZ ℚ (blockDiagonal t) = blockDiagonal fun j => matZ ℚ (t j) := blockDiagonal_map t _ Int.cast_zero
/-- 将d.intDefect展开为求和 -/
theorem int39 {S:J → A.M.Sub ι} (hS: ∀ j, A.StepGen (S j)) (t:J → Matrix κ ι ℤ) :
    d.intDefect (SMS.Sub.pi S) (blockDiagonal t) = ∑ j, d.intDefect (S j) (t j) := by
  have himgAux:ratIm (blockDiagonal t) (SMS.Sub.pi S) = SMS.Sub.pi fun j => ratIm (t j) (S j) := by
    rw [ratIm, blockDiagonal4, prodSubmsId3]
  have hkerAux:restrictedKernel (blockDiagonal t) (SMS.Sub.pi S) = SMS.Sub.pi fun j => restrictedKernel (t j) (S j) := by
    rw [restrictedKernel, blockDiagonal4, ← subEqBot10, prodSubmsId2, ← subE8]
  have relToReal: ∀ ℓ, A.localDefect ℓ (blockDiagonal t) (SMS.Sub.pi S) = ∑ j, A.localDefect ℓ (t j) (S j) := fun ℓ => by
    rw [AGG.localDefect, show SMS.Sub.map _ _ = _ from himgAux, grpOverEqSubmSys, grpOverEqSubmSys, prodSubmsId3, MSys.rel12]
    exact ENNReal.toReal_sum fun j _ => matNe ℓ (d.summable _ _ (hS j))
  have tau:A.globalDefect (blockDiagonal t) (SMS.Sub.pi S) = ∑ j, A.globalDefect (t j) (S j) := by
    simp only [AGG.globalDefect, relToReal, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summGtLog (d.summable _ _ (hS j))
  rw [ArakDeg.intDefect, himgAux, hkerAux, tau, d.subEqDeg hS, d.subEqDeg fun j => subSubmSys _ (hS j),
    d.subEqDeg fun j => sub16 _ (hS j)]
  simp only [ArakDeg.intDefect, Finset.sum_add_distrib, Finset.sum_sub_distrib]
/-- 将d.ratDefect展开为求和 -/
theorem smsEqSum3 {S:J → A.M.Sub ι} (hS: ∀ j, A.StepGen (S j)) (t:J → Matrix κ ι ℚ) :
    d.ratDefect (SMS.Sub.pi S) (blockDiagonal t) = ∑ j, d.ratDefect (S j) (t j) := by
  let N:ℤ := denMat (blockDiagonal t)
  have hN₀:N ≠ 0 := Int.natCast_ne_zero.2 (valPos34 _).ne'
  let t':J → Matrix κ ι ℤ := fun j => of fun k i => mat195 (blockDiagonal t) (k, j) (i, j)
  have cast: ∀ j, matZ ℚ (t' j) = (N:ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (matEqMat (blockDiagonal t)) (k, j)) (i, j)
  rw [d.int26 (smsSub3 hS) hN₀ (t' := blockDiagonal t')
    (by rw [blockDiagonal4, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), int39 d hS,
    prodSubmsId3, FMS.smsEqSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.int26 (hS j) hN₀ (cast j)).symm
variable {S₀:A.M.Sub ι} {t:Matrix Unit ι ℚ}
/-- 用基数控制d.ratDefect -/
theorem fromLeLog (h₀:A.StepGen S₀) (ht:(S₀.map t:A.M.Sub Unit) = ⊤) {U:A.M.Sub Unit} (hU:A.StepGen U)
    {c q:ℚ} (hc:0 < c) (hq:0 < q) (hn:StepLog2 t (q/c:ℚ)) :
    d.ratDefect (dirSp S₀ U) (fromCols (c • t) (q • 1)) ≤ (1-FMS.rank U)*Real.log c+FMS.rank U*Real.log q +
      d.ratDefect S₀ t-d.suppGtLog S₀ t U+3*lamBinEnt (2*Fintype.card ι+1) := by
  have e:fromCols (c • t) (q • (1:Matrix Unit Unit ℚ)) = c • fromCols t ((q/c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top:(dirSp S₀ U).map (fromCols t ((q/c) • (1:Matrix Unit Unit ℚ))) = ⊤ := by
    rw [directSumSubmsId, ht, top_sup_eq]
  have h := (abs_le.1 (d.matLeCard2 h₀ ht hU (div_pos hq hc) hn)).2
  have hc':(0:ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.add31 (smsSubmodules h₀ hU) _ hc.ne', top, show FMS.rank (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith
/-- 用基数和控制d.ratDefect -/
theorem fromBd2 {Γ:A.M.Sub ι'} (hΓ:A.StepGen Γ) (h₀:A.StepGen S₀) (ht:(S₀.map t:A.M.Sub Unit) = ⊤)
    {U:J → A.M.Sub Unit} (hU: ∀ j, A.StepGen (U j)) {r:Matrix J ι' ℚ} {g:J → Matrix ι ι' ℚ} {c:J → ℚ} {q:ℚ}
    (hc: ∀ j, c j ≠ 0) (hg: ∀ j, StepLog2 (g j) 1) (hmapAux: ∀ j, (Γ.map (g j):A.M.Sub ι) ≤ S₀)
    (hr: ∀ j i, r j i = c j*(t*g j) () i)
    (top:((dirSp Γ (BinFm.piSp U)).map (fromCols r (q • 1)):A.M.Sub J) = ⊤) :
    d.ratDefect (dirSp Γ (BinFm.piSp U)) (fromCols r (q • 1)) ≤ ∑ j, d.ratDefect (dirSp S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3*lamBinEnt ((Fintype.card ι+1)*Fintype.card J+(Fintype.card ι'+Fintype.card J)) := by
  have hS := smsSubmodules hΓ (submSys hU)
  let B:J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (mat76 ℚ fun _ => j)
  let G:Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T:J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have mvPIffEval:blockDiagonal T*G = mat76 ℚ (Prod.snd:Unit × J → J)*fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have:(blockDiagonal T*G) (k, j) i = (T j*B j) k i := by
      simp [G, Matrix.mul_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
    rw [this, matEqSubmat, fromCols_mul_fromBlocks]
    cases i <;> simp [Matrix.one_apply, hr, mat76, eq_comm]
  have norm:StepLog2 G 1 := fun p => FromSum.fromBlocksA3 (hg p.2) FromSum.mat303 FromSum.mat303
    (fun k i => by rw [mat76]; split_ifs <;> simp) p.1
  have le:(dirSp Γ (BinFm.piSp U)).map G ≤ SMS.Sub.pi fun j => dirSp S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine smsIff.2 fun j => ?_
    change arAct A.M.W (B j) x ∈ _
    rw [arEqElim2, arEqZero, arEqZero, add_zero, zero_add, arAct19]
    exact ⟨hmapAux j ⟨_, hx.1, rfl⟩, FromSum.iffEquiv.1 hx.2 j⟩
  have top':(SMS.Sub.pi fun j => dirSp S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [prodSubmsId3, ← subEqTop7]
    congr 1
    funext j
    rw [directSumSubmsId, smulSmulEq (hc j).isUnit, ht, top_sup_eq]
  have snd:Function.Injective (Prod.snd:Unit × J → J) := Prod.snd_injective
  have mon := d.optionLeftEqZero (smsSub3 fun j => smsSubmodules h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T*G)
    one_pos norm le (by rw [sub_self, comapEqTop]; exact le_top)
    (by rw [top', mvPIffEval, ← SMS.Sub.hIdL, top, SMS.Sub.subEqTop5 (matEqOne21 snd)])
  have perm := d.submatId6 (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [AnalyticKronecker.equivEqS] at perm
  rw [smsEqSum3 d fun j => smsSubmodules h₀ (hU j), mvPIffEval, matEqSubmat, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon
omit [DecidableEq J] in
/-- 选取q控制0 -/
theorem genEqMap (t:Matrix Unit ι ℚ) {c:J → ℚ} (hc: ∀ j, 0 < c j) :
    ∃ q:ℚ, 0 < q ∧ ∀ j, StepLog2 t (q/c j:ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p:J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))
end FromColsSubTh
end APF
end
end

/- P.M27654 -/
section
open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace APF
namespace FromColsSubTh
open AGG SMS.Sub Matrix CSys
/-- 用实数值控制差 -/
theorem intLeRel {T:CSys} {S n:T.toSMS.Sub Unit} (hS:T.IsPure S) (hn:n ∈ T.L Unit) :
    T.limTop2 S n-T.toLatSys.logIdx n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho:T.o ∈ T.L Unit := ZeroNeTopSupMem.smsSubMem2
  have lim := (tendstoGtComapNe hS hn).sub (tendstoGtComapNe hS ho)
  rw [valEqZero163 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨hltA, hnφ⟩ := comapNeEqInt2 hS hn φ
  obtain ⟨hRkEqBy5, hCoords_2⟩ := comapNeEqInt2 hS ho φ
  have le:S ≤ T.scale (-φ) S := (sId hS.1).ge.trans (subNonnegLe (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.relLeReal T.o (n ⊔ S) (T.scale (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (ZeroNeTopSupMem.relNe (T.L_le_C _ ho)
    ((relIff ((T.C _).sup_mem (T.L_le_C _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.relBd _ le_sup_left)))) h₁
  have h₃ := comapNeEqInt hRkEqBy5 hltA
  have h₄:0 ≤ (T.rel (n ⊔ T.scale (-φ) S) (T.o ⊔ T.scale (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, hCoords_2, LatSys.intEqZero]
  simp only [comapNe, SMS.Sub.nId] at h₃ ⊢
  linarith
variable {A:AGG} (ℓ:Nat.Primes) {y z:A.M.F} {R₀ R₁ e:ℕ} {u:ℤ}
/-- 用T定义weierstrassPE -/
def weierstrassPE (q:ℕ) (y:A.M.F) (R₀ j:ℕ):(A.pl ℓ).T.toSMS.Sub Unit :=
  (A.pl ℓ).T.scale (q*(R₀-j)) ((A.pl ℓ).realizeFiltration ((q:ℝ≥0) • y)).pt.1
/-- weierstrassPE属于T -/
theorem coordsMem (q j:ℕ):weierstrassPE ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := hSTendstoMem _ ((A.pl ℓ).realizeFiltration _).pt.2
/-- 转换数域，把差化为和 -/
theorem grpEqAdd (q j:ℕ) (S:A.M.Sub Unit) :
    (A.pl ℓ).T.limTop2 (A.realize ℓ S) (weierstrassPE ℓ q y R₀ j)-(A.pl ℓ).T.toLatSys.logIdx (weierstrassPE ℓ q y R₀ j) =
      A.grpPrimes ℓ S ((A.pl ℓ).isUnitIffEval ((q:ℝ≥0) • y))+q*((1-FMS.rank S)*(R₀-j-y.mom1)) := by
  have hν := ((A.pl ℓ).isUnitIffEval ((q:ℝ≥0) • y)).pt.2
  have e:weierstrassPE ℓ q y R₀ j = (A.pl ℓ).T.scale (-(-(q*(R₀-j-y.mom1)))) ((A.pl ℓ).isUnitIffEval ((q:ℝ≥0) • y)).pt.1 := by
    rw [GeoPlace.negNegStepEq, ← CSys.singleEqMul _ _ ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2), L2F.mul2, weierstrassPE]
    congr 1
    push_cast
    ring
  have intE:(A.pl ℓ).T.toLatSys.logIdx ((A.pl ℓ).isUnitIffEval ((q:ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).intgIdL _ y).2.1
  rw [e, add30 (A.isPurerank ℓ S).1 hν, intE6 _ hν, intE, (A.isPurerank ℓ S).2, grpPrimes, Fintype.card_unit]
  push_cast
  ring
/-- 用weierstrassPE控制映射 -/
theorem grpLeInt3 (hy:A.IsFinGenerated y) (hu:u ≠ 0) (hℓ:((ℓ:ℕ):ℤ) ∣ u) {i j:ℕ} {w:ℤ} (hw:u^(i-j) ∣ w) :
    (A.realize ℓ (y.step (R₀-i))).map (w • (1:Matrix Unit Unit ℤ)) ≤ weierstrassPE ℓ (padicValInt ℓ u) y R₀ j := by
  have:Fact (ℓ:ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀:(q:ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.isPurerank ℓ (y.step (R₀-i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val:padicValInt ℓ (u^(i-j)) = (i-j)*q := by
    rw [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow, hq, padicValInt]
  have h₂:(q:ℝ)*(R₀-j) + -(q*(R₀-i)) ≤ ((i-j)*q:ℕ) := by
    have:(i:ℝ) ≤ (i-j:ℕ)+j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).isLUB_realizeFilt _ (hy.smul q).1).1 ⟨q*(R₀-i), rfl⟩
  simp only [L2F.stepBd hq₀, NNReal.coe_natCast, ← A.realize_eq_pl] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (matLeS _ _ _).trans (le_trans ?_
    ((monotoneA _ ((A.pl ℓ).T.scaleC _ _ hC) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2)).2 h₃))
  rw [← CSys.singleEqMul _ _ hC, A.map_smul_eq_scale_padicValInt ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact subNonnegLe h₂ hC
/-- 改写证函数属于A.realize -/
theorem grpOverMem3 {ι:Type} [Fintype ι] {U:ι → A.M.Sub Unit} {x} (hx:x ∈ (A.realize ℓ (BinFm.piSp U)).1) (j:ι) :
    (fun _:Unit => x j) ∈ (A.realize ℓ (U j)).1 := by
  rw [grpEqUniv] at hx
  exact comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j))
/-- 把A.realize化为映射 -/
theorem grpOver24 {g:Matrix (Fin 2) (Fin 2) ℤ} (hg:g.det = 1) :
    A.realize ℓ (exMvIdeal (matZ ℚ g) y R₀ e) = (A.realize ℓ (evalEqZero4 y R₀ e)).map (BinFm.symMat g e) := by
  have split:BinFm.symMat g.adjugate e*BinFm.symMat g e = 1 := by
    rw [← BinFm.matE16, mul_adjugate, hg, one_smul, BinFm.matEqOne3]
  rw [← grpOver3 ℓ split, exMvIdeal]
  exact congrArg (fun t => A.realize ℓ (SMS.Sub.map t _)) (BinFm.mat35 (Int.castRingHom ℚ) g e).symm
variable (d:ArakDeg A) {Γ:A.M.Sub (Fin e)} {g:Matrix (Fin 2) (Fin 2) ℤ} {r:Matrix (Fin (2*R₁)) (Fin e) ℤ}
include d
/-- 用A.localDefect控制和式 -/
theorem padicLeCols (hΓ:A.StepGen Γ) (hy:A.IsFinGenerated y) (hz:A.IsFinGenerated z) (hR:BinFm.IntStep z R₁) (hg:g.det = 1)
    (le:Γ ≤ exMvIdeal (matZ ℚ g) y R₀ e)
    (top:ratIm (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) (dirSp Γ (BinFm.mulEqPr z R₁)) = ⊤)
    (hu:u ≠ 0) (dvd: ∀ j i, u^(i.1-j.1) ∣ (r*BinFm.symMat g e) j i) (hℓ:((ℓ:ℕ):ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u:ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, sub50 z R₁ j*(R₀-j-y.mom1) ≤
      A.localDefect ℓ (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) (dirSp Γ (BinFm.mulEqPr z R₁)) := by
  have fin := matNe ℓ (d.summable (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) _
    (smsSubmodules hΓ (submSys fun j:Fin (2*R₁) => hz.2 (R₁-j))))
  have image:(A.realize ℓ Γ).map r ≤ (A.realize ℓ (evalEqZero4 y R₀ e)).map (r*BinFm.symMat g e) := by
    rw [← SMS.Sub.hIdL, ← grpOver24 ℓ hg]
    exact monoE r ((A.realize ℓ).mono le)
  have coords := (A.pl ℓ).T.relBd50 (A.pl ℓ).T.o
    (fun j:Fin (2*R₁) => weierstrassPE ℓ (padicValInt ℓ u) y R₀ j ⊔ A.realize ℓ (z.step (R₁-j)))
    (X := (A.realize ℓ Γ).map r ⊔ A.realize ℓ (BinFm.mulEqPr z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := addIff3.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact addIff3.2 ⟨_, arActMem j (grpOverMem3 ℓ hc) fun i => grpLeInt3 ℓ hy hu hℓ (dvd j i), _,
        grpOverMem3 ℓ hs j, rfl⟩
  have tau:A.localReal ℓ (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) (dirSp Γ (BinFm.mulEqPr z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.realize ℓ Γ).map r ⊔ A.realize ℓ (BinFm.mulEqPr z R₁)) := by
    rw [localReal, show SMS.Sub.map _ _ = _ from top, subE2, A.realize_directSum, directSumSubmsId, SMS.Sub.matEqS]
  rw [← tau] at coords
  rw [ioc3 ℓ hR _ ((A.pl ℓ).intgIdL _ y).2.1, iocEqRange R₁ fun a => A.grpPrimes ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (grpEqAdd ℓ _ j _).ge.trans
    (intLeRel (A.isPurerank ℓ _).1 (coordsMem ℓ _ _))
/-- 验证和满足A.mvP4 -/
theorem mvPLeLog3 (hΓ:A.StepGen Γ) (hy:A.IsFinGenerated y) (hz:A.IsFinGenerated z) (hR:BinFm.IntStep z R₁) (hg:g.det = 1)
    (le:Γ ≤ exMvIdeal (matZ ℚ g) y R₀ e)
    (top:ratIm (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) (dirSp Γ (BinFm.mulEqPr z R₁)) = ⊤)
    {u:ℕ} (hu:u ≠ 0) (dvd: ∀ j i, (u:ℤ)^(i.1-j.1) ∣ (r*BinFm.symMat g e) j i) :
    A.mvP4 u z y+Real.log u * ∑ j, sub50 z R₁ j*(R₀-j-y.mom1) ≤ ∑ ℓ ∈ idealNeZero u, Real.log ℓ *
      A.localDefect ℓ (fromCols r (1:Matrix (Fin (2*R₁)) (Fin (2*R₁)) ℤ)) (dirSp Γ (BinFm.mulEqPr z R₁)) := by
  rw [mvPEqIco hu, ← logE18 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [logInt, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (padicLeCols ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((asIdealIff hu).1 hℓ))) (Real.log_natCast_nonneg _)
end FromColsSubTh
end APF
end
end

/- P.M94683 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open AGG SMS.Sub
open Matrix hiding zpow_neg inv_zpow
variable {A:AGG} {y z:A.M.F} {R₀ R₁ e:ℕ}
/-- 用差定义evalNeElim -/
def evalNeElim (x:ℚ) (R₀ e j:ℕ):Matrix (Fin (2*R₀+1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2*R₀-i.1 then i.1.choose j/2^e*x⁻¹^(i.1-2*R₀) else 0
/-- 用积定义evalIff -/
def evalIff (c x:ℚ) (R₀ e j:ℕ):ℚ := 2^e*c^((e:ℤ)-1-j)*x^((j:ℤ)-R₀)
/-- 分类证转换数域验证StepLog2 -/
theorem castAbsOne {x:ℚ} (hx:1 ≤ x) (j:ℕ):StepLog2 (evalNeElim x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, evalNeElim, of_apply]
  split_ifs
  · have h₁:(i.1.choose j:ℚ) ≤ 2^e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀:0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp
/-- 反证时用sub37 y R₀控制映射 -/
theorem iteEqRightLeTotalLe (hy:BinFm.IntStep y R₀) (x:ℚ) (j:ℕ):(evalEqZero4 y R₀ e).map (evalNeElim x R₀ e j) ≤ sub37 y R₀ := by
  refine truncLe fun k i h => ?_
  have hk:k.1 = 2*R₀-i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2*R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top
/-- 用外延性，将eval10化为积 -/
theorem evalEqEvalIff {a c:ℚ} (ha:a ≠ 0) (hc:c ≠ 0) {q:ℕ} (h:q ≤ e) (j:Fin q) (i:Fin e) :
    eval10 a c q e j i = evalIff c (c/a) R₀ e j*(mat110 (c/a) R₀*evalNeElim (c/a) R₀ e j) () i := by
  have hx:c/a ≠ 0 := div_ne_zero hc ha
  rw [evalEqPow h, Matrix.mul_apply, Finset.sum_eq_single ⟨2*R₀-i.1, by omega⟩
    (fun k _ hk => by rw [evalNeElim, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    evalNeElim, of_apply, ite_eq_left rfl, mat110, evalIff]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁:a^(i.1-j.1) = c^((i:ℤ)-j)*(c/a)^((j:ℤ)-i) := by
    rw [← neg_sub (i:ℤ), zpow_neg, ← inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂:c^((e:ℤ)-1-j) = c^((i:ℤ)-j)*c^(e-1-i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃:(c/a)^((j:ℤ)-i) = (c/a)^((j:ℤ)-R₀)*(c/a)^(((2*R₀-i.1:ℕ):ℤ)-R₀) *
      (c/a)⁻¹^(i.1-2*R₀) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp
/-- 转换数域，将Real.log化为和 -/
theorem log131 {a c:ℕ} (ha:0 < a) (hc:0 < c) (j:ℕ):Real.log (evalIff c (c/a) R₀ e j) =
    e*Real.log 2+(e-1-j)*Real.log c+(j-R₀)*Real.log (c/a) := by
  rw [evalIff]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl
variable (d:ArakDeg A) {Γ:A.M.Sub (Fin e)}
/-- 选取q控制对数 -/
theorem suppPos {a c:ℕ} (ha:0 < a) (hac:a ≤ c) (he:2*R₁ ≤ e) (hΓ:A.StepGen Γ) (xEqZero:A.IsFinGenerated y)
    (hy:BinFm.IntStep y R₀) (sr8:A.IsFinGenerated z) (le:Γ ≤ evalEqZero4 y R₀ e)
    (top:Γ.map (eval10 (a:ℚ) c (2*R₁) e) ⊔ BinFm.mulEqPr z R₁ = ⊤) {m:ℝ}
    (sections2:d.ratDefect (sub37 y R₀) (mat110 (c/a) R₀) ≤ y.mom1*Real.log (c/a)+m): ∃ q:ℚ, 0 < q ∧
    d.ratDefect (dirSp Γ (BinFm.mulEqPr z R₁)) (fromCols (eval10 (a:ℚ) c (2*R₁) e) (q • 1)) -
        FMS.rank (BinFm.mulEqPr z R₁)*Real.log q ≤
      ∑ j, sub50 z R₁ j*(e*Real.log 2+(e-1-j)*Real.log c-(R₀-j-y.mom1)*Real.log (c/a)) -
        d.logBd16 z y R₁ R₀ (c/a)+2*R₁*(m+3*lamBinEnt (4*R₀+3)) +
        3*lamBinEnt ((2*R₀+2)*(2*R₁)+(e+2*R₁)) := by
  have hc:0 < c := ha.trans_le hac
  have hx:(1:ℚ) ≤ c/a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos: ∀ j:Fin (2*R₁), 0 < evalIff c (c/a) R₀ e j := fun j => by rw [evalIff]; positivity
  have gEqInl := subEqTop13 hy (x := c/a) (by positivity)
  obtain ⟨q, hq, hn⟩ := genEqMap (mat110 (c/a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := fromBd2 d hΓ (rootSub xEqZero R₀) gEqInl (U := fun j:Fin (2*R₁) => z.step (R₁-j))
    (fun j => sr8.2 _) (q := q) (fun j => (pos j).ne') (fun j => castAbsOne hx j)
    (fun j => (monoE _ le).trans (iteEqRightLeTotalLe hy _ j))
    (evalEqEvalIff (by positivity) (by positivity) he)
    (by rw [directSumSubmsId, smulSmulEq hq.ne'.isUnit, SMS.Sub.matEqS]; exact top)
  have mvPIffEval := Finset.sum_le_sum fun (j:Fin (2*R₁)) (_:j ∈ Finset.univ) =>
    fromLeLog d (rootSub xEqZero R₀) gEqInl (sr8.2 (R₁-j)) (pos j) hq (hn j)
  have b:d.logBd16 z y R₁ R₀ (c/a) = ∑ j:Fin (2*R₁), (d.suppGtLog (sub37 y R₀) (mat110 (c/a) R₀)
      (z.step (R₁-j))-(1-sub50 z R₁ j)*(y.mom1*Real.log (c/a))) := by
    rw [ArakDeg.logBd16, iocEqRange R₁ fun i => d.suppGtLog (sub37 y R₀) (mat110 (c/a) R₀) (z.step i) -
      FMS.rank (z.step i)*(y.mom1*Real.log |((c/a:ℚ):ℝ)|), abs_of_pos (by positivity)]
    simp only [sub50, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon mvPIffEval
  rw [show 2*(2*R₀+1)+1 = 4*R₀+3 by ring] at mvPIffEval
  have count:2*R₁*(m+3*lamBinEnt (4*R₀+3)) = ∑ _j:Fin (2*R₁), (m+3*lamBinEnt (4*R₀+3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [BinFm.mulEqPr, BinFm.sum7, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (mvPIffEval.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [log131 ha hc, sub50]
  linarith
end FromColsSubTh
end APF
end
end

/- P.M95182 -/
section
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace APF
open RMA CAT0
namespace CastSeparable
variable {A:AGG} (d:ArakDeg A) (ν:A.CharZeroInj) {B:ℕ} (c:Nat.Primes → Fin B) {a:ℝ} {y z:A.M.F}
/-- 以ν.supp为首项构造move -/
def move (g:renamingGroup MAI):A.CharZeroInj :=
  ⟨ν.supp, fun ℓ => g • ν.n ℓ, fun ℓ => (A.intE3 ℓ g _).1.trans (ν.intE ℓ)⟩
/-- 定义zRange -/
def zRange (s:Finset (Fin B)):A.CharZeroInj := ⟨ν.supp.filter fun ℓ => c ℓ ∈ s, ν.n, ν.intE⟩
/-- 以对数和定义size -/
def size (i:Fin B):ℝ := ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) L2Pt.o*Real.log ℓ
/-- 推出0≤Real.log ℓ -/
theorem logNonneg38 (ℓ:Nat.Primes):0 ≤ Real.log ℓ := Real.log_natCast_nonneg _
/-- 算术度数中有0≤size ν c i -/
theorem szNonneg (i:Fin B):0 ≤ size ν c i :=
  Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (logNonneg38 ℓ)
/-- 逐项证核对move对大小的影响 -/
theorem sz4 (g:renamingGroup MAI) (i:Fin B):size (move ν g) c i = size ν c i :=
  Finset.sum_congr rfl fun ℓ _ => by
    rw [← dist_smul g (ν.n ℓ), (A.intE3 ℓ g (ν.n ℓ)).2]; rfl
/-- 化简得zRange ν c .univ=ν -/
theorem univEqRk:zRange ν c .univ = ν := by simp [zRange]
/-- 将suppLog值化为d.suppLog ν y -/
theorem suppLogE (g:renamingGroup MAI) (hy:A.IsFinGenerated y):d.suppLog (move ν g) (A.toGsGeo.actFil g y) = d.suppLog ν y := by
  rw [ArakDeg.suppLog, ArakDeg.suppLog, d.actAbsEq g hy]
  exact congrArg _ (Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ g y y _).2)
set_option maxHeartbeats 600000 in
/-- 核对actFil对suppLog的影响 -/
theorem suppLog6 {g:renamingGroup MAI} (h: ∀ ℓ ∈ ν.supp, g • ν.n ℓ = ν.n ℓ) (hy:A.IsFinGenerated y) :
    d.suppLog ν (A.toGsGeo.actFil g y) = d.suppLog ν y := by
  rw [← suppLogE d ν g hy]
  simp only [ArakDeg.suppLog, move]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [h ℓ hℓ]
/-- 由同余性传递StepLog条件 -/
theorem actApp2 (g:renamingGroup MAI) {δ R:ℝ} (h:StepLog y δ R):StepLog (A.toGsGeo.actFil g y) δ R :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a),
    (congrArg ((A.act.hom g).app Unit) h.2.1).trans (map_top _),
    fun a ha => (congrArg ((A.act.hom g).app Unit) (h.2.2 a ha)).trans (map_bot _)⟩
/-- 将negShift写作A.toGsGeo.actFil值 -/
theorem psiLeEq (g:renamingGroup MAI) (y:A.M.F):(A.toGsGeo.actFil g y).negShift = A.toGsGeo.actFil g y.negShift := by
  rw [L2F.negShift, A.toGsGeo.sgMatEq]; rfl
/-- 比较radius第1个输入 -/
theorem isoEqEq3 (g:renamingGroup MAI) (y:A.M.F):radius (A.toGsGeo.actFil g y).negShift = radius y.negShift := by
  rw [psiLeEq, radius, radius, ← (A.toGsGeo.isoAux2 g).dist_eq y.negShift 0, A.toGsGeo.exFilter]
/-- 用积控制差 -/
theorem subLeDist27 (ℓ:Nat.Primes) (y z:A.M.F) :
    (A.pl ℓ).b y (ν.n ℓ)-(A.pl ℓ).b z (ν.n ℓ) ≤ dist y.negShift z.negShift*dist (ν.n ℓ) L2Pt.o := by
  have := ((A.pl ℓ).intgIdL y z).2.2.2.2 _ _ (ν.intE ℓ) (A.pl ℓ).intEqZero
  rw [(A.pl ℓ).valEqZero16, (A.pl ℓ).valEqZero16, sub_zero, sub_zero] at this
  exact (le_abs_self _).trans this
/-- 用积控制相反数 -/
theorem suppLeMul (ha: ∀ i, size ν c i ≤ a) (s:Finset (Fin B)) (hy:A.IsFinGenerated y) :
    -d.suppLog (zRange ν c s) y ≤ B*a*radius y.negShift := by
  have total: ∑ ℓ ∈ ν.supp, dist (ν.n ℓ) L2Pt.o*Real.log ℓ ≤ B*a := by
    rw [← Finset.sum_fiberwise ν.supp c]
    exact (Finset.sum_le_card_nsmul .univ (size ν c) a fun i _ => ha i).trans_eq (by simp)
  have algMapIff: ∑ ℓ ∈ ν.supp with c ℓ ∈ s, Real.log ℓ*(A.pl ℓ).b y (ν.n ℓ) ≤
      (∑ ℓ ∈ ν.supp, dist (ν.n ℓ) L2Pt.o*Real.log ℓ)*radius y.negShift := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun ℓ _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun ℓ _ _ =>
        mul_nonneg (mul_nonneg dist_nonneg (logNonneg38 ℓ)) (valNN _))
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((A.pl ℓ).distBd13 y (ν.n ℓ))) (logNonneg38 ℓ)
    linarith
  have := mul_le_mul_of_nonneg_right total (valNN y.negShift)
  rw [ArakDeg.suppLog]
  simp only [zRange]
  linarith [d.valNonneg4 hy]
/-- 将差展开为对数和 -/
theorem univEqSupp (Λ:ℝ) (i:Fin B) (y:A.M.F) :
    maxLeRange d (zRange ν c .univ) Λ y-maxLeRange d (zRange ν c (Finset.univ.erase i)) Λ y =
      ∑ ℓ ∈ ν.supp with c ℓ = i, Real.log ℓ*(A.pl ℓ).b y (ν.n ℓ) := by
  have := Finset.sum_filter_add_sum_filter_not ν.supp (fun ℓ => c ℓ = i)
    fun ℓ => Real.log ℓ*(A.pl ℓ).b y (ν.n ℓ)
  simp only [maxLeRange, ArakDeg.suppLog, zRange, Finset.mem_univ, Finset.filter_true, Finset.mem_erase, and_true, ne_eq]
  linarith
/-- 以乘a的积约束差 -/
theorem univLeDist (ha: ∀ i, size ν c i ≤ a) (Λ:ℝ) (i:Fin B) (y z:A.M.F) :
    (maxLeRange d (zRange ν c .univ) Λ y-maxLeRange d (zRange ν c (Finset.univ.erase i)) Λ y) -
      (maxLeRange d (zRange ν c .univ) Λ z-maxLeRange d (zRange ν c (Finset.univ.erase i)) Λ z) ≤ a*dist y.negShift z.negShift := by
  rw [univEqSupp, univEqSupp, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) dist_nonneg)
  rw [size, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := mul_le_mul_of_nonneg_left (subLeDist27 ν ℓ y z) (logNonneg38 ℓ)
  linarith
/-- 比较adjLeSm第1参数的影响 -/
theorem valBdBd8 {I J:Finset MAI} (h:I ⊆ J):adjLeSm (coordPart J) ≤ adjLeSm (coordPart I) :=
  fun _ hg ω => funext fun n => congrFun (hg ω) ⟨n, h n.2⟩
/-- 核对actFil对maxLeRange的影响 -/
theorem memFilterEq {I:Fin B → Finset MAI} (fixed: ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (Λ:ℝ) (s:Finset (Fin B)) {g:renamingGroup MAI} (hg:g ∈ adjLeSm (coordPart (s.biUnion I))) (hy:A.IsFinGenerated y) :
    maxLeRange d (zRange ν c s) Λ (A.toGsGeo.actFil g y) = maxLeRange d (zRange ν c s) Λ y := by
  rw [maxLeRange, maxLeRange, isoEqEq3, suppLog6 d _ (fun ℓ hℓ => ?_) hy]
  obtain ⟨mem, hs⟩ := Finset.mem_filter.1 hℓ
  exact fixed ℓ mem g (valBdBd8 (Finset.subset_biUnion_of_mem I hs) hg)
/-- 选取t控制t平方 -/
theorem ptsLeEval [NeZero B] {I:Fin B → Finset MAI} (hI:Pairwise fun i j => Disjoint (I i) (I j))
    (fixed: ∀ ℓ ∈ ν.supp, ∀ h ∈ adjLeSm (coordPart (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (ha: ∀ i, size ν c i ≤ a)
    {C δ Λ ε:ℝ} (hC:d.LogLog C) (hδ:0 < δ) (hΛ:0 < Λ) (hε:0 < ε) {r:ℕ} (hr:δ ≤ r*δ)
    (err:C*(r*δ)*Real.log (2*(r*δ)/δ)/2+3/2*Λ*(r*δ)*δ ≤ ε)
    (hz:z ∈ TendstoSum A δ (r*δ)) :
    ∃ t, t^2 ≤ B*(2*a/Λ+8 * √(ε/Λ))^2 ∧ -d.suppLog ν z ≤ Λ/2*radius z.negShift^2+ε+B*a*t := by
  have a0:0 ≤ a := (szNonneg ν c 0).trans (ha 0)
  have psi_le: ∀ s, ∀ y ∈ TendstoSum A δ (r*δ), maxLeRange d (zRange ν c s) Λ y ≤ B*a*radius y.negShift := fun s y hy =>
    (sub_le_self _ (by positivity)).trans (suppLeMul d ν c ha s hy.1)
  have mat170: ∀ s, MetSpaceFix (TendstoSum A δ (r*δ)) L2F.negShift Λ ε (maxLeRange d (zRange ν c s) Λ) := fun s =>
    { bdd := ⟨B*a*(r*δ), Set.forall_mem_image.2 fun y hy => (psi_le s y hy).trans
        (mul_le_mul_of_nonneg_left (rBd7 (matE7 A) (hδ.le.trans hr) hy.2) (by positivity))⟩
      mid := fun y hy z hz => by
        obtain ⟨u, hu, le⟩ := distBd152 d (zRange ν c s) hC hδ hΛ.le hr hy hz
        exact ⟨u, hu, by linarith⟩ }
  obtain ⟨y, hy, max, q, hq, opTgt⟩ := univLeCard6 (X := A.M.F) ⟨0, A.toGsGeo.exFilter⟩ hI
    ⟨z, hz⟩ (fun g y hy => ⟨hy.1.valStrictBd g, actApp2 g hy.2⟩) psiLeEq hΛ hε a0 mat170
    (fun s g hg y hy => memFilterEq d ν c fixed Λ s hg hy.1) fun i y _ z _ => univLeDist d ν c ha Λ i y z
  have small:radius y.negShift ≤ dist y.negShift q := by
    have := L2F.distBd2 (matE7 A) y.negShift q
    rwa [L2F.midEq (matE7 A), A.valEqZero97 q hq] at this
  refine ⟨radius y.negShift, (pow_le_pow_left₀ (valNN _) small 2).trans (by simpa using opTgt), ?_⟩
  have := (max z hz).trans (add_le_add (psi_le _ y hy) le_rfl)
  rw [univEqRk, maxLeRange] at this
  linarith
end CastSeparable
end APF
end
end

/- P.M87397 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace GeoPlace
variable {𝔏:Type} [CRL 𝔏] (v:GeoPlace 𝔏)
/-- 用dist y y'控制距离 -/
theorem distBd26 (y y':L2F 𝔏):dist (v.isUnitIffEval y) (v.isUnitIffEval y') ≤ dist y y' :=
  (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')
end GeoPlace
namespace AGG
variable {A:AGG}
end AGG
end APF
end
end
