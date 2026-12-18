import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFiltrationLimits
import Conjectures.Goldbach.AlreadRationalRadical.ProjectivePointFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.ColumnRankLifts
import Conjectures.Goldbach.AlreadRationalRadical.DyadicSamples

/-! 从有限组数据构造饱和滤过，研究纤维、子模交的秩及独立性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M49581 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
namespace Data
variable {k:ℕ} (D:Data M k)
/-- 二元型滤过中函数单调 -/
private theorem monotoneGtStep (v:Fin k):Monotone fun j:ℕ => (D.z v).step (D.R v-j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)
/-- 把D.sections化为下确界 -/
private theorem step68 (e:ℕ) :
    D.sections e = ⨅ v, DetSucc.exMvIdeal (D.g v) (fun j:ℕ => (D.z v).step (D.R v-j)) e := rfl
/-- 推出2*D.sumR=∑v,2*D.R v -/
private theorem mulEqSum14:2*D.sumR = ∑ v, 2*D.R v := Finset.mul_sum _ _ _
/-- 把D.sections化为下确界 -/
theorem comapSm11 (e:ℕ):D.sections e = ⨅ v, (mulEqPr (D.z v) (D.R v)).comap (mat66 (D.g v) (2*D.R v) e) :=
  iInf_congr fun v => DetSucc.comapSm28 (D.det v) (D.monotoneGtStep v) (q := 2*D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e
/-- 核验二元型滤过中的sections -/
theorem fam28:GradedFam.FamIsSaturated D.sections := fun α β e => le_iInf fun v =>
  (SMS.Sub.monoE _ (iInf_le _ v)).trans (DetSucc.hMatE (D.det v) (D.monotoneGtStep v) α β e)
/-- 把逆像化为D.sections -/
theorem comapSmId5 {α β:K} (h:D.saMvP (β, -α)) (e:ℕ):(D.sections (e+1)).comap (linMat α β e) = D.sections e := by
  rw [step68, step68, FMS.comapInf]
  exact iInf_congr fun v => DetSucc.comapSm23 (D.det v) (D.monotoneGtStep v)
    (by simpa [degNeEval, sub_eq_add_neg] using h.2 v) e
/-- 分类，把逆像化为D.sections -/
private theorem comapSm72 {p:K × K} (hp:D.saMvP p) (e:ℕ) :
    (D.sections (e+1)).comap (linMat p.2 (-p.1) e) = D.sections e := by
  have h := D.comapSmId5 (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg:linMat p.2 (-p.1) e = (-1:K) • linMat (-p.2) p.1 e := by
    ext i j
    simp only [linMat, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, SMS.Sub.comapSm6 isUnit_one.neg, h]
/-- 推出D.vanPoly.natDegree≤2*D.sumR -/
private theorem natLeMul2:D.vanPoly.natDegree ≤ 2*D.sumR := by
  rw [mulEqSum14]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValNat.natLeN _ _ _)
/-- 二元型滤过中逆像为底元 -/
private theorem smsSub21 (e:ℕ):SMS.Sub.comap (M := M.toSMS) (polyMat D.vanPoly e (e+2*D.sumR)) ⊥ = ⊥ :=
  smsSub5 (ComapEqTrunc.prodNeZero _ D.det) e _ D.natLeMul2
/-- 改写合并映射与逆像的条件 -/
private theorem smsSub23 (e:ℕ) :
    SMS.Sub.map (M := M.toSMS) (ComapEqTrunc.mat389 D.g (fun v => 2*D.R v) (e+2*D.sumR)) ⊤ = ⊤ ∧
      SMS.Sub.comap (M := M.toSMS) (ComapEqTrunc.mat389 D.g (fun v => 2*D.R v) (e+2*D.sumR)) ⊥ =
        SMS.Sub.map (polyMat D.vanPoly e (e+2*D.sumR)) ⊤ := by
  rw [mulEqSum14]
  exact mat160 D.g D.det D.pairwise_point_ne (fun v => 2*D.R v) e
/-- 把D.sections化为逆像 -/
private theorem lam21 (e:ℕ):D.sections e = (ComapEqTrunc.sub132 (fun v => 2*D.R v) fun v =>
    mulEqPr (D.z v) (D.R v)).comap (ComapEqTrunc.mat389 D.g (fun v => 2*D.R v) e) := by
  rw [ComapEqTrunc.comapSm36, comapSm11]
/-- 用D.sections控制映射 -/
theorem smsSub25 (e:ℕ) :
    SMS.Sub.map (M := M.toSMS) (polyMat D.vanPoly e (e+2*D.sumR)) ⊤ ≤ D.sections (e+2*D.sumR) := by
  rw [← (D.smsSub23 e).2, lam21]
  exact SMS.Sub.monotoneSetoid _ bot_le
/-- 二元型滤过中逆像为顶元 -/
private theorem comapEqTop3 (e:ℕ):(D.sections (e+2*D.sumR)).comap (polyMat D.vanPoly e (e+2*D.sumR)) = ⊤ :=
  top_unique (SMS.Sub.comapSmIff.1 (D.smsSub25 e))
/-- 改写得A.map (monomialRow p 0)=⊥ -/
private theorem depEqConstCoeff (p:K × K) (A:M.Sub (Fin 0)):A.map (monomialRow p 0) = ⊥ := by
  rw [SMS.Sub.sId2 A ⊥, SMS.Sub.subEqBot2]
/-- 将rank值化为D.matZMod e -/
theorem matMod5 {p:K × K} (hp:D.saMvP p) (e:ℕ) :
    FMS.rank (M := M) ((D.sections e).map (monomialRow p e)) = D.matZMod e := by
  rcases e with _ | e
  · rw [depEqConstCoeff, FMS.rank_bot, matZMod, sub_self]
  · rw [matZMod, ValSucc.comapSmEq hp.1 (D.sections (e+1)), D.comapSm72 hp, Nat.add_sub_cancel, add_sub_cancel_right]
/-- 二元型滤过中函数单调 -/
theorem monotoneGt2 {p:K × K} (hp:p ≠ 0):Monotone fun e => (D.sections e).map (monomialRow p e) :=
  ValSucc.depFinsupp2 D.fam28 hp
/-- 逐项，将FMS.rank化为和 -/
private theorem addEqSum23 (e:ℕ) :
    FMS.rank (D.sections (e+2*D.sumR)) = e*M.mass + ∑ v, ((D.z v).mom1+D.R v*M.mass) := by
  obtain ⟨gEqInl, ker⟩ := D.smsSub23 e
  rw [ComapEqTrunc.comapInfCommEq (D.smsSub21 e) ker, comapEqTop3, lam21, SMS.Sub.comapEqSub, gEqInl,
    top_inf_eq, ComapEqTrunc.sum140, FMS.rankmass, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).addEqRange, mulEqPr, sum7, Finset.sum_range]
/-- 整数运算得D.matZMod e=M.mass -/
private theorem matMod40 {e:ℕ} (he:2*D.sumR < e):D.matZMod e = M.mass := by
  obtain ⟨d, rfl⟩: ∃ d, e = d+1+2*D.sumR := ⟨e-1-2*D.sumR, by omega⟩
  rw [matZMod, show d+1+2*D.sumR-1 = d+2*D.sumR by omega, addEqSum23, addEqSum23]
  push_cast
  ring
/-- 二元型滤过中映射为顶元 -/
theorem top12 {p:K × K} (hp:D.saMvP p) {e:ℕ} (he:2*D.sumR < e):(D.sections e).map (monomialRow p e) = ⊤ :=
  ComapEqTrunc.aEqB9 le_top ((D.matMod5 hp e).trans (D.matMod40 he)).ge
/-- 将FMS.rank化为和 -/
theorem addEqSum2 (e:ℕ) :
    FMS.rank (D.sections (e+2*D.sumR)) = e*M.mass + ∑ v, ((D.z v).mom1+D.R v*M.mass) := D.addEqSum23 e
/-- 整数运算证D.sectionAt反单调 -/
private theorem antitoneComapNe:Antitone D.sectionAt := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)
/-- 化简证s换成a不改变sectionAt -/
private theorem iocEqComapNe (a:ℝ): ∃ ε > 0, ∀ s ∈ Set.Ioc (a-ε) a, D.sectionAt s = D.sectionAt a := by
  refine ⟨a-(⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [sectionAt, sectionAt, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]
/-- 推出2*D.sumR<D.sectionAt (-D.sumR) -/
private theorem mulLtComapNe:2*D.sumR < D.sectionAt (-D.sumR) := by
  rw [sectionAt, Int.ceil_neg, Int.floor_natCast]
  omega
/-- 改写得D.sectionAt (D.sumR+1)=0 -/
private theorem comapNeEqZero3:D.sectionAt (D.sumR+1) = 0 := by
  rw [sectionAt, Int.ceil_add_one, Int.ceil_natCast]
  omega
/-- 构造IsL2Fil所需见证 -/
theorem stepGt2 (p:K × K) (hp:D.saMvP p):IsL2Fil fun a => (D.sections (D.sectionAt a)).map (monomialRow p _) := by
  refine IsL2Fil.lowInt (fun a b h => D.monotoneGt2 hp.1 (D.antitoneComapNe h)) (fun a => ?_)
    ⟨_, D.top12 hp D.mulLtComapNe⟩ ⟨D.sumR+1, by rw [comapNeEqZero3, depEqConstCoeff]⟩
  obtain ⟨ε, hε, h⟩ := D.iocEqComapNe a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
/-- 按条件分段定义rHBd -/
def rHBd (p:K × K):M.F := if hp:D.saMvP p then (D.stepGt2 p hp).toL2F else 0
/-- 把阶梯值化为映射 -/
theorem stepEqComapNe {p:K × K} (hp:D.saMvP p) (a:ℝ):(D.rHBd p).step a = (D.sections (D.sectionAt a)).map (monomialRow p _) := by
  simp [rHBd, hp]
/-- 核验二元型滤过中的e -/
theorem aFamEq (e:ℕ):D.generatedSections e e = D.sections e := DetSucc.aE22 _
/-- D.sections的下界 -/
theorem famLe {e e':ℕ} (h:e ≤ e'):D.generatedSections e e' ≤ D.sections e' := DetSucc.atomPowLe D.fam28 h
/-- 核验二元型滤过中的e -/
private theorem mat837 {p:K × K} (hp:p ≠ 0) {e e':ℕ} (h:e ≤ e') :
    (D.generatedSections e e').map (monomialRow p e') = (D.sections e).map (monomialRow p e) := DetSucc.exEqLeLeAntisymmEq hp h
/-- 核验二元型滤过中的e -/
private theorem eLeLe {e e' E:ℕ} (h:e ≤ e') (h':e' ≤ E):D.generatedSections e E ≤ D.generatedSections e' E :=
  (DetSucc.eBd4 h h').trans (DetSucc.iSupMonoLe (D.famLe h) E)
variable [Infinite K]
/-- 选取p满足D.saMvP -/
private theorem evalNeZero10 {α β:K} (h:(α, β) ≠ 0): ∃ p, D.saMvP p ∧ α*p.1+β*p.2 ≠ 0 := by
  have:Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes: ∀ᶠ s:OnePoint K in cofinite, ∀ v, D.degNeEval v (homCoords s) ≠ 0 :=
    eventually_all.2 fun v => ValSucc.addNeZero2 fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (ValSucc.addNeZero2 h)).exists
  exact ⟨homCoords s, ⟨valNeZero4 s, hs⟩, hl⟩
/-- 化简得∃p,D.saMvP p -/
private theorem exImp2: ∃ p, D.saMvP p := (D.evalNeZero10 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1
/-- 双向比较，把交化为映射 -/
theorem add271 {α β:K} (h:(α, β) ≠ 0) {e e':ℕ} (he:e ≤ e') :
    D.generatedSections e (e'+1) ⊓ (D.sections e').map (linMat α β e') = (D.generatedSections e e').map (linMat α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (SMS.Sub.monoE _ (D.famLe he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.evalNeZero10 h
    refine DetSucc.addBd175 (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.fam28
      ⟨ValNat.natLeOne2 _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (SMS.Sub.comap · _) (mat30 p.2 (-p.1) d).symm).trans (D.comapSm72 hp d)
  · rw [mat30]
    exact DetSucc.eBd3 he (by have := ComapEqTrunc.natLeOne α β; omega)
/-- 由同余性证明comapSm58 -/
private theorem comapSm58 {α β:K} (h:(α, β) ≠ 0) {e e':ℕ} (he:e ≤ e') :
    (D.generatedSections e (e'+1)).comap (linMat α β e') ⊓ D.sections e' = D.generatedSections e e' := by
  have := congrArg (SMS.Sub.comap (linMat α β e')) (D.add271 h he)
  rwa [SMS.Sub.comapSmId3, SMS.Sub.algEqI, SMS.Sub.algEqI, ValSucc.comapEqBot3 h, sup_bot_eq, sup_bot_eq] at this
/-- 由comapSm58推得comapSm52 -/
private theorem comapSm52 {p:K × K} (hp:D.saMvP p) {e e':ℕ} (he:e ≤ e') :
    (D.generatedSections e (e'+1)).comap (linMat p.2 (-p.1) e') = D.generatedSections e e' := by
  rw [← D.comapSm58 (ValSucc.valNeZero37 hp.1) he, left_eq_inf, ← D.comapSm72 hp]
  exact SMS.Sub.monotoneSetoid _ (D.famLe (he.trans e'.le_succ))
/-- 对j归纳，将FMS.rank化为和 -/
theorem addEqMod (e j:ℕ):FMS.rank (D.generatedSections e (e+j)) = FMS.rank (D.sections e)+j*D.matZMod e := by
  obtain ⟨p, hp⟩ := D.exImp2
  induction j with
  | zero => simpa using congrArg FMS.rank (D.aFamEq e)
  | succ j ih =>
    rw [← add_assoc, ValSucc.comapSmEq hp.1 (D.generatedSections e (e+j+1)), D.comapSm52 hp (Nat.le_add_right e j), ih,
      D.mat837 hp.1 (by omega), D.matMod5 hp]
    push_cast
    ring
/-- 由addEqMod推得famLeLeEqEq -/
private theorem famLeLeEqEq {e e':ℕ} (he:2*D.sumR < e) (h:e ≤ e'):D.generatedSections e e' = D.sections e' := by
  refine ComapEqTrunc.aEqB9 (D.famLe h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [addEqMod, D.matMod40 he]
  obtain ⟨d, rfl⟩: ∃ d, e = d+2*D.sumR := ⟨e-2*D.sumR, by omega⟩
  rw [add_right_comm, addEqSum2, addEqSum2]
  push_cast
  ring
omit [Infinite K] in
/-- 用e'+2*D.sumR控制最小值 -/
private theorem minLeAdd3 (e:ℕ) {e':ℕ} (h:e' ≠ 0):min e (2*D.sumR+1) ≤ e'+2*D.sumR := by omega
/-- 推出(D.saturatedFam e).IsSaturated -/
theorem isSaturated3 (e:ℕ):(D.saturatedFam e).IsSaturated := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | heAux
  · exact SMS.Sub.sId2 _ _
  have deg := D.natLeMul2
  have lin := ComapEqTrunc.natLeOne α β
  have comm:polyMat D.vanPoly (e'+1) (e'+2*D.sumR+1)*linMat α β e' =
      linMat α β (e'+2*D.sumR)*polyMat D.vanPoly e' (e'+2*D.sumR) := by
    rw [mat30, mat30, ComapEqTrunc.eId2 _ (by omega), ComapEqTrunc.eId2 _ (by omega),
      mul_comm D.vanPoly]
  rw [saturatedFam, saturatedFam, add_right_comm e' 1, SMS.Sub.comapEqV, comm, ← SMS.Sub.comapEqV,
    ← D.comapSm58 h (D.minLeAdd3 e heAux), SMS.Sub.comapSmId3, comapEqTop3, inf_top_eq]
omit [Infinite K] in
/-- 分情形证D.saturatedFam单调 -/
theorem monotone18:Monotone D.saturatedFam := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | heAux
  · exact (SMS.Sub.sId2 _ _).le
  · exact SMS.Sub.monotoneSetoid _ (D.eLeLe (min_le_min_right _ h) (D.minLeAdd3 e₂ heAux))
omit [Infinite K] in
/-- 改写得D.saturatedFam 0 e'=⊥ -/
theorem bot3 (e':ℕ):D.saturatedFam 0 e' = ⊥ := by
  have bot:D.generatedSections 0 (e'+2*D.sumR) = ⊥ :=
    (congrArg (DetSucc.isUnitGtElim · _) (SMS.Sub.sId2 (D.sections 0) ⊥)).trans (DetSucc.subEqBot17 _ _)
  rw [saturatedFam, Nat.zero_min, bot, smsSub21]
/-- 分情形得D.saturatedFam e e'=⊤ -/
theorem top5 {e:ℕ} (he:2*D.sumR < e) (e':ℕ):D.saturatedFam e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | heAux
  · exact SMS.Sub.sId2 _ _
  · rw [saturatedFam, D.famLeLeEqEq (by omega) (D.minLeAdd3 e heAux), comapEqTop3]
/-- 改写估计D.saturatedFam的下界 -/
theorem ltGeLeTopLe {e e':ℕ} (h:e ≤ e'):D.generatedSections e e' ≤ D.saturatedFam e e' := by
  rcases lt_or_ge (2*D.sumR) e with he | he
  · exact le_top.trans_eq (D.top5 he e').symm
  · rw [saturatedFam, min_eq_left (he.trans (Nat.le_succ _))]
    exact SMS.Sub.comapSmIff.1 (DetSucc.eBd3 h (by have := D.natLeMul2; omega))
/-- 用D.saturatedFam控制D.sections -/
theorem leMonotoneLe {e e':ℕ} (h:e' ≤ e):D.sections e' ≤ D.saturatedFam e e' :=
  (D.aFamEq e').ge.trans ((D.ltGeLeTopLe le_rfl).trans (D.monotone18 h e'))
omit [Infinite K] in
/-- 对s归纳证ValNat.val非零 -/
private theorem mulNeZero9 {p:K × K} (hp:D.saMvP p):ValNat.val p (2*D.sumR) D.vanPoly ≠ 0 := by
  have prod: ∀ s:Finset (Fin k), ValNat.val p (∑ v ∈ s, 2*D.R v) (∏ v ∈ s, rowPoly (D.g v) 0^(2*D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ValNat.range11]
    | insert v s hvAux ih =>
      rw [Finset.sum_insert hvAux, Finset.prod_insert hvAux, ValNat.algMap2 p (ValNat.natLeN _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValNat.natLeN _ _ _)),
        ValNat.matMatEqPow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [mulEqSum14]
  exact prod _
omit [Infinite K] in
/-- 分情形估计映射的上界 -/
private theorem eqNeHeLe {p:K × K} (hp:D.saMvP p) (e e':ℕ) :
    (D.saturatedFam e e').map (monomialRow p e') ≤ (D.sections e).map (monomialRow p e) := by
  rcases eq_or_ne e' 0 with rfl | heAux
  · exact (depEqConstCoeff p _).trans_le bot_le
  rw [← SMS.Sub.smulSmulEq (D.mulNeZero9 hp).isUnit, ← DetSucc.mulEqEval2 p D.natLeMul2 rfl,
    ← SMS.Sub.hIdL]
  refine (SMS.Sub.monoE _ (SMS.Sub.comapLeB _ _)).trans ?_
  rw [D.mat837 hp.1 (D.minLeAdd3 e heAux)]
  exact D.monotoneGt2 hp.1 (min_le_left _ _)
/-- 双向比较核对map条件 -/
private theorem antisymmSubmSysEq {p:K × K} (hp:D.saMvP p) (e:ℕ) :
    (D.saturatedFam e e).map (monomialRow p e) = (D.sections e).map (monomialRow p e) :=
  (D.eqNeHeLe hp e e).antisymm (SMS.Sub.monoE _ (D.leMonotoneLe le_rfl))
/-- 组合SatF数据得到saturatedHull -/
def saturatedHull (e:ℕ):SatF M := ⟨D.saturatedFam e, D.isSaturated3 e⟩
/-- 双向比较，把fiber化为映射 -/
private theorem isSaturated6 (e:ℕ) {p:K × K} (hp:D.saMvP p):(D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  le_antisymm (iSup_le (D.eqNeHeLe hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.antisymmSubmSysEq hp e).ge)
/-- 把秩化为D.matZMod e -/
theorem isSaturatedEqMod (e:ℕ):(D.saturatedHull e).rank = D.matZMod e := by
  obtain ⟨p, hp⟩ := D.exImp2
  rw [← SatF.tendstoUniqueEq _ hp.1, D.isSaturated6 e hp, D.matMod5 hp]
/-- 化简得(D.saturatedHull e).HasDeg -/
theorem isSaturated_2 (e:ℕ):(D.saturatedHull e).HasDeg := by
  refine ⟨e*D.matZMod e-FMS.rank (D.sections e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.saturatedHull e).monotoneGtMul (Nat.le_add_left j e)).trans ?_
  have low:FMS.rank (D.generatedSections e (e+j)) ≤ FMS.rank ((D.saturatedHull e).b (e+j)) :=
    FMS.powSucc (D.ltGeLeTopLe (Nat.le_add_right e j))
  rw [addEqMod] at low
  simp only [isSaturatedEqMod, Nat.cast_add]
  linarith
/-- 分情形，把fiber化为映射 -/
theorem isSaturatedE (e:ℕ) {p:K × K} (hp:p ≠ 0):(D.saturatedHull e).fiber p = (D.saturatedFam e e).map (monomialRow p e) := by
  refine (ComapEqTrunc.aEqB9 (le_iSup (α := M.Sub Unit) (fun e' => ((D.saturatedHull e).b e').map (monomialRow p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exImp2
  rw [show (⨆ e', _) = (D.saturatedHull e).fiber p from rfl, SatF.tendstoUniqueEq _ hp, isSaturatedEqMod, ← D.matMod5 hp', ← D.antisymmSubmSysEq hp']
  rcases e with _ | e
  · rw [depEqConstCoeff, depEqConstCoeff]
  · exact ((D.saturatedHull _).satRight hp'.1 e).trans ((D.saturatedHull _).satRight hp e).symm
/-- 把fiber化为映射 -/
theorem isSaturated2 (e:ℕ) {p:K × K} (hp:D.saMvP p):(D.saturatedHull e).fiber p = (D.sections e).map (monomialRow p e) :=
  D.isSaturated6 e hp
/-- 由pow_succ'推得comapSm75 -/
private theorem comapSm75 {g:Matrix (Fin 2) (Fin 2) K} (hoff:D.saMvP (oneMat g)) {e e':ℕ} (he:e ≤ e')
    (q:ℕ):(D.generatedSections e (e'+q)).comap (polyMat (rowPoly g 0^q) e' (e'+q)) = D.generatedSections e e' := by
  induction q with
  | zero => exact (congrArg (SMS.Sub.comap · _) (ComapEqTrunc.one11 e')).trans (SMS.Sub.comapIffVal4 _)
  | succ q ih =>
    have step := D.comapSm52 hoff (he.trans (Nat.le_add_right e' q))
    rw [oneMat, neg_neg, mat30] at step
    rw [pow_succ', ← ComapEqTrunc.eId2 _ (e' := e'+q) (by have := ValNat.natLeN g 0 q; omega),
      ← SMS.Sub.comapEqV, ← ih]
    exact congrArg _ step
/-- 把映射化为suppIdeal -/
theorem addEqIsSaturated {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hoff:D.saMvP (oneMat g)) (e q j:ℕ) (hj:q ≤ j) :
    (D.generatedSections e (e+j)).map (mat66 g q _) = (D.saturatedHull e).suppIdeal g q := by
  refine ComapEqTrunc.aEqB9 ?_ (le_of_eq ?_)
  · refine (SMS.Sub.monoE _ (D.ltGeLeTopLe (Nat.le_add_right e j))).trans ?_
    rw [ComapEqTrunc.comapSm19 hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.saturatedHull e).b n).comap (symMat g n)).map (trunc K q n)) (e+j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := ComapEqTrunc.comapInfCommEq (smsSub5 (pow_ne_zero q (ValNat.matMatNeZero hg)) (e+i) q
      (ValNat.natLeN g 0 q)) (DetSucc.comapEqSub4 hg q (e+i)) (D.generatedSections e (e+i+q))
    rw [D.comapSm75 hoff (Nat.le_add_right e i), add_assoc, addEqMod, addEqMod, Nat.cast_add] at count
    rw [SatF.mul17 _ hg, isSaturatedEqMod]
    linarith
/-- 分情形得D.saturatedHull e≤𝔟 -/
theorem isSaturatedBd {e:ℕ} {𝔟:SatF M} (h:D.sections e ≤ 𝔟.b e):D.saturatedHull e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exImp2
  have below: ∀ d ≤ e, D.sections d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.comapSm72 hp, ← 𝔟.sat _ _ d (ValSucc.valNeZero37 hp.1)]
    exact SMS.Sub.monotoneSetoid _ ih) h hd
  refine SatF.iffIffConst.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | heAux
  · exact (SMS.Sub.sId2 _ _).le
  rw [← (ComapEqTrunc.satEqZero 𝔟 (fun v => 2*D.R v) D.det).comap_eq e' (e'+2*D.sumR) (by rw [mulEqSum14])]
  exact SMS.Sub.monotoneSetoid _ ((DetSucc.iSupMonoLe (below _ (min_le_left _ _)) _).trans
    (DetSucc.atomPowLe 𝔟.sat.mul (D.minLeAdd3 e heAux)))
omit [Infinite K] in
/-- 构造SMS.GeneratedBy所需见证 -/
theorem submSys2 {𝒰:Set (M.Sub Unit)} (h: ∀ v a, SMS.GeneratedBy 𝒰 Unit ((D.z v).step a)) (e e':ℕ) :
    SMS.GeneratedBy 𝒰 (Fin e') (D.saturatedFam e e') ∧ SMS.GeneratedBy 𝒰 (Fin e') (D.sections e') := by
  have word: ∀ n, SMS.GeneratedBy 𝒰 (Fin n) (D.sections n) := fun n =>
    DetSucc.smsSub fun v => (DetSucc.smsSub fun j => (h v _).comap _).map _
  exact ⟨(DetSucc.smsSub12 fun i => (word _).map _).comap _, word e'⟩
/-- 用外延性核对range条件 -/
theorem rangeGtIsSaturated:(Set.range fun a => D.saturatedHull (D.sectionAt a)).Finite := by
  refine ((Set.finite_Iic (2*D.sumR+1)).image D.saturatedHull).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.sectionAt a) (2*D.sumR+1), Set.mem_Iic.2 (min_le_right _ _), SatF.ext (funext fun e' => ?_)⟩
  simp only [saturatedHull, saturatedFam]
  rw [min_assoc, min_self]
/-- 二元型滤过中函数反单调 -/
theorem antitoneGtIsSaturated:Antitone fun a => D.saturatedHull (D.sectionAt a) := fun _ _ h => D.monotone18 (D.antitoneComapNe h)
/-- 比较saturatedHull第1个输入 -/
theorem iocEqIsSaturated (a:ℝ): ∃ ε > 0, ∀ s ∈ Set.Ioc (a-ε) a, D.saturatedHull (D.sectionAt s) = D.saturatedHull (D.sectionAt a) :=
  (D.iocEqComapNe a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
/-- 选取a实现D.saturatedHull等式 -/
theorem isSaturatedEqConst4: ∃ a, D.saturatedHull (D.sectionAt a) = SatF.const ⊤ :=
  ⟨-D.sumR, SatF.ext (funext fun e => (D.top5 D.mulLtComapNe e).trans (SatF.constEqTop e).symm)⟩
/-- 选取a实现D.saturatedHull等式 -/
theorem isSaturatedEqConst3: ∃ a, D.saturatedHull (D.sectionAt a) = SatF.const ⊥ :=
  ⟨D.sumR+1, SatF.ext (funext fun e => (D.comapNeEqZero3 ▸ D.bot3 e).trans (SatF.constEqBot2 e).symm)⟩
/-- 定义saturatedFil -/
def saturatedFil:SaturatedFil M :=
  ⟨fun a => D.saturatedHull (D.sectionAt a), D.rangeGtIsSaturated, fun _ => D.isSaturated_2 _, D.antitoneGtIsSaturated, D.iocEqIsSaturated, D.isSaturatedEqConst4, D.isSaturatedEqConst3⟩
/-- 取h为D.saturatedFil -/
abbrev h (D:Data M k) (_hOne23:M.mass = 1):SaturatedFil M := D.saturatedFil
end Data
end BinFm
end APF
end
end

/- P.M15783 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace SubSatTh
open SMS SMS.Sub
variable {K:Type} [Field K] {M:FMS.{0} K} {k k':ℕ}
/-- 取值为(D.z v).step (D.R v-j) -/
def lab (D:Data M k) (v:Fin k) (j:ℕ):M.Sub Unit := (D.z v).step (D.R v-j)
/-- 二元型滤过中lab D v单调 -/
theorem monotoneLab (D:Data M k) (v:Fin k):Monotone (lab D v) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)
/-- 属于(D.sections e).1的判据 -/
theorem arActIff2 {D:Data M k} {e:ℕ} {x:Fin e → M.W} :
    x ∈ (D.sections e).1 ↔ ∀ v, x ∈ (freeLePow (D.g v) (lab D v) e).1 := FMS.iffInfLeFin
/-- 定义dAux4 -/
def dAux4 (D:Data M k) (R:Fin k → ℕ) (h: ∀ v, IntStep (D.z v) (R v)):Data M k := { D with R := R, int := h }
/-- 由同余性得D'=D -/
theorem dId8 {D D':Data M k} (hg:D'.g = D.g) (hz:D'.z = D.z) (hR:D'.R = D.R):D' = D := by
  cases D
  cases D'
  congr
/-- 选取函数R满足IntStep -/
theorem exMaxInt {N:FMS.{0} K} (D:Data M k) (D':Data N k) :
    ∃ R:Fin k → ℕ, (∀ v, IntStep (D.z v) (R v)) ∧ ∀ v, IntStep (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => (D.int v).mono (le_max_left _ _),
    fun v => (D'.int v).mono (le_max_right _ _)⟩
/-- 逐点，把D'.sections化为映射 -/
theorem add442 {D D':Data M k} (hg:D'.g = D.g) (hz:D'.z = D.z) {v:Fin k} (hvAux:D'.R v = D.R v+1)
    (hw: ∀ w ≠ v, D'.R w = D.R w) (e:ℕ) :
    D'.sections (e+1) = (D.sections e).map (linMat (D.g v 0 0) (D.g v 0 1) e) := by
  have node:freeLePow (D'.g v) (lab D' v) (e+1) =
      (freeLePow (D.g v) (lab D v) e).map (linMat (D.g v 0 0) (D.g v 0 1) e) := by
    rw [hg]
    refine add199 ?_ (fun j => ?_) e
    · simpa [lab, hz, hvAux] using (D.int v).2.2
    · simp [lab, hz, hvAux]
  have other: ∀ w ≠ v, (freeLePow (D'.g w) (lab D' w) (e+1)).comap (linMat (D.g v 0 0) (D.g v 0 1) e) =
      freeLePow (D.g w) (lab D w) e := fun w h => by
    have:lab D' w = lab D w := funext fun j => by rw [lab, lab, hz, hw w h]
    rw [hg, this, comapSm41 (D.det w) (D.pairwise_point_ne h) (monotoneLab D w)]
  refine Sub.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := node.le (arActIff2.1 hx v)
    refine ⟨y, arActIff2.2 fun w => ?_, rfl⟩
    rcases eq_or_ne w v with rfl | h
    exacts [hy, (other w h).le (arActIff2.1 hx w)]
  · rintro ⟨y, hy, rfl⟩
    refine arActIff2.2 fun w => ?_
    rcases eq_or_ne w v with rfl | h
    exacts [node.ge ⟨y, arActIff2.1 hy w, rfl⟩, (other w h).ge (arActIff2.1 hy w)]
variable [Infinite K]
/-- 用D.sections刻画D.saturatedHull -/
theorem iffLeRfl {D:Data M k} {e:ℕ} {𝔟:SatF M}:D.saturatedHull e ≤ 𝔟 ↔ D.sections e ≤ 𝔟.b e :=
  ⟨fun h => (D.leMonotoneLe le_rfl).trans (h e), D.isSaturatedBd⟩
/-- 改写求D'.saturatedHull的值 -/
theorem eqGeIffEq {D:Data M k} {D':Data M k'} {e:ℕ} (h:D'.sections e = D.sections e):D'.saturatedHull e = D.saturatedHull e :=
  eq_of_forall_ge_iff fun 𝔟 => by rw [iffLeRfl, iffLeRfl, h]
/-- 化简证核对阶梯值与step相等 -/
private theorem step63 {D D':Data M k} (hg:D'.g = D.g) (hz:D'.z = D.z) {v:Fin k}
    (hvAux:D'.R v = D.R v+1) (hw: ∀ w ≠ v, D'.R w = D.R w) (hR:D'.sumR = D.sumR+1) (a:ℝ) :
    D'.saturatedFil.step a = D.saturatedFil.step a := by
  have row:(D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
    rw [Matrix.det_fin_two, (Prod.mk_eq_zero.1 h).1, (Prod.mk_eq_zero.1 h).2, zero_mul, zero_mul, sub_zero])
  change D'.saturatedHull (D'.sectionAt a) = D.saturatedHull (D.sectionAt a)
  obtain h | ⟨h, h'⟩:D'.sectionAt a = D.sectionAt a+1 ∨ D'.sectionAt a = 0 ∧ D.sectionAt a = 0 := by
    simp only [Data.sectionAt, hR]
    omega
  · refine eq_of_forall_ge_iff fun 𝔟 => ?_
    rw [h, iffLeRfl, iffLeRfl, add442 hg hz hvAux hw, comapSmIff, 𝔟.sat _ _ _ row]
  · rw [h, h']
    exact eqGeIffEq (Sub.sId2 _ _)
/-- 归纳证核对阶梯值与step相等 -/
private theorem step73 {D':Data M k} (a:ℝ) (n:ℕ): ∀ D:Data M k, D'.g = D.g → D'.z = D.z →
    D.R ≤ D'.R → D'.sumR = D.sumR+n → D'.saturatedFil.step a = D.saturatedFil.step a := by
  induction n with
  | zero =>
    intro D hg hz le hR
    have eq:D'.R = D.R := funext fun v =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun w _ => le w).1 (Eq.symm hR) v (Finset.mem_univ v)).symm
    rw [dId8 hg hz eq]
  | succ n ih =>
    intro D hg hz le hR
    obtain ⟨v, -, hvAux⟩ := Finset.exists_lt_of_sum_lt (show ∑ v, D.R v < ∑ v, D'.R v from
      (Nat.lt_add_of_pos_right n.succ_pos).trans_eq hR.symm)
    have up:D.R ≤ D.R+Pi.single v 1 := le_self_add
    let D₁ := dAux4 D _ fun w => (D.int w).mono (up w)
    have sum:D₁.sumR = D.sumR+1 := by simp [D₁, dAux4, Data.sumR, Finset.sum_add_distrib]
    refine (ih D₁ hg hz (fun w => ?_) (by omega)).trans (step63 (D := D) (D' := D₁) rfl rfl (v := v)
      (by simp [D₁, dAux4]) (fun w h => by simp [D₁, dAux4, h]) sum a)
    rcases eq_or_ne w v with rfl | h
    · simpa [D₁, dAux4] using hvAux
    · simpa [D₁, dAux4, h] using le w
/-- 把saturatedFil化为阶梯值 -/
theorem dEqStep (D:Data M k) (R:Fin k → ℕ) (h: ∀ v, IntStep (D.z v) (R v)) (a:ℝ) :
    (dAux4 D R h).saturatedFil.step a = D.saturatedFil.step a := by
  have up: ∀ {D D':Data M k}, D'.g = D.g → D'.z = D.z → D.R ≤ D'.R → D'.saturatedFil.step a = D.saturatedFil.step a :=
    fun hg hz le => step73 a _ _ hg hz le (Nat.add_sub_cancel' (Finset.sum_le_sum fun v _ => le v)).symm
  have int: ∀ v, IntStep (D.z v) ((D.R ⊔ R) v) := fun v => (D.int v).mono le_sup_left
  exact (up (D' := dAux4 D _ int) (D := dAux4 D R h) rfl rfl le_sup_right).symm.trans (up rfl rfl le_sup_left)
/-- 核对saturatedFil与fiber相等 -/
theorem dId2 (D:Data M k) (R:Fin k → ℕ) (h: ∀ v, IntStep (D.z v) (R v)) (p:K × K) :
    (dAux4 D R h).saturatedFil.fiber p = D.saturatedFil.fiber p :=
  L2F.ext (funext fun a => congrArg (SatF.fiber · p) (dEqStep D R h a))
end SubSatTh
end BinFm
end APF
end
end

/- P.M18764 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace SubSatTh
open SMS SMS.Sub
variable {K:Type} [Field K] {M N:FMS.{0} K} {k k':ℕ}
/-- 逐点得D'.sections n=D.sections n -/
theorem nodeLabEq {D:Data M k} {D':Data M k'} {e:Fin k ↪ Fin k'} {q:Fin k → ℤ}
    (hg: ∀ v, ∃ c:K, D'.g (e v) 0 = c • D.g v 0) (hz: ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0: ∀ w ∉ Set.range e, D'.z w = 0) (hR: ∀ v, (D'.R (e v):ℤ) = D.R v+q v)
    (hR0Aux: ∀ w ∉ Set.range e, D'.R w = 0) (n:ℕ):D'.sections n = D.sections n := by
  have node: ∀ v, freeLePow (D'.g (e v)) (lab D' (e v)) n = freeLePow (D.g v) (lab D v) n := fun v => by
    obtain ⟨c, hc⟩ := hg v
    have cast:(D'.R (e v):ℝ) = D.R v+q v := by exact_mod_cast hR v
    have steps:lab D' (e v) = lab D v := funext fun j => by
      rw [lab, lab, hz, L2F.natAbsEqStep, cast, sub_right_comm, add_sub_cancel_right]
    rw [steps, hgMatEq2 (D.det v) (D'.det _) hc (monotoneLab D v)]
  have free: ∀ w ∉ Set.range e, freeLePow (D'.g w) (lab D' w) n = ⊤ := fun w hw =>
    top24 (D'.det w) (fun j => by rw [lab, h0 w hw, hR0Aux w hw]; exact L2F.constEqTop2 (by simp)) n
  refine le_antisymm (le_iInf fun v => iInf_le_of_le (e v) (node v).le) (le_iInf fun w => ?_)
  by_cases hw:w ∈ Set.range e
  · obtain ⟨v, rfl⟩ := hw
    exact iInf_le_of_le v (node v).ge
  · exact le_top.trans (free w hw).ge
/-- 把D'.sections化为映射 -/
theorem mat813 {D D':Data M k} (γ:GL (Fin 2) K) (hg: ∀ v, D'.g v = D.g v*γ) (hz:D'.z = D.z)
    (hR:D'.R = D.R) (n:ℕ):D'.sections n = (D.sections n).map (symMat (γ:Matrix (Fin 2) (Fin 2) K) n) := by
  rw [ValSucc.matEqSm2, Data.sections, Data.sections, FMS.comapInf]
  refine iInf_congr fun v => ?_
  rw [← ValSucc.matEqSm2, Sub.hIdL, hg, hz, hR, matE16]
/-- 改写求D'.saturatedFam的值 -/
theorem app35 {φ:M.toSMS.Hom N.toSMS} (hφ:FMS.SubAppH φ) {D:Data M k} {D':Data N k} (hg:D'.g = D.g)
    (hz: ∀ v a, (D'.z v).step a = φ.app Unit ((D.z v).step a)) (hR:D'.R = D.R) (e e':ℕ) :
    D'.saturatedFam e e' = φ.app _ (D.saturatedFam e e') := by
  have gam: ∀ n, D'.sections n = φ.app _ (D.sections n) := fun n => by
    rw [Data.sections, Data.sections, hφ.app17]
    refine iInf_congr fun v => ?_
    rw [φ.app_map, hg, hR, piSp, piSp, hφ.app17]
    exact congrArg _ (iInf_congr fun j => by rw [hz]; exact (φ.app_comap _ _).symm)
  have hApp5: ∀ n n', D'.generatedSections n n' = φ.app _ (D.generatedSections n n') := fun n n' => by
    rw [Data.generatedSections, Data.generatedSections, hφ.appE7]
    exact iSup_congr fun i => by rw [φ.app_map, gam]
  have range:D'.sumR = D.sumR := by rw [Data.sumR, hR, Data.sumR]
  have dEqMul:D'.vanPoly = D.vanPoly := by rw [Data.vanPoly, hg, hR, Data.vanPoly]
  rw [Data.saturatedFam, Data.saturatedFam, φ.app_comap, ← hApp5, range, dEqMul]
/-- 用D'.sections n控制sub3 -/
theorem labLe {f:M.toSMS.saEnd} {D D':Data M k} (hg:D'.g = D.g) (hR:D'.R = D.R)
    (hz: ∀ v a, ((D.z v).step a).sub3 f ≤ (D'.z v).step a) (n:ℕ):(D.sections n).sub3 f ≤ D'.sections n := by
  refine iffSub2.2 fun x hx => arActIff2.2 fun v => ?_
  obtain ⟨y, hy, rfl⟩ := arActIff2.1 hx v
  refine ⟨fun j => f.1 (y j), (iffEquiv _ _).2 fun j => ?_, by rw [hg, arAct32]⟩
  rw [lab, hR]
  exact hz v _ ⟨_, (iffEquiv _ _).1 hy j, rfl⟩
/-- 组合SatF数据得到subSat -/
def subSat (f:M.toSMS.saEnd) (𝔟:SatF M):SatF M :=
  ⟨fun e => (𝔟.b e).sub18 f, fun α β e h => Sub.ext fun x => by
    rw [sysActIff, iffIffSub2, iffIffSub2, ← 𝔟.sat α β e h, sysActIff, arAct32]⟩
/-- 用lim3.fiber p控制sub3 -/
theorem iSupLeLe {f:M.toSMS.saEnd} {𝔟 lim3:SatF M} (h: ∀ e, (𝔟.b e).sub3 f ≤ lim3.b e) (p:K × K) :
    (𝔟.fiber p).sub3 f ≤ lim3.fiber p := by
  rw [SatF.fiber, FMS.subE11]
  exact iSup_mono fun e => (subtySubmEq f _ _).trans_le (Sub.monoE _ (h e))
/-- 用逆元刻画𝔟.algMap7 -/
theorem algMapIff31 (γ:GL (Fin 2) K) {𝔟 lim3:SatF M}:𝔟.algMap7 γ ≤ lim3 ↔ 𝔟 ≤ lim3.algMap7 γ⁻¹ :=
  forall_congr' fun e => comapSmIff.trans (by
    change _ ↔ _ ≤ (lim3.b e).map _
    rw [ValSucc.matEqSm2, inv_inv])
variable [Infinite K]
/-- 改写证核对阶梯值与step相等 -/
theorem step39 {D:Data M k} {D':Data M k'} {q:ℤ} (hG: ∀ n, D'.sections n = D.sections n)
    (hR:(D'.sumR:ℤ) = D.sumR+q) (a:ℝ):D'.saturatedFil.step (a+q) = D.saturatedFil.step a := by
  have idx:D'.sectionAt (a+q) = D.sectionAt a := by
    rw [Data.sectionAt, Data.sectionAt, hR, Int.ceil_add_intCast, add_sub_add_right_eq_sub]
  change D'.saturatedHull (D'.sectionAt (a+q)) = D.saturatedHull (D.sectionAt a)
  rw [idx, eqGeIffEq (hG _)]
/-- 将D'.saturatedHull化为algMap7 -/
theorem algMap98 {D D':Data M k} (γ:GL (Fin 2) K) (hg: ∀ v, D'.g v = D.g v*γ) (hz:D'.z = D.z)
    (hR:D'.R = D.R) (e:ℕ):D'.saturatedHull e = (D.saturatedHull e).algMap7 γ := by
  refine eq_of_forall_ge_iff fun 𝔟 => ?_
  rw [algMapIff31, iffLeRfl, iffLeRfl, mat813 γ hg hz hR, comapSmIff]
  change _ ↔ _ ≤ (𝔟.b e).map _
  rw [ValSucc.matEqSm2, inv_inv]
/-- 用D'.saturatedFam控制sub3 -/
theorem lLeSatLe {f:M.toSMS.saEnd} {D D':Data M k} (hg:D'.g = D.g) (hR:D'.R = D.R)
    (hz: ∀ v a, ((D.z v).step a).sub3 f ≤ (D'.z v).step a) (e e':ℕ) :
    (D.saturatedFam e e').sub3 f ≤ D'.saturatedFam e e' :=
  (galConnectionSub f).l_le (D.isSaturatedBd (𝔟 := subSat f (D'.saturatedHull e))
    ((galConnectionSub f).le_u ((labLe hg hR hz e).trans (D'.leMonotoneLe le_rfl))) e')
/-- 用b控制sub3 -/
theorem stepBd27 {f:M.toSMS.saEnd} {D D':Data M k} (hg:D'.g = D.g)
    (hz: ∀ v a, ((D.z v).step a).sub3 f ≤ (D'.z v).step a) (a:ℝ) (e:ℕ) :
    ((D.saturatedFil.step a).b e).sub3 f ≤ (D'.saturatedFil.step a).b e := by
  obtain ⟨R, h, h'⟩ := exMaxInt D D'
  rw [← dEqStep D R h, ← dEqStep D' R h']
  exact lLeSatLe (D := dAux4 D R h) (D' := dAux4 D' R h') hg rfl hz _ e
end SubSatTh
end BinFm
end APF
end
end

/- P.M88110 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace AntiSucc
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (D:Data M k)
/-- 改写得D.sectionAt (D.sumR-j)=j+1 -/
theorem comapNeEqAdd (j:ℕ):D.sectionAt (D.sumR-j) = j+1 := by
  rw [Data.sectionAt, Int.ceil_sub_natCast, Int.ceil_natCast]
  omega
/-- 改写得(D.g v 0 0,D.g v 0 1)≠0 -/
theorem valNeZero82 (v:Fin k):(D.g v 0 0, D.g v 0 1) ≠ 0 := fun h => D.det v (by
  rw [Prod.mk_eq_zero] at h
  rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
/-- 逐项比较证和式属于和式 -/
theorem smSum (j:Fin k → ℕ) {w:M.W} (hw: ∀ v, (fun _ => w) ∈ ((D.z v).step (D.R v-j v)).1) :
    sm28.inlE (1 + ∑ v, j v) (∏ v, rowPoly (D.g v) 0^j v) w ∈ (D.sections (1 + ∑ v, j v)).1 := by
  refine FMS.iffInfLeFin.2 fun v => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
  refine sm28.inlMem (D.det v) (fun r => (D.z v).step (D.R v-r))
    (fun r hr => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 hr) _) (hw v)) (sm28.degLtE ?_)
  have h₁ := (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun u (_:u ∈ Finset.univ.erase v) => sm28.natLeN (D.g u) 0 (j u))
  have h₂ := Finset.add_sum_erase _ j (Finset.mem_univ v)
  omega
variable [Infinite K]
/-- 选取p使D.saMvP p -/
theorem evalNeZero10: ∃ p, D.saMvP p := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun v => ValSucc.addNeZero2 (valNeZero82 D v)).exists
  exact ⟨homCoords s, valNeZero4 s, hs⟩
/-- 推出D.saturatedHull 0=SatF.const⊥ -/
theorem isSaturatedEqConst:D.saturatedHull 0 = SatF.const ⊥ := SatF.ext (funext fun e => (D.bot3 e).trans (SatF.constEqBot2 e).symm)
/-- 推出D.saturatedHull e=SatF.const⊤ -/
theorem isSaturatedEqConst2 {e:ℕ} (he:2*D.sumR < e):D.saturatedHull e = SatF.const ⊤ :=
  SatF.ext (funext fun e' => (D.top5 he e').trans (SatF.constEqTop e').symm)
/-- 比较saturatedHull在e和e'处 -/
theorem isSaturatedBd2 {e e':ℕ} (h:e ≤ e'):D.saturatedHull e ≤ D.saturatedHull e' := D.monotone18 h
/-- 用和控制秩 -/
theorem isSaturatedHs (𝔟:SatF M) (e:ℕ):FMS.rank (M := M) (𝔟.b (e+1) ⊓ D.sections (e+1)) ≤
    FMS.rank (M := M) (𝔟.b e ⊓ D.sections e)+(𝔟.degLeN (D.saturatedHull (e+1))).rank := by
  obtain ⟨s, hs⟩ := evalNeZero10 D
  have hs':D.saMvP (-s.1, -s.2) := ⟨fun h => hs.1 (neg_eq_zero.1 h), fun v h => hs.2 v (by
    simp only [Data.degNeEval] at h ⊢
    linear_combination -h)⟩
  rw [ValSucc.comapSmEq hs.1, SMS.Sub.comapSmId3, 𝔟.sat _ _ e (ValSucc.valNeZero37 hs.1), D.comapSmId5 hs', add_comm,
    ← SatF.tendstoUniqueEq _ hs.1]
  refine add_le_add le_rfl (FMS.strictrank.monotone
    (le_iSup_of_le (α := M.Sub Unit) (e+1) (SMS.Sub.monoE _ ?_)))
  exact inf_le_inf_left _ (D.leMonotoneLe le_rfl)
/-- 归纳时用和式控制秩 -/
theorem rangeIsSaturated (𝔟:SatF M) {p:K × K} (hp:p ≠ 0) (e:ℕ):FMS.rank (M := M) (𝔟.b e ⊓ D.sections e) ≤
    ∑ j ∈ Finset.range e, FMS.rank (M := M) (𝔟.fiber p ⊓ (D.saturatedHull (j+1)).fiber p) := by
  induction e with
  | zero => simp [ValSucc.valEqZero77]
  | succ e ih =>
    rw [Finset.sum_range_succ]
    exact (isSaturatedHs D 𝔟 e).trans (add_le_add ih (SatF.leInfInfLeLeftLe2 _ _ hp))
/-- 用和式控制下确界 -/
theorem stepLeIsSaturated (j:Fin k → ℕ) (p:K × K) :
    ⨅ v, (D.z v).step (D.R v-j v) ≤ (D.saturatedHull (1 + ∑ v, j v)).fiber p := by
  intro x hx
  have sat := ComapEqTrunc.FamTrunc.inlMemInr (a := D.saturatedFam (1 + ∑ v, j v)) Finset.univ fun v =>
    (ComapEqTrunc.FamTrunc.degNeEval (D.isSaturated3 _) (valNeZero82 D v)).pow (j v)
  have mem:(fun _ => x ()) ∈ (D.saturatedFam (1 + ∑ v, j v) 1).1 := by
    rw [← sat.comap_eq 1 _ rfl, SMS.Sub.sysActIff]
    convert D.leMonotoneLe le_rfl (smSum D j (w := x ()) (FMS.iffInfLeFin.1 hx)) using 1
    funext r
    simp [arEqSum, polyMat, sm28.inlE, rowPoly]
  refine le_iSup (α := M.Sub Unit) (fun e => ((D.saturatedHull (1 + ∑ v, j v)).b e).map (monomialRow p e)) 1 ⟨_, mem, ?_⟩
  funext u
  simp [arEqSum, monomialRow]
/-- 分类时用和式控制下确界 -/
theorem stepBd30 (a:Fin k → ℝ) (p:K × K): ⨅ v, (D.z v).step (a v) ≤ (D.saturatedFil.fiber p).step (∑ v, a v) := by
  by_cases h: ∀ v, ⌈a v⌉ ≤ D.R v
  · choose j hj using fun v => Int.le.dest (h v)
    have subMemL: ∀ v, (D.R v-j v:ℝ) = ⌈a v⌉ := fun v => by exact_mod_cast sub_eq_of_eq_add (hj v).symm
    have le: ∑ v, a v ≤ D.sumR-(∑ v, j v:ℕ) := by
      rw [Data.sumR, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => subMemL v ▸ Int.le_ceil _
    refine le_trans ?_ ((D.saturatedFil.fiber p).anti le)
    change _ ≤ (D.saturatedHull (D.sectionAt _)).fiber p
    rw [comapNeEqAdd, add_comm]
    exact (iInf_mono fun v => by rw [subMemL, ← (D.int v).1]).trans (stepLeIsSaturated D j p)
  · obtain ⟨v, hvAux⟩ := not_forall.1 h
    have le:(D.R v+1:ℝ) ≤ ⌈a v⌉ := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hvAux)
    refine (iInf_le _ v).trans (le_trans ?_ bot_le)
    rw [(D.int v).1]
    exact ((D.z v).anti le).trans (D.int v).2.2.le
end AntiSucc
end BinFm
end APF
end
end

/- P.M07097 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {k:ℕ}
omit [Infinite K] in
/-- 用D'.sections e控制d.app -/
theorem leIInfSubLe {N:FMS.{0} K} (d:FMS.LaxHom M N) (D:Data M k) (D':Data N k) (hg:D'.g = D.g)
    (hR:D'.R = D.R) (hz: ∀ v, D'.z v = d.mapF (D.z v)) (e:ℕ):d.app _ (D.sections e) ≤ D'.sections e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.app _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit:IsUnit (symMat (D.g v) e).det := (matNeZero2 (D.det v) e).isUnit
  rw [d.subSubmSysEq (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact SMS.Sub.monoE _ (le_iInf (α := N.Sub _) fun j =>
    ((d.app _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data
variable (D:Data M k)
/-- 按定义，把阶梯值化为fiber -/
theorem stepE4 (p:K × K) (a:ℝ):(D.saturatedFil.fiber p).step a = (D.saturatedHull (D.sectionAt a)).fiber p := rfl
/-- 把阶梯值化为fiber -/
private theorem stepEqAdd2 (p:K × K) (j:ℕ):(D.saturatedFil.fiber p).step (D.sumR-j) = (D.saturatedHull (j+1)).fiber p := by
  rw [stepE4, AntiSucc.comapNeEqAdd]
/-- 推出D.saturatedFil.fiber p=D.rHBd p -/
theorem stepVarEq {p:K × K} (hp:D.saMvP p):D.saturatedFil.fiber p = D.rHBd p :=
  L2F.ext (funext fun a => by rw [stepE4, D.isSaturated2 _ hp, D.stepEqComapNe hp])
/-- 构造IntStep所需见证 -/
theorem oneInfty {p:K × K} (_hp:p ≠ 0):IntStep (D.saturatedFil.fiber p) D.sumR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [stepE4, sectionAt, Int.ceil_intCast]
  · have := D.stepEqAdd2 p (2*D.sumR)
    rwa [AntiSucc.isSaturatedEqConst2 D (Nat.lt_succ_self _), SatF.constEqS,
      show (D.sumR-(2*D.sumR:ℕ):ℝ) = -D.sumR by push_cast; ring] at this
  · have:D.sectionAt (D.sumR+1) = 0 := by
      rw [sectionAt, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [stepE4, this, AntiSucc.isSaturatedEqConst, SatF.constEqS]
/-- 将FMS.rank展开为有限和 -/
theorem range12 {p:K × K} (hp:p ≠ 0) (e:ℕ) :
    FMS.rank (D.sections e) = ∑ j ∈ Finset.range e, FMS.rank ((D.saturatedFil.fiber p).step (D.sumR-j)) := by
  have botBotGt: ∀ j, D.matZMod (j+1) = FMS.rank (D.sections (j+1))-FMS.rank (D.sections j) := fun _ => rfl
  simp only [stepEqAdd2, SatF.tendstoUniqueEq _ hp, isSaturatedEqMod, botBotGt]
  rw [Finset.sum_range_sub fun e => FMS.rank (D.sections e), ValSucc.valEqZero77, sub_zero]
/-- 将mom1展开为求和 -/
theorem sum3 {p:K × K} (hp:p ≠ 0):(D.saturatedFil.fiber p).mom1 = ∑ v, (D.z v).mom1 := by
  have hermite := D.addEqSum2 0
  rw [zero_add, D.range12 hp, ← (D.oneInfty hp).addEqRange, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
/-- 逐项，把有限和化为商 -/
theorem rangeEqSum {p:K × K} (hp:p ≠ 0): ∑ e ∈ Finset.range (2*D.sumR), FMS.rank (D.sections (e+1)) =
    (radius (D.saturatedFil.fiber p)^2+(2*D.sumR+1) * ∑ v, (D.z v).mom1+D.sumR*(D.sumR+1)*M.mass)/2 := by
  have first := (D.oneInfty hp).addEqRange
  have split:2 * ∑ j ∈ Finset.range (2*D.sumR), ((2*D.sumR:ℕ)-j:ℝ)*FMS.rank ((D.saturatedFil.fiber p).step (D.sumR-j)) =
      ∑ j ∈ Finset.range (2*D.sumR), (2*(D.sumR-j:ℝ)-1)*FMS.rank ((D.saturatedFil.fiber p).step (D.sumR-j)) +
        (2*D.sumR+1) * ∑ j ∈ Finset.range (2*D.sumR), FMS.rank ((D.saturatedFil.fiber p).step (D.sumR-j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.range12 hp, AntiSucc.range48]
  rw [(D.oneInfty hp).powEqRk, ← D.sum3 hp]
  linear_combination split/2-(2*D.sumR+1)/2*first
omit [Infinite K] in
/-- 由comapSm11推得tendstoGt34 -/
theorem tendstoGt34 {𝔟:SatF M} (h:𝔟.HasDeg):Tendsto
    (fun e:ℕ => FMS.rank (M := M) (𝔟.b e ⊓ D.sections e)-(e-D.sumR)*𝔟.rank) atTop (𝓝 (D.mat240 𝔟)) := by
  have matNeZero := 𝔟.tendstoGt5 D.g D.det D.pairwise_point_ne (fun v => 2*D.R v) fun v => mulEqPr (D.z v) (D.R v)
  have lim := (matNeZero.sub h.tendstoGtTop5).sub_const (D.sumR*𝔟.rank)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2*D.R v)]
  convert lim using 2 with e
  · rw [comapSm11, ← Finset.mul_sum, sumR]
    push_cast
    ring
  · simp only [mat240, SatF.matUnder, sumR, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
/-- 用cPair控制D.mat240 -/
theorem leGtLe {𝔟:SatF M} (h:𝔟.HasDeg) {p:K × K} (hp:p ≠ 0) :
    D.mat240 𝔟 ≤ cPair (L2F.ofLatEl (𝔟.fiber p)) (D.saturatedFil.fiber p) := by
  refine le_of_tendsto (D.tendstoGt34 h) ((eventually_ge_atTop (2*D.sumR)).mono fun e he => ?_)
  have cardBd2 := AntiSucc.matEqRange5 (D.oneInfty hp) (𝔟.fiber p) he
  simp only [stepEqAdd2, 𝔟.tendstoUniqueEq hp] at cardBd2
  linarith [AntiSucc.rangeIsSaturated D 𝔟 hp e]
/-- 线性组合，将cPair化为差 -/
private theorem matMod29 (e:ℕ) {p:K × K} (hp:p ≠ 0) :
    cPair (L2F.ofLatEl ((D.saturatedHull e).fiber p)) (D.saturatedFil.fiber p) = FMS.rank (D.sections e)-(e-D.sumR)*D.matZMod e := by
  have cardBd2 := AntiSucc.matEqRange5 (D.oneInfty hp) ((D.saturatedHull e).fiber p) (Nat.le_add_left (2*D.sumR) e)
  have low: ∑ j ∈ Finset.range e, FMS.rank (M := M) ((D.saturatedHull e).fiber p ⊓ (D.saturatedFil.fiber p).step (D.sumR-j)) =
      FMS.rank (D.sections e) := by
    rw [D.range12 hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.stepEqAdd2 p j).trans_le (SatF.iSupMonoSubmSysLe (AntiSucc.isSaturatedBd2 D (Finset.mem_range.1 hj)) p))]
  have high: ∀ j:ℕ, (D.saturatedHull e).fiber p ⊓ (D.saturatedFil.fiber p).step (D.sumR-(e+j:ℕ)) = (D.saturatedHull e).fiber p := fun j =>
    inf_eq_left.2 ((SatF.iSupMonoSubmSysLe (AntiSucc.isSaturatedBd2 D (by omega)) p).trans_eq (D.stepEqAdd2 p _).symm)
  simp only [Finset.sum_range_add, low, high, SatF.tendstoUniqueEq _ hp, isSaturatedEqMod, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at cardBd2
  push_cast at cardBd2
  linarith
/-- 双向比较，把D.mat240化为cPair -/
theorem antisymmGeTendstoEq (e:ℕ) {p:K × K} (hp:p ≠ 0) :
    D.mat240 (D.saturatedHull e) = cPair (L2F.ofLatEl ((D.saturatedHull e).fiber p)) (D.saturatedFil.fiber p) := by
  refine (D.leGtLe (D.isSaturated_2 e) hp).antisymm
    (ge_of_tendsto (D.tendstoGt34 (D.isSaturated_2 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le:FMS.rank (D.generatedSections e (e+j)) ≤ FMS.rank (M := M) ((D.saturatedHull e).b (e+j) ⊓ D.sections (e+j)) :=
    FMS.strictrank.monotone (le_inf (D.ltGeLeTopLe he) (D.famLe he))
  rw [addEqMod] at le
  rw [D.matMod29 e hp, isSaturatedEqMod]
  push_cast
  linarith
/-- 线性组合估计和的上界 -/
theorem addBd203 {𝔟 lim3:SatF M} (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    D.mat240 𝔟+D.mat240 lim3 ≤ D.mat240 (𝔟.algIndepAlg lim3)+D.mat240 (𝔟.degLeN lim3) := by
  refine le_of_tendsto_of_tendsto' ((D.tendstoGt34 h).add (D.tendstoGt34 h'))
    ((D.tendstoGt34 (h.algIndepAlg h')).add (D.tendstoGt34 (h.degLeN h'))) fun e => ?_
  have cNePow := FMS.rankinf (M := M) (𝔟.b e ⊓ D.sections e) (lim3.b e ⊓ D.sections e)
  have join:FMS.rank (M := M) (𝔟.b e ⊓ D.sections e ⊔ lim3.b e ⊓ D.sections e) ≤
      FMS.rank (M := M) ((𝔟.algIndepAlg lim3).b e ⊓ D.sections e) := FMS.strictrank.monotone
    (sup_le (inf_le_inf_right _ (SatF.leSupLeftLeSupRightLe e)) (inf_le_inf_right _ (SatF.leSupRightLe2 e)))
  have meet:𝔟.b e ⊓ D.sections e ⊓ (lim3.b e ⊓ D.sections e) = (𝔟.degLeN lim3).b e ⊓ D.sections e := (inf_inf_distrib_right ..).symm
  rw [meet] at cNePow
  linear_combination join-cNePow+(e-D.sumR)*SatF.add132 h h'
/-- 用D'.mat240控制D.mat240 𝔟 -/
theorem finLeTendstoLe {N:FMS.{0} K} (d:FMS.LaxHom M N) (D':Data N k) (hg:D'.g = D.g) (hR:D'.R = D.R)
    (hz: ∀ v, D'.z v = d.mapF (D.z v)) {𝔟:SatF M} (h:𝔟.HasDeg):D.mat240 𝔟 ≤ D'.mat240 (𝔟.valPolyLe d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.tendsto2 d h
  refine le_of_tendsto_of_tendsto' (D.tendstoGt34 h) (D'.tendstoGt34 fin) fun e => ?_
  rw [rk, sumR, sumR, hR, ← d.rank_app]
  refine sub_le_sub_right (FMS.strictrank.monotone (((d.app _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (ValSucc.famBd2 (fun e => d.app (Fin e) (𝔟.b e)) e) (leIInfSubLe d D D' hg hR hz e)
omit [Infinite K] in
/-- 逐点证D.mat240可积 -/
private theorem intgEqStep4 (c:SaturatedFil M) :
    Integrable (fun a => D.mat240 (c.step a)-if a < 0 then ∑ v, (D.z v).mom1 else 0) ∧
      D.TotalTop c = ∫ a, (D.mat240 (c.step a)-if a < 0 then ∑ v, (D.z v).mom1 else 0) := by
  have con := fun v => AntiSucc.intgGtStep4 c (·.matUnder (D.g v) (D.z v) (D.R v))
    (by rw [AntiSucc.constEqMat (D.det v) (D.int v), L2F.botEqZero, matEqZero2])
    ((AntiSucc.constEqMat (D.det v) (D.int v) ⊤).trans (L2F.top3 _))
  have dg := AntiSucc.intgGtStep4 c SatF.degree (SatF.constEqZero _).2 (SatF.constEqZero _).2
  simp only [ite_self, sub_zero] at dg
  have split:(fun a => D.mat240 (c.step a)-if a < 0 then ∑ v, (D.z v).mom1 else 0) = fun a =>
      ∑ v, ((c.step a).matUnder (D.g v) (D.z v) (D.R v)-if a < 0 then (D.z v).mom1 else 0)-(c.step a).degree := by
    funext a
    rw [mat240, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
/-- 用cPair控制D.TotalTop -/
private theorem intEqLe (c:SaturatedFil M) {p:K × K} (hp:p ≠ 0):D.TotalTop c ≤ cPair (c.fiber p) (D.saturatedFil.fiber p) := by
  obtain ⟨int, eq⟩ := D.intgEqStep4 c
  obtain ⟨isIntIff, eq'⟩ := AntiSucc.integrableEqStep (c.fiber p) (D.saturatedFil.fiber p)
  rw [D.sum3 hp] at isIntIff eq'
  rw [eq, eq']
  exact integral_mono int isIntIff fun a => sub_le_sub_right (D.leGtLe (c.deg a) hp) _
/-- 用c.limCofinite控制D.TotalTop -/
theorem rkPos (c:SaturatedFil M):D.TotalTop c ≤ c.limCofinite D.saturatedFil :=
  ge_of_tendsto' (c.tendstoGtMat7 D.saturatedFil) fun s => D.intEqLe c (valNeZero4 s)
/-- 由同余性求D.TotalTop的值 -/
theorem oneInftyEq:D.TotalTop D.saturatedFil = D.saturatedFil.limCofinite D.saturatedFil := by
  have hp := valNeZero4 (K := K) OnePoint.infty
  rw [D.saturatedFil.pow8 hp, ← matEqPow, (AntiSucc.integrableEqStep _ _).2, D.sum3 hp, (D.intgEqStep4 _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.antisymmGeTendstoEq _ hp))
end Data
/-- 用求和控制matStep -/
theorem distBd197 (D D':Data M k) (hg:D.g = D'.g):D.saturatedFil.matStep D'.saturatedFil ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg: ∀ (E:Data M k) (c:SaturatedFil M), E.TotalTop c = ∑ v, c.intSubr (E.g v) (E.z v)-c.rHEqSupp := fun E c => by
    simp only [Data.TotalTop, fun v => SaturatedFil.natAbsInlBdEq (E.det v) c (E.int v)]
  have h₁ := D.rkPos D'.saturatedFil
  have h₂ := D'.rkPos D.saturatedFil
  have h₃ := D.oneInftyEq
  have h₄ := D'.oneInftyEq
  have distBd4 := Finset.sum_le_sum fun v (_:v ∈ Finset.univ) =>
    SaturatedFil.subLeDist7 (D.det v) D.saturatedFil D'.saturatedFil (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at distBd4
  rw [AntiSucc.matEq5] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact AntiSucc.sqrtBd8 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) distBd4)
/-- 逐项相加控制距离 -/
theorem distBd11 (D D':Data M k) (hg:D.g = D'.g) (p:K × K) (hp:p ≠ 0) :
    dist (D.saturatedFil.fiber p) (D'.saturatedFil.fiber p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (distBd197 D D' hg)
  rw [intIoi, D.saturatedFil.pow8 hp, D'.saturatedFil.pow8 hp]
  linarith [D.saturatedFil.matBd73 D'.saturatedFil hp]
/-- 用cPair控制和式 -/
theorem aId (D:Data M k) (p:K × K) (hp:p ≠ 0) (y:M.F) :
    ∑ v, cPair (D.z v) y ≤ cPair (D.saturatedFil.fiber p) y := by
  have step: ∀ S, ∑ v, cPair (L2F.ofLatEl S) (D.z v) ≤ cPair (L2F.ofLatEl S) (D.saturatedFil.fiber p) := fun S => by
    simpa only [Data.mat240, fun v => AntiSucc.constEqMat (D.det v) (D.int v), (SatF.constEqZero S).2, sub_zero,
      SatF.constEqS] using D.leGtLe (SatF.constEqZero S).1 hp
  simp only [matE _ y, L2F.integrableEqStep y]
  rw [← integral_finsetSum _ fun v _ => y.intgGtStep2 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.intgGtStep2 _) (y.intgGtStep2 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.sum3 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
/-- 核对fiber与APF.RMA.box相等 -/
theorem sumTwoEq (D:Data M 2) (p:K × K) (hp:p ≠ 0):D.saturatedFil.fiber p = (APF.RMA.box (D.z 0) (D.z 1)) := by
  refine (L2F.zId6 (fun a b => ?_) (by rw [D.sum3 hp, Fin.sum_univ_two])).symm
  have := AntiSucc.stepBd30 D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
/-- 改写得D.saturatedFil.fiber p=D.z 0 -/
theorem sumOneEq (D:Data M 1) (p:K × K) (hp:p ≠ 0):D.saturatedFil.fiber p = D.z 0 := by
  refine (L2F.xEqY5 (fun a => ?_) (by rw [D.sum3 hp, Fin.sum_univ_one])).symm
  have := AntiSucc.stepBd30 D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
/-- 分类得D.saturatedFil.fiber p=0 -/
theorem valEqZero127 (D:Data M 0) (p:K × K) (hp:p ≠ 0):D.saturatedFil.fiber p = 0 := by
  have int:IntStep (D.saturatedFil.fiber p) 0 := D.oneInfty hp
  refine (L2F.xEqY5 (fun a => ?_) (by simp [D.sum3 hp, L2F.valEqZero6])).symm
  rw [L2F.stepEqBot]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.saturatedFil.fiber p).anti (by simpa using ha))
  · exact bot_le
end BinFm
end APF
end
end

/- P.M17080 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SubChooseEq
open BinFm FMS RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 选取a控制积 -/
theorem algClosLePow {c:ℕ → ℕ → ℝ} (hc: ∀ s d, 0 ≤ c s d) {T s₀ W:ℕ} (hW:0 < W) (hT:s₀+2*W ≤ T)
    {S:ℝ} (hS: ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t+1), c s (t+1-s) ≤ S) :
    ∃ a < W, ∃ u < W, (W:ℝ)^2*c (s₀+a) (u+1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne:(Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁: ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W:ℝ)^2*c (s₀+a) (u+1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂: ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀+a) (u+1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀+a) (u+1)
        = ∑ s ∈ Finset.Ico s₀ (W+s₀), ∑ u ∈ Finset.range W, c s (u+1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W+s₀), ∑ t ∈ Finset.Ico s T, c s (t+1-s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega:W ≤ T-s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s+u+1-s = u+1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W:ℝ)]
/-- ComplIsRev含x₀及x' -/
structure ComplIsRev (M:FMS.{0} K) where
  x₀:M.F
  x':M.F
  x₁:M.F
  R:ℕ
  rev3:IntStep x₀ R
  isIntIff:IntStep x' R
  revA:IntStep x₁ R
  compl: ∀ m:ℤ, IsCompl (x₀.step m) (x'.step (1-m))
namespace ComplIsRev
variable (T:ComplIsRev M)
/-- 用向量定义rangeBd -/
def rangeBd (K:Type) [Field K]:Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]
/-- 分类证行列式非零 -/
theorem rangeBdNeZero (v:Fin 3):(rangeBd K v).det ≠ 0 := by fin_cases v <;> simp [rangeBd, Matrix.det_fin_two]
/-- 分类证函数两两性质 -/
theorem pairwiseNeBd:Pairwise fun v w => rangeBd K v 0 0*rangeBd K w 0 1 ≠ rangeBd K v 0 1*rangeBd K w 0 0 := by
  intro v w h
  fin_cases v <;> fin_cases w <;> simp_all [rangeBd]
/-- 分类验证IntStep -/
theorem finExacts6 (v:Fin 3):IntStep (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.rev3, T.isIntIff, T.revA]
/-- 以rangeBd K为首项构造valLePow3 -/
def valLePow3:Data M 3 := ⟨rangeBd K, rangeBdNeZero, pairwiseNeBd, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.finExacts6⟩
/-- 取A为T.x₀.step (T.R-i) -/
def A (i:ℕ):M.Sub Unit := T.x₀.step (T.R-i)
/-- 取A'为T.x'.step (T.R-i) -/
def A' (i:ℕ):M.Sub Unit := T.x'.step (T.R-i)
/-- 取P为T.x₁.step l -/
def P (l:ℤ):M.Sub Unit := T.x₁.step l
/-- 由单调性证T.A单调 -/
theorem monotone5:Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
/-- 由单调性证T.A'单调 -/
theorem monotone36:Monotone T.A' := fun i j h => T.x'.anti (by gcongr)
/-- 化简得T.valLePow3.sumR=3*T.R -/
theorem mul350:T.valLePow3.sumR = 3*T.R := by simp [Data.sumR, valLePow3]
/-- 线性组合证交为底元 -/
theorem subEqBot21 {e i:ℕ} (he:e ≤ 2*T.R) (hi:i < e):T.A i ⊓ T.A' (e-1-i) = ⊥ := by
  have h := (T.compl (T.R-i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have:e-1-i+i+1 ≤ 2*T.R := by omega
  have:((e-1-i:ℕ):ℝ)+i+1 ≤ 2*T.R := by exact_mod_cast this
  linarith
/-- 逐项得T.x₀.mom1+T.x'.mom1=0 -/
theorem addEqZero13:T.x₀.mom1+T.x'.mom1 = 0 := by
  have h₀ := T.rev3.addEqRange
  have h' := T.isIntIff.addEqRange
  rw [← Finset.sum_range_reflect] at h'
  have sum: ∑ i ∈ Finset.range (2*T.R), rank (T.x₀.step (T.R-i)) +
      ∑ i ∈ Finset.range (2*T.R), rank (T.x'.step (T.R-(2*T.R-1-i:ℕ))) = 2*T.R*M.mass := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => M.mass) fun i hi => ?_]
    · simp
    · have hi := Finset.mem_range.1 hi
      have h := T.compl (T.R-i)
      have e:((2*T.R-1-i:ℕ):ℝ) = 2*T.R-1-i := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        show 1-((T.R:ℝ)-i) = T.R-(2*T.R-1-i) by ring, ← e] at h
      rw [← rankinf, h.sup_eq_top, h.inf_eq_bot, FMS.rank_bot, add_zero, FMS.mass]
  linarith
/-- 将arAct值化为y i.rev -/
theorem arEqRev (e:ℕ) (y:Fin e → M.W) (i:Fin e):arAct M.W (symMat (rangeBd K 1) e) y i = y i.rev := by
  rw [arEqSum, Finset.sum_eq_single i.rev (fun j _ hj => ?_) (by simp)]
  · have:e-1-(e-(i+1)) = i := by have := i.2; omega
    simp [symMat, rowPoly, rangeBd, this]
  · have:(i:ℕ) ≠ e-1-j := fun h => hj (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
    simp [symMat, rowPoly, rangeBd, coeff_X_pow, this]
/-- 用外延性证积为一 -/
theorem evalEqOne2 (e:ℕ):aevalId6L K e*symMat (rangeBd K 2) e = 1 := by
  ext j k
  have bas:sm28.liMemSm (rangeBd K 2) e k = (X-C 1)^(k:ℕ) := by simp [sm28.liMemSm, rowPoly, rangeBd, sub_eq_add_neg]
  have h := sm28.coeff55 (taylor (1:K)) (sm28.degLtE4 (rangeBd K 2) k.2) j
  have hTaylorEqPow:taylor (1:K) (sm28.liMemSm (rangeBd K 2) e k) = X^(k:ℕ) := by
    rw [bas, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  simp only [hTaylorEqPow, taylor_X_pow, C_1, coeff_X_add_one_pow] at h
  refine h.trans ?_
  simp [coeff_X_pow, Matrix.one_apply, Fin.val_inj]
/-- 用mvPS2控制sections -/
theorem evalLeBd (e:ℕ):T.valLePow3.sections e ≤ mvPS2 T.A T.A' T.P e T.R := by
  intro f hf
  have mem: ∀ v, ∃ y:Fin e → M.W, (∀ j:Fin e, y j ∈ analyticAtE ((T.valLePow3.z v).step (T.R-j))) ∧
      arAct M.W (symMat (rangeBd K v) e) y = f := fun v => by
    obtain ⟨y, hy, h⟩ := iInf_le (fun v => (piSp fun j:Fin e =>
      (T.valLePow3.z v).step (T.valLePow3.R v-j)).map (symMat (T.valLePow3.g v) e)) v hf
    exact ⟨y, (iffEquiv _ _).1 hy, h⟩
  refine ⟨(iffEquiv _ _).2 fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem 0
    rw [show rangeBd K 0 = 1 from rfl, matEqOne3, arEqEval]
    exact hy i
  · obtain ⟨y, hy, rfl⟩ := mem 1
    rw [arEqRev, show e-1-i = i.rev by rw [Fin.val_rev]; omega]
    exact hy i.rev
  · obtain ⟨y, hy, rfl⟩ := mem 2
    rw [SMS.Sub.comapEqComap, SetLike.mem_coe, Submodule.mem_comap, arAct4, evalEqOne2, arEqEval]
    refine (iffEquiv _ _).2 fun j => ?_
    rw [P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact hy j
/-- 用差定义scalarIm -/
def scalarIm (s d:ℕ):ℝ := rank (T.P (T.R-s))-rank (Val T.A T.A' T.P (2*T.R+d) (T.R-s))
/-- 推出0≤T.scalarIm s d -/
theorem scalarNonneg (s d:ℕ):0 ≤ T.scalarIm s d := sub_nonneg.2 (powSucc (valBd _ _))
/-- 用有限和定义logDet -/
def logDet (e:ℕ):ℝ := ∑ j ∈ Finset.range e, rank (T.x₁.step ((3*T.R:ℕ)-j))-rank (T.valLePow3.sections e)
/-- 改写得0≤T.logDet e -/
theorem logDetNonneg {e:ℕ} (he:e ≤ 2*T.R):0 ≤ T.logDet e := by
  have := powSucc (T.evalLeBd e)
  rw [bot22 fun i hi => T.subEqBot21 he hi, FMS.rank_bot] at this
  exact sub_nonneg.2 (this.trans (Finset.sum_nonneg fun _ _ => valNonneg5 _))
/-- 逐项时用T.logDet控制和式 -/
theorem rangeLeDet (t:ℕ): ∑ s ∈ Finset.range t, T.scalarIm s (t-s) ≤ T.logDet (2*T.R+t) := by
  have h := (powSucc (T.evalLeBd (2*T.R+t))).trans
    (addLeRange T.monotone5 T.monotone36 (fun i hi => T.subEqBot21 le_rfl hi) t T.R)
  simp only [scalarIm, Finset.sum_sub_distrib, logDet, Finset.sum_range_add]
  refine sub_le_sub (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => valNonneg5 _) (le_of_eq ?_)) h
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P]
  congr 2
  push_cast
  ring
variable [Infinite K]
/-- 把二重和化为商 -/
theorem rangeEqPow12 {z:M.F} {ρ:ℕ} (hz:IntStep z ρ) :
    ∑ e ∈ Finset.range (2*ρ), ∑ j ∈ Finset.range (e+1), rank (z.step (ρ-j)) =
      (radius z^2+(2*ρ+1)*z.mom1+ρ*(ρ+1)*M.mass)/2 := by
  let D:Data M 1 := ⟨fun _ => 1, fun _ => by simp, Subsingleton.pairwise, fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hp:((1, 1):K × K) ≠ 0 := by simp
  have hR:D.sumR = ρ := by simp [Data.sumR, D]
  have h := D.rangeEqSum hp
  simp only [D.range12 hp, sumOneEq D _ hp, hR, Fin.sum_univ_one] at h
  exact h
/-- 由单调性，把有限和化为商 -/
theorem rangeEqPow3 {q:K × K} (hq:q ≠ 0) :
    ∑ e ∈ Finset.range (2*(3*T.R)), T.logDet (e+1) = (radius T.x₁^2-radius (T.valLePow3.saturatedFil.fiber q)^2)/2 := by
  have h := T.valLePow3.rangeEqSum hq
  have hm: ∑ v, (T.valLePow3.z v).mom1 = T.x₁.mom1 := by
    rw [Fin.sum_univ_three]
    exact (congrArg (· + T.x₁.mom1) T.addEqZero13).trans (zero_add _)
  rw [T.mul350, hm] at h
  simp only [logDet, Finset.sum_sub_distrib]
  rw [h, rangeEqPow12 (T.revA.mono (by omega:T.R ≤ 3*T.R))]
  ring
/-- 选取a控制积 -/
theorem scalarColumnBd {q:K × K} (hq:q ≠ 0) {s₀ W:ℕ} (hW:0 < W) (hT:s₀+2*W ≤ 4*T.R) :
    ∃ a < W, ∃ u < W, (W:ℝ)^2*T.scalarIm (s₀+a) (u+1) ≤ (radius T.x₁^2-radius (T.valLePow3.saturatedFil.fiber q)^2)/2 := by
  refine algClosLePow T.scalarNonneg hW hT ?_
  rw [← T.rangeEqPow3 hq, show 2*(3*T.R) = 2*T.R+4*T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun e he => T.logDetNonneg (Finset.mem_range.1 he)) ?_
  exact Finset.sum_le_sum fun t _ => T.rangeLeDet (t+1)
end ComplIsRev
end APF.ResGeo.SubChooseEq
end
end

/- P.M54693 -/
section
open Polynomial hiding map_map
open scoped BigOperators Kronecker
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace KronWordThry
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} {𝒰 𝒰':Set (M.Sub Unit)}
/-- 分类时用piSp控制映射 -/
theorem singleBd4 {U U' hGt_10:ℕ → M.Sub Unit} (hU: ∀ i j, U i ⊓ U' j ≤ hGt_10 (i+j)) (e e' n:ℕ) :
    ((piSp fun i:Fin e => U i).rectProd (piSp fun j:Fin e' => U' j)).map (finInf K e e' n) ≤
      piSp fun r:Fin n => hGt_10 r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffSwap.1 hx
  refine (iffEquiv _ _).2 fun r => ?_
  have sum:(fun _:Unit => arAct M.W (finInf K e e' n) x r) = ∑ q, finInf K e e' n r q • fun _:Unit => x q := by
    funext u
    simp [arEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [finInf]
  split_ifs with hr
  · rw [one_smul, hr]
    exact hU _ _ ⟨(iffEquiv _ _).1 (col q.2) q.1, (iffEquiv _ _).1 (row q.1) q.2⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _
/-- 推出SMS.GeneratedBy 𝒰 J (piSp A) -/
theorem submSys {J:Type} [Fintype J] {A:J → M.Sub Unit} (hA: ∀ j, SMS.GeneratedBy 𝒰 Unit (A j)) :
    SMS.GeneratedBy 𝒰 J (piSp A) := by
  rw [piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun j _ => (hA j).comap _
/-- 用n+2*D.sumR+1控制和 -/
theorem natLtAdd (D:Data M k) (n:ℕ):D.vanPoly.natDegree+n < n+2*D.sumR+1 := by
  have deg:D.vanPoly.natDegree ≤ ∑ v, 2*D.R v :=
    (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => ValNat.natLeN _ _ _)
  rw [← Finset.mul_sum, ← Data.sumR] at deg
  omega
/-- 将D.saturatedFam化为逆像 -/
theorem addEqSm (D:Data M k) {d n m N:ℕ} (hm:m = min d (2*D.sumR)) (hN:N = n+2*D.sumR) :
    D.saturatedFam (d+1) (n+1) = (D.generatedSections (m+1) (N+1)).comap (polyMat D.vanPoly (n+1) (N+1)) := by
  rw [hm, hN, Data.saturatedFam, Nat.add_min_add_right, add_right_comm n 1]
/-- 要求UFZero含积及word -/
structure UFZero (𝒰 𝒰':Set (M.Sub Unit)) (D D' D'':Data M k):Prop where
  prod:SubSubmSysCond 𝒰 𝒰'
  word: ∀ v a, SMS.GeneratedBy 𝒰 Unit ((D.z v).step a)
  submoduleSystemStep_2: ∀ v a, SMS.GeneratedBy 𝒰' Unit ((D'.z v).step a)
  g':D'.g = D.g
  g'':D''.g = D.g
  z: ∀ v, D''.z v = (APF.RMA.box (D.z v) (D'.z v))
  R: ∀ v, D''.R v = D.R v+D'.R v
namespace UFZero
variable {D D' D'':Data M k} (h:UFZero 𝒰 𝒰' D D' D'')
include h
/-- 化简得D''.sumR=D.sumR+D'.sumR -/
theorem dEqAdd:D''.sumR = D.sumR+D'.sumR := by simp only [Data.sumR, h.R, Finset.sum_add_distrib]
/-- 将D''.vanPoly化为积 -/
theorem dEqMul:D''.vanPoly = D.vanPoly*D'.vanPoly := by
  simp only [Data.vanPoly, h.R, h.g', h.g'', mul_add, pow_add, Finset.prod_mul_distrib]
/-- 用D''.sections控制映射 -/
theorem singleLe (d d':ℕ):((D.sections (d+1)).rectProd (D'.sections (d'+1))).map (finInf K (d+1) (d'+1) (d+d'+1)) ≤
    D''.sections (d+d'+1) := by
  refine le_iInf (α := M.Sub _) fun v => ?_
  refine (monoE _ (singleBd3 (iInf_le (α := M.Sub _) _ v) (iInf_le (α := M.Sub _) _ v))).trans ?_
  rw [← h.prod.single4 (submSys fun _ => h.word v _) (submSys fun _ => h.submoduleSystemStep_2 v _), hIdL, h.g', h.g'',
    finInfEqMat, ← hIdL]
  refine monoE _ (singleBd4 (U := fun i => (D.z v).step (D.R v-i))
    (U' := fun j => (D'.z v).step (D'.R v-j)) (hGt_10 := fun r => (D''.z v).step (D''.R v-r)) (fun i j => ?_) ..)
  rw [h.z, h.R]
  exact (L2F.stepBd3 ..).trans_eq (congrArg _ (by push_cast; ring))
variable [Infinite K]
omit [Infinite K] in
/-- 整数运算估计映射的上界 -/
theorem singleLe2 {d d' n n':ℕ} (hn:d ≤ n) (hn':d' ≤ n') :
    ((D.generatedSections (d+1) (n+1)).rectProd (D'.generatedSections (d'+1) (n'+1))).map (finInf K (n+1) (n'+1) (n+n'+1)) ≤
      D''.generatedSections (d+d'+1) (n+n'+1) := by
  have word := (D.submSys2 h.word 0 (d+1)).2
  have submoduleSystemStep_2 := (D'.submSys2 h.submoduleSystemStep_2 0 (d'+1)).2
  refine comapSmIff.2 (h.prod.smsLeB (fun _ => word.map _) (fun _ => submoduleSystemStep_2.map _) fun i j => ?_)
  rw [← comapSmIff, ← h.prod.single4 word submoduleSystemStep_2, hIdL,
    finInf2 (by rw [natDegree_X_pow]; omega) (by rw [natDegree_X_pow]; omega), ← hIdL, ← pow_add]
  exact (monoE _ (h.singleLe d d')).trans (le_iSup_of_le (α := M.Sub _) ⟨i+j, by omega⟩ le_rfl)
omit [Infinite K] in
/-- 用D''.saturatedFam控制映射 -/
theorem finInfLe (d d' n n':ℕ) :
    ((D.saturatedFam (d+1) (n+1)).rectProd (D'.saturatedFam (d'+1) (n'+1))).map (finInf K (n+1) (n'+1) (n+n'+1)) ≤
      D''.saturatedFam (d+d'+1) (n+n'+1) := by
  have dEqAdd := h.dEqAdd
  have le:min d (2*D.sumR)+min d' (2*D'.sumR)+1 ≤ d+d'+1 := by omega
  refine le_trans ?_ (D''.monotone18 le _)
  rw [addEqSm D rfl rfl, addEqSm D' rfl rfl,
    addEqSm D'' (m := min d (2*D.sumR)+min d' (2*D'.sumR)) (N := n+2*D.sumR+(n'+2*D'.sumR)) (by omega)
      (by omega), comapSmIff, comapEqV, h.dEqMul, ← finInf2 (natLtAdd D n) (natLtAdd D' n'), ← comapEqV]
  exact (comapLeSingle ..).trans (monotoneSetoid _ (comapSmIff.1 (h.singleLe2 (by omega) (by omega))))
/-- 用fiber控制交 -/
theorem rHBd {p:K × K} (hp:p ≠ 0) (d d':ℕ) :
    (D.saturatedHull (d+1)).fiber p ⊓ (D'.saturatedHull (d'+1)).fiber p ≤ (D''.saturatedHull (d+d'+1)).fiber p := by
  rw [D.isSaturatedE _ hp, D'.isSaturatedE _ hp, D''.isSaturatedE _ hp]
  refine le_trans ?_ (monoE _ (h.finInfLe d d' d d'))
  rw [hIdL, finInfEqSel, ← hIdL,
    h.prod.single4 (D.submSys2 h.word _ _).1 (D'.submSys2 h.submoduleSystemStep_2 _ _).1]
  exact fun y hy => selIff.2 ⟨fun _ => y (), iffSwap.2 ⟨fun _ => hy.1, fun _ => hy.2⟩, rfl⟩
/-- 分情形时用阶梯值控制交 -/
theorem polyE2 {p:K × K} (hp:p ≠ 0) (a b:ℝ) :
    (D.saturatedFil.fiber p).step a ⊓ (D'.saturatedFil.fiber p).step b ≤ (D''.saturatedFil.fiber p).step (a+b) := by
  have bot: ∀ E:Data M k, (E.saturatedHull 0).fiber p = ⊥ := fun E => by rw [E.isSaturatedE _ hp, E.bot3, SMS.Sub.subEqBot2]
  simp only [Data.stepE4]
  rcases ha:D.sectionAt a with _ | d
  · exact inf_le_left.trans ((bot D).trans_le bot_le)
  rcases hb:D'.sectionAt b with _ | d'
  · exact inf_le_right.trans ((bot D').trans_le bot_le)
  refine (h.rHBd hp d d').trans (SatF.iSupMonoSubmSysLe (D''.monotone18 ?_) p)
  have ceil := Int.ceil_add_le a b
  have dEqAdd := h.dEqAdd
  simp only [Data.sectionAt] at ha hb ⊢
  omega
/-- 核对fiber与APF.RMA.box相等 -/
theorem add {p:K × K} (hp:p ≠ 0):D''.saturatedFil.fiber p = (APF.RMA.box (D.saturatedFil.fiber p) (D'.saturatedFil.fiber p)) :=
  (L2F.zId6 (h.polyE2 hp) (by
    simp only [Data.sum3 _ hp, h.z, L2F.addE, Finset.sum_add_distrib, le_refl])).symm
end UFZero
end KronWordThry
end BinFm
end APF
end
end

/- P.M53369 -/
section
open scoped BigOperators NNReal
noncomputable section
namespace APF.ResGeo.SubChooseEq
open BinFm FMS RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
section Integer
variable (p:ℕ) [Fact p.Prime] [CharP K p]
/-- 核对i.choose与stab2相等 -/
theorem pow320 {q J k n i:ℕ} (hn:n < p^J) {H:ℤ}
    (h₁:(p^q:ℕ)*((p^J*k:ℕ)-H-1) ≤ (i:ℤ)) (h₂:(i:ℤ) < (p^q:ℕ)*((p^J*k:ℕ)-H)) :
    ((i.choose (p^q*n):ℕ):K) = stab2 K (-1) (-1) n H := by
  have hq:(0:ℤ) < (p^q:ℕ) := by exact_mod_cast pow_pos (Fact.out:p.Prime).pos q
  have hdivAux:(i:ℤ)/(p^q:ℕ) = -1*H + -1+(p^J*k:ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [stab2, ← pow128 K p _ hn k, ← hdivAux, ← pow115, Ring.choose_natCast, Int.cast_natCast]
variable (T:ComplIsRev M) (G:SASupp2 M) {idealMvP2:ℤ → M.Sub Unit} {N:ℤ} {q J k n W:ℕ}
/-- 用并控制sub3 -/
theorem valLeNotPr (h₁: ∀ i, G.valStrictBd2 i ≤ idealMvP2 i) (h₂: ∀ i, idealMvP2 i ≤ G.valStrictBd2 (i+1)) (hn:n < p^J)
    (hR:T.R = p^q*(p^J*k))
    (hgeAux: ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p^q:ℕ)*(H+1):ℤ)) ≤ G.oneLeRk (H+1))
    (hIcoMem2: ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1-((p^q:ℕ)*H+W):ℤ)) ≤ idealMvP2 H) {d:ℕ} (hd:d ≤ W)
    (l:ℤ):(Val T.A T.A' T.P (2*T.R+d) l).sub3 (G.instMulIdCard (stab2 K (-1) (-1) n)) ≤
      T.P (l-(p^q*n:ℕ)) ⊔ notInPr G idealMvP2 N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := valIffSum.1 (iffIffSub3.1 hy)
  obtain ⟨hf, hcoAux⟩ := subIff18.1 hf
  have suppLeLog:(G.instMulIdCard (stab2 K (-1) (-1) n)).1 (∑ i, f i)-co (p^q*n) f ∈ analyticAtE (notInPr G idealMvP2 N) := by
    refine sumNotPr G h₁ h₂ fun H hH i => ?_
    have toExt20:(T.R:ℤ) = (p^q:ℕ)*(p^J*k:ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p^q:ℕ)*(H+1):ℤ) (T.R-i) with hi | hi
    · exact .inl (hALe ((T.x₀.anti (by exact_mod_cast hi)).trans (hgeAux H hH)) (hf i).1)
    rcases le_or_gt (T.R-i+d:ℤ) ((p^q:ℕ)*H+W) with hi' | hi'
    · refine .inr (.inl (hALe ((T.x'.anti ?_).trans (hIcoMem2 H hH)) (hf i).2))
      have:(1-((p^q:ℕ)*H+W):ℤ) ≤ T.R-(2*T.R+d-1-i:ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have:(d:ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (pow320 p hn (by linarith) (by linarith)))
  have := add_mem (hALe (le_sup_left (b := notInPr G idealMvP2 N)) (hcoAux (p^q*n))) (hALe le_sup_right suppLeLog)
  rwa [add_sub_cancel, hy] at this
end Integer
/-- 用和控制RLat.rel -/
theorem relLeCard (f:M.toSMS.saEnd) {Y P P' B:M.Sub Unit} (hY:Y ≤ P) (h:Y.sub3 f ≤ P' ⊔ B) :
    RLat.rel (P.sub3 f:M.Sub Unit) P' ≤ rank P-rank Y+rank B := by
  refine (RLat.relBd2 (L := M.Sub Unit) _ (Y.sub3 f) _).trans (add_le_add ?_ ?_)
  · rw [RLat.rel, inf_eq_right.2 (SMS.Sub.monotoneLLe f hY)]
    exact infLeInfRightSub f hY
  · refine (RLat.relBd3 h _).trans ?_
    rw [RLat.relEqSub2, sup_right_comm, sup_idem, subCardEq, subCardEq]
    linarith [addBd38 P' B]
/-- 核对阶梯值与分段式相等 -/
theorem step15 (R:ℕ) (z:M.F) (m:ℤ) :
    (roundedTruncation R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [roundedTruncation, L2F.inlEqStep, L2F.stepE]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast
/-- 分类时用z.step m控制阶梯值 -/
theorem zLeStep {R:ℕ} (z:M.F) {m:ℤ} (h: -R < m):(roundedTruncation R z).step m ≤ z.step m := by
  rw [step15, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]
/-- 分类时用阶梯值控制z.step m -/
theorem stepLeZ {R:ℕ} (z:M.F) {m:ℤ} (h:m ≤ R):z.step m ≤ (roundedTruncation R z).step m := by
  rw [step15, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]
/-- SrCan含L₀及L' -/
structure SrCan (M:FMS.{0} K) where
  L₀:M.F
  L':M.F
  L₁:M.F
  G:SASupp2 M
  h:ℝ
  compl: ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge: ∀ i:ℤ, G.oneLeRk i = L₀.step (i*h)
  lt: ∀ i:ℤ, G.valStrictBd2 i = L'.step (-(i*h))
namespace SrCan
variable (S:SrCan M)
/-- 环化简证整数运算验证IsCompl -/
theorem isComplMvP {Λ:ℝ≥0} (hΛ:Λ ≠ 0) (R:ℕ) (m:ℤ) :
    IsCompl ((roundedTruncation R (Λ • S.L₀)).step m) ((roundedTruncation R ((Λ • S.L').shift 1)).step (1-m)) := by
  rw [show 1-(m:ℝ) = (1-m:ℤ) by push_cast; rfl, step15, step15]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), L2F.natAbsEqStep,
      L2F.stepBd hΛ, L2F.stepBd hΛ, show (((1-m:ℤ):ℝ)-1)/Λ = -(m/Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top
/-- 组合ComplIsRev数据得到lab -/
def lab {Λ:ℝ≥0} (hΛ:Λ ≠ 0) (R:ℕ):ComplIsRev M :=
  ⟨roundedTruncation R (Λ • S.L₀), roundedTruncation R ((Λ • S.L').shift 1), roundedTruncation R (Λ • S.L₁), R, rangeStep _ _,
    rangeStep _ _, rangeStep _ _, S.isComplMvP hΛ R⟩
/-- 用阶梯值定义idealMvP2 -/
def idealMvP2 (θ:ℝ) (H:ℤ):M.Sub Unit := S.L'.step (-(H*S.h+θ))
variable (p:ℕ) [Fact p.Prime] [CharP K p] [Infinite K]
/-- 清分母时用和控制RLat.rel -/
theorem relLeLab {Λ:ℝ≥0} (hΛ:Λ ≠ 0) {θ β:ℝ} {q J k n W R:ℕ} {N:ℤ} (hQ:((p^q:ℕ):ℝ) = Λ*S.h)
    (hW:(W:ℝ) = Λ*θ) (monic36:0 < W) (hWLePow:W ≤ p^q) (hn:n < p^J) (hR:R = p^q*(p^J*k))
    (hN:(p^q:ℕ)*N ≤ R) (hβ: |⌊Λ*β⌋| + 2*W+(p^q*n:ℕ) ≤ R) {v:K × K} (hvAux:v ≠ 0) :
    RLat.rel ((S.L₁.step β).sub3 (S.G.instMulIdCard (stab2 K (-1) (-1) n)):M.Sub Unit) (S.L₁.step (β-n*S.h-θ)) ≤
      (radius (S.lab hΛ R).x₁^2-radius ((S.lab hΛ R).valLePow3.saturatedFil.fiber v)^2)/2/W^2+rank (notInPr S.G (S.idealMvP2 θ) N) := by
  have hNNRealId15:(0:ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have hMulNonnegIffPosLeft:0 ≤ θ := (mul_nonneg_iff_of_pos_left hNNRealId15).1 (hW ▸ W.cast_nonneg)
  have hLeLeLeft4:θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLePow) hNNRealId15
  have hPowEqTransLe_2:(0:ℤ) < (p^q:ℕ) := by exact_mod_cast monic36.trans_le hWLePow
  have hPow238:(W:ℤ) ≤ (p^q:ℕ) := by exact_mod_cast hWLePow
  obtain ⟨hβ₁, hOneBd49⟩ := abs_le.1 (le_refl |⌊Λ*β⌋|)
  obtain ⟨s₀, hs₀⟩: ∃ s₀:ℕ, (s₀:ℤ) = R - ⌊Λ*β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.lab hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.scalarColumnBd hvAux (s₀ := s₀) monic36 (show _ ≤ 4*R by omega)
  set l:ℤ := T.R-(s₀+a:ℕ) with hl
  have hl':l = ⌊Λ*β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := valLeNotPr p T S.G (idealMvP2 := S.idealMvP2 θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i+1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low:S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (stepLeZ (Λ • S.L₁) (by omega))
      rw [L2F.stepBd hΛ]
      refine S.L₁.anti ((div_le_iff₀' hNNRealId15).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega:l ≤ ⌊Λ*β⌋)
    have high:T.P (l-(p^q*n:ℕ)) ≤ S.L₁.step (β-n*S.h-θ) := by
      refine (zLeStep (Λ • S.L₁) (by omega)).trans ?_
      rw [L2F.stepBd hΛ]
      refine S.L₁.anti ((le_div_iff₀' hNNRealId15).2 ?_)
      have:((⌊Λ*β⌋ + 1-W:ℤ):ℝ) ≤ l := by exact_mod_cast (by omega: ⌊Λ*β⌋ + 1-W ≤ l)
      have := Int.lt_floor_add_one (Λ*β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (RLat.relBd3 (SMS.Sub.monotoneLLe _ low) _).trans ((RLat.relBd _ high).trans
      ((relLeCard _ (valBd _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (zLeStep (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [L2F.stepBd hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (zLeStep _ (by nlinarith)).trans (le_of_eq ?_)
    rw [L2F.natAbsEqStep, L2F.stepBd hΛ, idealMvP2, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp
end SrCan
end APF.ResGeo.SubChooseEq
end
end

/- P.M26028 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {k:ℕ}
/-- 分类，把和式化为阶梯值 -/
theorem step55 {k':ℕ} (D:Data M k) (D':Data M k') (e:Fin k ↪ Fin k') (q:Fin k → ℤ)
    (hg: ∀ v, ∃ c:K, D'.g (e v) 0 = c • D.g v 0) (hz: ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0: ∀ w ∉ Set.range e, D'.z w = 0) (a:ℝ):D'.saturatedFil.step (a+(∑ v, q v:ℤ)) = D.saturatedFil.step a := by
  let R:Fin k → ℕ := fun v => D.R v+2*(q v).natAbs
  let R':Fin k' → ℕ := Function.extend e (fun v => (R v+q v).toNat) 0
  have hR: ∀ v, (R' (e v):ℤ) = R v+q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hR0Aux: ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int: ∀ v, IntStep (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have isIntIff: ∀ w, IntStep (D'.z w) (R' w) := fun w => by
    by_cases hw:w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).natAbsA (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hR0Aux w hw]
      exact IntStep.aevalIff
  have sum:((∑ w, R' w:ℕ):ℤ) = (∑ v, R v:ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hR0Aux fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← SubSatTh.dEqStep D R int, ← SubSatTh.dEqStep D' R' isIntIff]
  exact SubSatTh.step39 (SubSatTh.nodeLabEq (D := SubSatTh.dAux4 D R int) (D' := SubSatTh.dAux4 D' R' isIntIff) hg hz h0 hR hR0Aux) sum a
/-- 逐点证核对fiber与平移相等 -/
theorem natAbs4 {k':ℕ} (D:Data M k) (D':Data M k') (e:Fin k ↪ Fin k') (q:Fin k → ℤ)
    (hg: ∀ v, ∃ c:K, D'.g (e v) 0 = c • D.g v 0) (hz: ∀ v, D'.z (e v) = (D.z v).shift (q v))
    (h0: ∀ w ∉ Set.range e, D'.z w = 0) (p:K × K) (c:K) (hc:c ≠ 0) :
    D'.saturatedFil.fiber (c • p) = (D.saturatedFil.fiber p).shift (∑ v, q v:ℤ) := by
  refine L2F.ext (funext fun a => ?_)
  change (D'.saturatedFil.step a).fiber (c • p) = (D.saturatedFil.step (a-(∑ v, q v:ℤ))).fiber p
  rw [SatF.matMatIdEq _ p hc, ← BinFm.step55 D D' e q hg hz h0, sub_add_cancel]
/-- 用step控制阶梯值 -/
theorem stepBd12 (D D':Data M k) (hg:D.g = D'.g) (hz: ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a:ℝ) :
    D.saturatedFil.step a ≤ D'.saturatedFil.step a := fun e => by
  simpa only [SMS.Sub.aId4] using
    SubSatTh.stepBd27 (f := 1) hg.symm (fun v b => (SMS.Sub.aId4 _).trans_le (hz v b)) a e
/-- 按定义，把阶梯值化为algMap7 -/
theorem step52 (D D':Data M k) (γ:GL (Fin 2) K) (hg: ∀ v, D'.g v = D.g v*γ) (hz:D'.z = D.z) (a:ℝ) :
    D'.saturatedFil.step a = (D.saturatedFil.step a).algMap7 γ := by
  have int: ∀ v, IntStep (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← SubSatTh.dEqStep D' D.R int]
  exact SubSatTh.algMap98 (D' := SubSatTh.dAux4 D' D.R int) γ hg hz rfl _
/-- 用外延性证明add63 -/
theorem add63 (D D':Data M k) (γ:Matrix (Fin 2) (Fin 2) K) (hγ:γ.det ≠ 0)
    (hg: ∀ v, D'.g v = D.g v*γ) (hz:D'.z = D.z) (p:K × K) :
    D'.saturatedFil.fiber p = D.saturatedFil.fiber (γ 0 0*p.1+γ 0 1*p.2, γ 1 0*p.1+γ 1 1*p.2) :=
  L2F.ext (funext fun a => (congrArg (SatF.fiber · p)
    (step52 D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SatF.algEqAdd _ _ p))
/-- 逐点，把阶梯值化为hom -/
theorem appD2 {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (D:Data M k) (D':Data N k)
    (hg:D'.g = D.g) (hz: ∀ v, D'.z v = FMS.mapF φ hφ (D.z v)) (a:ℝ) :
    D'.saturatedFil.step a = (D.saturatedFil.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := SubSatTh.exMaxInt D D'
  rw [← SubSatTh.dEqStep D R h, ← SubSatTh.dEqStep D' R h']
  exact SatF.ext (funext (SubSatTh.app35 (fun ι _ => appSupCongr φ hφ ι) (D := SubSatTh.dAux4 D R h) (D' := SubSatTh.dAux4 D' R h') hg
    (fun v b => congrArg (L2F.step · b) (hz v)) rfl _))
/-- 逐点证核对fiber与FMS.mapF相等 -/
theorem appD {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (D:Data M k) (D':Data N k)
    (hg:D'.g = D.g) (hz: ∀ v, D'.z v = FMS.mapF φ hφ (D.z v)) (p:K × K) :
    D'.saturatedFil.fiber p = FMS.mapF φ hφ (D.saturatedFil.fiber p) :=
  L2F.ext (funext fun a => (congrArg (SatF.fiber · p) (appD2 φ hφ D D' hg hz a)).trans (SatF.app5 _ φ hφ p))
/-- 比较radius第1参数的影响 -/
theorem dLe {N:FMS.{0} K} (d:FMS.LaxHom M N) (D:Data M k) (D':Data N k) (hg:D'.g = D.g)
    (hz: ∀ v, D'.z v = d.mapF (D.z v)) (p p':K × K) (hp:p ≠ 0) (hp':p' ≠ 0) :
    radius (D.saturatedFil.fiber p) ≤ radius (D'.saturatedFil.fiber p') := by
  obtain ⟨R, h, h'⟩ := SubSatTh.exMaxInt D D'
  rw [← SubSatTh.dId2 D R h, ← SubSatTh.dId2 D' R h']
  set D₁ := SubSatTh.dAux4 D R h
  set D₁' := SubSatTh.dAux4 D' R h'
  have range:D₁'.sumR = D₁.sumR := rfl
  have meanA: ∑ v, (D₁'.z v).mom1 = ∑ v, (D₁.z v).mom1 :=
    Finset.sum_congr rfl fun v _ => (congrArg L2F.mom1 (hz v)).trans (d.matEq3 _)
  have addBd58 := Finset.sum_le_sum fun e (_:e ∈ Finset.range (2*D₁.sumR)) =>
    (d.rank_app _ _).ge.trans (FMS.powSucc (leIInfSubLe d D₁ D₁' hg rfl hz (e+1)))
  rw [D₁.rangeEqSum hp, ← range, D₁'.rangeEqSum hp', meanA, d.eNNRealLeMetric] at addBd58
  exact (sq_le_sq₀ (valNN _) (valNN _)).1 (by linarith)
/-- 按定义证明stepNe -/
theorem stepNe (D:Data M k) (f:M.toSMS.saEnd) (hf: ∀ v a, ((D.z v).step a).sub3 f ≤ (D.z v).step a) :
    (∀ e, (D.sections e).sub3 f ≤ D.sections e) ∧ (∀ e e', (D.saturatedFam e e').sub3 f ≤ D.saturatedFam e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.saturatedFil.fiber p).step a).sub3 f ≤ (D.saturatedFil.fiber p).step a :=
  ⟨SubSatTh.labLe rfl rfl hf, SubSatTh.lLeSatLe rfl rfl hf, fun p _ a => SubSatTh.iSupLeLe (SubSatTh.stepBd27 rfl hf a) p⟩
/-- 化简传递L2F.stepCan条件 -/
theorem wordSubmSys (n n':M.F) (hn:L2F.IsOpp n n') (D:Data M k) (hk: ∀ v, L2F.stepCan n n' (D.z v))
    (p:K × K) (hp:p ≠ 0):L2F.stepCan n n' (D.saturatedFil.fiber p) := fun a => by
  have word:SMS.GeneratedBy {U | L2F.PairingsAt n n' U} Unit ((D.saturatedFil.fiber p).step a) := by
    rw [D.stepE4, D.isSaturatedE _ hp]
    exact (D.submSys2 (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FMS.xE28] using FMS.genXE hn (fun _ hU => hU) word
/-- 核对fiber与APF.RMA.box相等 -/
theorem sum84 (c:TSmul M) (D D':Data M k) (hg:D'.g = D.g)
    (hk: ∀ v, L2F.stepCan c.z c.z' (D.z v)) (a:Fin k → ℕ) (hz: ∀ v, D'.z v = (APF.RMA.box (D.z v) ((a v:ℝ≥0) • c.z)))
    (p:K × K) (hp:p ≠ 0):D'.saturatedFil.fiber p = (APF.RMA.box (D.saturatedFil.fiber p) (((∑ v, a v:ℕ):ℝ≥0) • c.z)) := by
  obtain ⟨π, -, suppE, total, evalNe, steps, -, comapBdL⟩ := c.iccIff
  refine (L2F.zId6 (SubSatTh.stepBd26 suppE total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let TrdegOverCondition:Data M k :=
      { D with z := fun v => (D.z v).shift (a v*m:ℤ), R := _, int := fun v => (D.int v).natAbsA _ }
    have shift := step55 D TrdegOverCondition (.refl _) (fun v => a v*m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.saturatedFil.step b).fiber p).sub3 (π m) ≤ _
    rw [← shift]
    refine SubSatTh.iSupLeLe (SubSatTh.stepBd27 (D := TrdegOverCondition) hg (fun v b' => ?_) _) p
    rw [hz]
    exact SubSatTh.natAbsLeStep evalNe (fun b'' => (comapBdL _).1 (hk v b'')) (a v) m b'
  · simp only [D.sum3 hp, D'.sum3 hp, hz, L2F.addE, L2F.mul2, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end BinFm
end APF
end
end

/- P.M35400 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 将FMS.rank化为积 -/
def Indep (𝒰 𝒰':Set (M.Sub Unit)):Prop :=
  ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (S:M.Sub ι) (T:M.Sub κ), SMS.GeneratedBy 𝒰 ι S → SMS.GeneratedBy 𝒰' κ T →
    FMS.rank (M := M) (S.rectProd T) = FMS.rank S*FMS.rank T
/-- 核对fiber与APF.RMA.box相等 -/
theorem add [Infinite K] {𝒰 𝒰':Set (M.Sub Unit)} (h:Indep 𝒰 𝒰') (E E' E'':Data M k)
    (hE: ∀ v a, SMS.GeneratedBy 𝒰 Unit ((E.z v).step a)) (hEImpl: ∀ v a, SMS.GeneratedBy 𝒰' Unit ((E'.z v).step a))
    (hg:E'.g = E.g ∧ E''.g = E.g) (hz: ∀ v, E''.z v = (APF.RMA.box (E.z v) (E'.z v))) (p:K × K) (hp:p ≠ 0) :
    E''.saturatedFil.fiber p = (APF.RMA.box (E.saturatedFil.fiber p) (E'.saturatedFil.fiber p)) := by
  let D:Data M k :=
    { E'' with R := fun v => E.R v+E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges:E''.saturatedFil.fiber p = D.saturatedFil.fiber p := by
    simpa [L2F.natAbsEqX] using natAbs4 D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, L2F.natAbsEqX]) (by simp) p 1 one_ne_zero
  exact ranges.trans (KronWordThry.UFZero.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, hEImpl, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end BinFm
end APF
end
end

/- P.M46227 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace sm28
variable {K:Type} [Field K] {M:FMS.{0} K} {k q:ℕ}
/-- 把D.sections化为下确界 -/
theorem step42 (D:Data M k) (e:ℕ) :
    D.sections e = ⨅ v, maxIdealMem (D.g v) (fun j => (D.z v).step (D.R v-j)) e := rfl
/-- 分情形得ExpandH K Λ.q -/
theorem expandH2 (Λ:Frobenius K):ExpandH K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have:C α*X+C β = C α*(X-C (-β/α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.apply_eq_pow, ← Λ.apply_eq_pow, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]
/-- 化简得ExpandH K (P^i) -/
theorem expandH (P i:ℕ) [Fact P.Prime] [CharP K P]:ExpandH K (P^i) := by
  refine ⟨pow_pos (Fact.out:P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]
/-- 将阶梯值写作z.step值 -/
theorem step67 (hq:0 < q) {z:M.F} {R:ℕ} (hz:IntStep z R) (j:ℕ) :
    ((q:ℝ≥0) • z).step ((q*R:ℕ)-j) = z.step (R-(j/q:ℕ)) := by
  have hq':(0:ℝ) < q := by exact_mod_cast hq
  have hj:(j:ℝ) = q*(j/q:ℕ)+(j % q:ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr:((j % q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr':(0:ℝ) ≤ (j % q:ℕ) := Nat.cast_nonneg _
  rw [L2F.stepBd (by exact_mod_cast hq.ne'), hz.1]
  have: ⌈(((q*R:ℕ):ℝ)-j)/((q:ℝ≥0):ℝ)⌉ = (R:ℤ)-(j/q:ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
/-- 化简求D'.sections的值 -/
theorem fam21 (hq:ExpandH K q) (D D':Data M k) (hg: ∀ v a, D.g v 0 a = D'.g v 0 a^q)
    (hz: ∀ v, D'.z v = (q:ℝ≥0) • D.z v) (hR: ∀ v, D'.R v = q*D.R v) (e:ℕ) :
    D'.sections e = GradedFam.pull q D.sections e := by
  have node: ∀ v, maxIdealMem (D'.g v) (fun j => (D'.z v).step (D'.R v-j)) e =
      GradedFam.pull q (maxIdealMem (D.g v) fun j => (D.z v).step (D.R v-j)) e := fun v => by
    rw [← famE3 hq.1 (D.det v) (D'.det v) (by rw [rowPoly, rowPoly, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, step67 hq.1 (D.int v)]
  have comap: ∀ (n:ℕ) (t:Matrix (Fin n) (Fin e) K) (B:Fin k → M.Sub (Fin n)),
      (⨅ v, B v).comap t = ⨅ v, (B v).comap t := fun n t B =>
    GaloisConnection.u_iInf (l := SMS.Sub.map t) (u := SMS.Sub.comap t) fun _ _ => SMS.Sub.comapSmIff
  simp only [step42, node, GradedFam.pull, comap]
  exact iInf_comm
/-- 以乘q的积约束D'.sectionAt -/
theorem idxNe2 (hq:0 < q) (D D':Data M k) (hR:D'.sumR = q*D.sumR) (a:ℝ):D'.sectionAt a ≤ q*D.sectionAt (a/q) := by
  have hq':(0:ℝ) < q := by exact_mod_cast hq
  have h₁:(q:ℤ)*(⌈a/q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a/q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂:(q:ℤ)*((D.sumR:ℤ) - ⌈a/q⌉ + 1) ≤ q*D.sectionAt (a/q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data.sectionAt, Int.toNat_le, hR]
  push_cast
  linarith
variable [Infinite K]
/-- 核对fiber与数乘相等 -/
theorem pow303 (hq:ExpandH K q) (D D':Data M k) (hg: ∀ v a, D.g v 0 a = D'.g v 0 a^q)
    (hz: ∀ v, D'.z v = (q:ℝ≥0) • D.z v) (hR: ∀ v, D'.R v = q*D.R v) {p:K × K} (hp:p ≠ 0) :
    D'.saturatedFil.fiber p = (q:ℝ≥0) • D.saturatedFil.fiber (p.1^q, p.2^q) := by
  have hp':(p.1^q, p.2^q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine L2F.xEqY5 (fun a => ?_) ?_
  · rw [L2F.stepBd (by exact_mod_cast hq.1.ne'), Data.stepE4, Data.stepE4, NNReal.coe_natCast]
    have idx := idxNe2 hq.1 D D' (by simp only [Data.sumR, hR, Finset.mul_sum]) a
    let 𝔟:SatF M := ⟨GradedFam.pull q (D.saturatedFam (D.sectionAt (a/q))), pullIsSaturated hq (D.isSaturated3 _) (D.isSaturated3 _).mul⟩
    have le:D'.saturatedHull (D'.sectionAt a) ≤ 𝔟 := by
      refine D'.isSaturatedBd ((fam21 hq D D' hg hz hR _).trans_le (pullBd2 fun r hr => D.leMonotoneLe ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (addIff16 hr _ _).1 h; omega)
    exact (SatF.iSupMonoSubmSysLe le p).trans (iSup_le fun e => pullLeS hq.1 p e fun n =>
      le_iSup (fun n => ((D.saturatedHull (D.sectionAt (a/q))).b n).map (monomialRow (p.1^q, p.2^q) n)) n)
  · simp only [L2F.mul2, D.sum3 hp', D'.sum3 hp, hz, Finset.mul_sum, le_refl]
/-- 反证证核对fiber与数乘相等 -/
theorem pow140 (hq:ExpandH K q) (D D':Data M k) (hg: ∀ v a, D.g v 0 a = D'.g v 0 a^q)
    (hz: ∀ v, D'.z v = (q:ℝ≥0) • D.z v) {p:K × K} (hp:p ≠ 0) :
    D'.saturatedFil.fiber p = (q:ℝ≥0) • D.saturatedFil.fiber (p.1^q, p.2^q) := by
  let E:Data M k := ⟨D'.g, D'.det, D'.pairwise_point_ne, D'.z, fun v => q*D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := natAbs4 E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← pow303 hq D E hg hz (fun _ => rfl) hp]
  simpa using this
end sm28
end BinFm
end APF
end
end

/- P.M90125 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace sm28
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 逐点证hasseDeriv保持加法 -/
theorem hasseDeriv2 (j:ℕ) (f:K[X]) :
    hasseDeriv (j+1) (X*f) = X*hasseDeriv (j+1) f+hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n+1+j) j, show n+(j+1) = n+1+j by ring, Nat.cast_add]
    ring
/-- 证明hasseDeriv保持加法 -/
theorem hasseDerivE (α β:K) (j:ℕ) (f:K[X]):hasseDeriv (j+1) ((C α*X+C β)*f) =
    (C α*X+C β)*hasseDeriv (j+1) f+C α*hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasseDeriv2,
    smul_eq_C_mul, smul_eq_C_mul]
  ring
/-- 归纳证(C α*X+C β)^i整除积 -/
theorem powDvdDeriv (α β:K) (i j:ℕ) (f:K[X]) :
    (C α*X+C β)^i ∣ (C α*X+C β)^j*hasseDeriv j ((C α*X+C β)^i*f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasseDerivE, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j+1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)
/-- 用复合定义linLeft -/
def linLeft (D:Data M k) (v₀:Fin k) (j:ℕ):K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, rowPoly (D.g v) 0)^j) ∘ₗ hasseDeriv j
/-- 按定义，将linLeft化为积 -/
theorem univ51 (D:Data M k) (v₀:Fin k) (j:ℕ) (f:K[X]) :
    linLeft D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, rowPoly (D.g v) 0)^j*hasseDeriv j f := rfl
/-- 用e+j*(k-2):ℕ控制次数 -/
theorem degLtAdd2 (D:Data M k) (hk:2 ≤ k) (v₀:Fin k) (j:ℕ) {f:K[X]} {e:ℕ} (hf:f.degree < e) :
    (linLeft D v₀ j f).degree < (e+j*(k-2):ℕ) := degLtE5 fun hNeA => by
  have h₀:hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hNeA
  have h₁:j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂:f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃:(∏ v ∈ Finset.univ.erase v₀, rowPoly (D.g v) 0).natDegree ≤ k-2+1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => natLeOne2 _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega
section Normal
variable (D:Data M k) (hk:2 ≤ k) {v₀:Fin k} (h₀:D.g v₀ 0 0 = 0)
include hk h₀
set_option maxHeartbeats 800000 in
/-- 分情形时用D.sections控制映射 -/
theorem matLeAdd3 (j e:ℕ) :
    (D.sections e).map (mat279 (linLeft D v₀ j) e (e+j*(k-2))) ≤ D.sections (e+j*(k-2)) := by
  rw [step42, step42]
  refine le_iInf fun v => (SMS.Sub.monoE _ (iInf_le _ v)).trans (matBd27 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | hvAux
  · refine ⟨linLeft D v j (rowPoly (D.g v) 1^(e-1-i)),
      (degLtAdd2 D hk v j (degLtSub _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [liMemSm, rowPoly, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha:D.g v 0 0 ≠ 0 := fun h => D.pairwise_point_ne hvAux (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩:rowPoly (D.g v) 0^i ∣ linLeft D v₀ j (liMemSm (D.g v) e i) :=
      (powDvdDeriv (D.g v 0 0) (D.g v 0 1) i j (rowPoly (D.g v) 1^(e-1-i))).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun w => rowPoly (D.g w) 0) (Finset.mem_erase.2 ⟨hvAux, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degLtE5 fun hNeA => ?_, hf⟩
    have deg:(rowPoly (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl:rowPoly (D.g v) 0^i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl hNeA)).2 (degLtAdd2 D hk v₀ j (degLtE4 (D.g v) hi))
    rw [hf, natDegree_mul hl hNeA, natDegree_pow, deg] at this
    simp only [id]
    omega
/-- 用piSp控制D.sections -/
theorem stepBd13 (hoff:D.saMvP (0, 1)) (e:ℕ) :
    D.sections e ≤ piSp fun j:Fin e => (D.sections (e+j*(k-2))).map (monomialRow (0, 1) _) := by
  intro x hx
  refine (iffEquiv _ _).2 fun j => ?_
  have hc:(∏ v ∈ Finset.univ.erase v₀, D.g v 0 1)^(j:ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data.degNeEval] using hoff.2 v)
  have hpos:0 < e+j*(k-2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, matLeAdd3 D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [arEqSum, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), arEqSum,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [mat279, univ51, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [monomialRow, eval_prod, rowPoly]
  · simp [mat279, univ51, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have:(r:ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [monomialRow, this]
end Normal
/-- 化简估计maxIdealMem的下界 -/
theorem matTwoLe (D:Data M k) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (h₁:g 0 1 = 0)
    {A:ℕ → M.Sub Unit} (hA:Monotone A) {e e':ℕ} (he:e ≤ e') (h:D.sections e ≤ piSp fun j:Fin e => A j) :
    D.generatedSections e e' ≤ maxIdealMem g A e' := by
  have hc:g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (SMS.Sub.monoE _ (h.trans_eq (smsSubGt2 A e).symm)).trans ?_
  refine matBd27 1 hg (LinearMap.mulLeft K (X^(i:ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹^r) • X^(i:ℕ), (degree_smul_le _ _).trans_lt (degLtE2 ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have:(C (g 0 0):K[X])^r*C (g 0 0)⁻¹^r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, liMemSm, rowPoly, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      (add_zero), one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X^r*X^(i:ℕ))*this
/-- 用piSp控制映射 -/
theorem matBd201 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (A:ℕ → M.Sub Unit) {q e:ℕ} (h:q ≤ e) :
    (maxIdealMem g A e).map (mat66 g q e) ≤ piSp fun j:Fin q => A j := by
  have:mat66 g q e*symMat g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (matNeZero2 hg e).isUnit
  rw [maxIdealMem, SMS.Sub.hIdL, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquiv _ _).2 fun j => ?_
  rw [arEqSum, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (iffEquiv _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]
/-- 将D.sectionAt化为和 -/
theorem comapNeEqAdd (D:Data M k) {β:ℝ} (h:D.sectionAt β ≠ 0) (n:ℕ):D.sectionAt (β-n) = D.sectionAt β+n := by
  simp only [Data.sectionAt, Int.ceil_sub_natCast] at h ⊢
  omega
variable [Infinite K]
/-- 用piSp控制suppIdeal -/
theorem stepBd48 (D:Data M k) (hk:2 ≤ k) {v₀:Fin k} (h₀:D.g v₀ 0 0 = 0) (hoff:D.saMvP (0, 1))
    {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (h₁:g 0 1 = 0) (β:ℝ) (q:ℕ):(D.saturatedFil.step β).suppIdeal g q ≤
      piSp fun j:Fin q => (D.saturatedFil.fiber (0, 1)).step (β-(j:ℕ)*(k-2:ℝ)) := by
  have hc:g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have hoff':D.saMvP (oneMat g) :=
    ⟨by simp [oneMat, hc], fun v => by simpa [Data.degNeEval, oneMat, h₁, hc] using hoff.2 v⟩
  refine (D.addEqIsSaturated hg hoff' (D.sectionAt β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.sectionAt β) 0 with h | h
  · rw [h, SMS.Sub.comapSmIff]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono:Monotone fun j:ℕ => (D.sections (D.sectionAt β+j*(k-2))).map (monomialRow (0, 1) _) := fun i j h =>
    D.monotoneGt2 hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (SMS.Sub.monoE _ (matTwoLe D hg h₁ mono (Nat.le_add_right _ q) (stepBd13 D hk h₀ hoff _))).trans
    ((matBd201 hg _ (Nat.le_add_left q _)).trans (subTopUniqueLe fun j => ?_))
  rw [Data.stepE4, D.isSaturated2 _ hoff, ← comapNeEqAdd D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]
/-- 用piSp控制suppIdeal -/
theorem stepBd8 (D:Data M k) (hk:2 ≤ k) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
    (hoff:D.saMvP (oneMat g)) (β:ℝ) (q:ℕ):(D.saturatedFil.step β).suppIdeal g q ≤
      piSp fun j:Fin q => (D.saturatedFil.fiber (oneMat g)).step (β-(j:ℕ)*(k-2:ℝ)) := by
  let v₀:Fin k := ⟨0, by omega⟩
  let γ:Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row: ∀ (a:Matrix (Fin 2) (Fin 2) K) j, (a*γ) 0 j = a 0 0*γ 0 j+a 0 1*γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ:γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data.degNeEval, oneMat]
    linear_combination h)
  have mat15:Pairwise fun v w => (D.g v*γ) 0 0*(D.g w*γ) 0 1 ≠ (D.g v*γ) 0 1*(D.g w*γ) 0 0 :=
    fun v w h e => D.pairwise_point_ne h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E:Data M k := ⟨fun v => D.g v*γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, mat15,
    D.z, D.R, D.int⟩
  have fib:E.saturatedFil.fiber (0, 1) = D.saturatedFil.fiber (oneMat g) := by
    rw [add63 D E γ hγ (fun _ => rfl) rfl]
    simp [γ, oneMat]
  have suppIdeal:(E.saturatedFil.step β).suppIdeal (g*γ) q = (D.saturatedFil.step β).suppIdeal g q := by
    rw [step52 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact SatF.algMap41 _ _ g q
  rw [← fib, ← suppIdeal]
  refine stepBd48 E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data.degNeEval, oneMat] using hoff.2 v
  · simp [row, γ, mul_comm]
end sm28
end BinFm
end APF
end
end

/- P.M36741 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace sm28
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 推出(sub42 x).mom1=∑j,(x j).mom1 -/
theorem sum208 {J:Type} [Fintype J] (x:J → M.F):(sub42 x).mom1 = ∑ j, (x j).mom1 := by
  have one:sub42 (fun _:J => (L2F.const 1:M.F)) = L2F.const 1 := L2F.ext (funext fun a => by
    change piSp (fun _ => (L2F.const 1:M.F).step a) = _
    simp only [L2F.constEqBot]
    split_ifs
    exacts [subEqTop, subEqBot6])
  simpa only [one, L2F.matEqMul, one_mul] using mat142 (fun _ => L2F.const 1) x
/-- 将totalRank值化为q*M.mass -/
theorem subEqMul6 (q:ℕ):totalRank (M.Sub (Fin q)) = q*M.mass :=
  (FMS.rankmass (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])
/-- 把mom1化为和 -/
theorem add422 (z:M.F) (q:ℕ):(sub25 z q).mom1 = (sub25 (0:M.F) q).mom1+q*z.mom1 := by
  simp only [sub25, sum208, L2F.natAbsEqAdd, L2F.valEqZero6, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]
/-- 按定义，把阶梯值化为piSp -/
theorem step13 (z:M.F) (q:ℕ) (a:ℝ):(sub25 z q).step a = piSp fun i:Fin q => z.step (a-(i:ℕ)) := rfl
/-- 逐点，把sub25化为平移 -/
theorem natAbs11 (z:M.F) (c:ℝ) (q:ℕ):sub25 (z.shift c) q = (sub25 z q).shift c :=
  L2F.ext (funext fun a => by simp only [step13, L2F.natAbsEqStep, sub_right_comm])
/-- 逐点，把数乘化为平移 -/
theorem natAbs9 {L:Type*} [CRL L] {t:ℝ≥0} (ht:t ≠ 0) (x:L2F L) (c:ℝ) :
    t • x.shift c = (t • x).shift (t*c) := L2F.ext (funext fun a => by
  rw [L2F.natAbsEqStep, L2F.stepBd ht, L2F.stepBd ht, L2F.natAbsEqStep, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
/-- 把mom1化为积 -/
theorem mul640 (c:SaturatedFil M) {p:K × K} (hp:p ≠ 0) (q:ℕ):(c.suppIdeal g hg q).mom1 = q*(c.fiber p).mom1 := by
  rw [L2F.step16, L2F.step16, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁:val ((c.suppIdeal g hg q).step a) = q*(c.step a).rank := (c.step a).mul17 hg q
  have h₂:val ((c.fiber p).step a) = (c.step a).rank := (c.step a).tendstoUniqueEq hp
  simp only [h₁, h₂, subEqMul6, mul_sub, mul_ite, mul_zero]
  rfl
include hg in
/-- 由comapSm12推得addMem31 -/
theorem addMem31 (𝔟:SatF M) {m n:ℕ} {y:Fin (m+n) → M.W} (hy:y ∈ (𝔟.suppIdeal g (m+n)).1)
    (h: ∀ i:Fin (m+n), (i:ℕ) < n → y i = 0) :
    (fun j:Fin m => y ⟨n+j, by omega⟩) ∈ (𝔟.suppIdeal g m).1 := by
  rw [← 𝔟.comapSm12 hg m n, SMS.Sub.sysActIff]
  convert hy using 1
  funext r
  simp only [arEqSum, polyMat, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r:ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r-n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]
variable [Infinite K] (D:Data M k) (hk:2 ≤ k) (hoff:D.saMvP (oneMat g)) {ξ:ℝ≥0} (hξ:(k:ℝ)-2 ≤ ξ)
  (h0:ξ ≠ 0)
include hk hoff hξ h0
/-- 把APF.RMA.box化为sub25 -/
theorem invNeZeroLowEq (q:ℕ):(APF.RMA.box (sub25 (0:M.F) q) (ξ⁻¹ • D.saturatedFil.suppIdeal g hg q)) = sub25 (ξ⁻¹ • D.saturatedFil.fiber (oneMat g)) q := by
  refine L2F.zId6 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [L2F.stepBd (inv_ne_zero h0)] at h₂
    have low: ∀ i:Fin q, ((i:ℕ):ℝ) < a → y i = 0 := fun i hi => by
      have := (iffEquiv (fun i:Fin q => (0:M.F).step (a-(i:ℕ))) y).1 h₁ i
      rw [L2F.stepEqBot, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (iffEquiv (fun i:Fin q => (ξ⁻¹ • D.saturatedFil.fiber (oneMat g)).step (a+b-(i:ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i:ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := stepBd8 D hk hg hoff _ m (addMem31 hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (iffEquiv _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [L2F.stepBd (inv_ne_zero h0)]
    refine (D.saturatedFil.fiber (oneMat g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [add422, L2F.mul2, L2F.mul2, mul640 hg _ hoff.1, mul_left_comm]
/-- 用差控制商 -/
theorem matBd224 (q:ℕ) (y:L2F (M.Sub (Fin q))):cPair (D.saturatedFil.suppIdeal g hg q) y/ξ ≤
    cPair (sub25 (ξ⁻¹ • D.saturatedFil.fiber (oneMat g)) q) y-cPair (sub25 (0:M.F) q) y := by
  have := matBd y (sub25 (0:M.F) q) (ξ⁻¹ • D.saturatedFil.suppIdeal g hg q)
  rw [invNeZeroLowEq hg D hk hoff hξ h0, matE2, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [matE _ y]
  linarith
include hg in
/-- 用c.intSubr控制商 -/
theorem geGtTopLe (c:SaturatedFil M):D.saturatedFil.limCofinite c/ξ ≤ c.intSubr g (ξ⁻¹ • D.saturatedFil.fiber (oneMat g)) := by
  refine ge_of_tendsto (c.tendstoGtMat2 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.saturatedFil.mulLeMat7 hg c q) ξ.coe_nonneg).trans (matBd224 hg D hk hoff hξ h0 q _)
include hg in
/-- 用intSubr控制和 -/
theorem distBd149 (hM:M.mass = 1) (z:M.F) :
    radius (D.saturatedFil.fiber (oneMat g)).negShift^2/ξ-dist z.negShift (ξ⁻¹ • (D.saturatedFil.fiber (oneMat g)).negShift)*radius (D.saturatedFil.fiber (oneMat g)).negShift
      + z.mom1*(D.saturatedFil.fiber (oneMat g)).mom1 ≤ D.saturatedFil.intSubr g z := by
  refine ge_of_tendsto (D.saturatedFil.tendstoGtMat2 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := matBd224 hg D hk hoff hξ h0 q ((D.saturatedFil.suppIdeal g hg q).shift (-(D.saturatedFil.fiber (oneMat g)).mom1))
  have log21 := mul640 hg D.saturatedFil hoff.1 q
  have oneLeOneLeOneLe3 := D.saturatedFil.powEqMul10 hg q
  rw [D.saturatedFil.pow8 hoff.1] at oneLeOneLeOneLe3
  set h := D.saturatedFil.fiber (oneMat g)
  set H := D.saturatedFil.suppIdeal g hg q
  have m0:(H.shift (-h.mom1)).mom1 = 0 := by rw [L2F.natAbsEqAdd, log21, subEqMul6, hM]; ring
  have hMatEqPow5:cPair H (H.shift (-h.mom1)) = q*radius h.negShift^2 := by
    rw [L2F.matE26, matEqPow, oneLeOneLeOneLe3, log21, L2F.pow3 (L := M.Sub Unit) hM]; ring
  have n0:radius (H.shift (-h.mom1))^2 = q*radius h.negShift^2 := by
    rw [← matEqPow, L2F.mat33, m0, hMatEqPow5, mul_zero, add_zero]
  have evalBd := matLeDist (H.shift (-h.mom1)) (sub25 (ξ⁻¹ • h.negShift) q) (sub25 z.negShift q)
  have bound:radius (H.shift (-h.mom1))*dist (sub25 (ξ⁻¹ • h.negShift) q) (sub25 z.negShift q) =
      q*(dist z.negShift (ξ⁻¹ • h.negShift)*radius h.negShift) := by
    refine (sq_eq_sq₀ (mul_nonneg (valNN _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (valNN _)))).1 ?_
    rw [mul_pow, n0, dist37, dist_comm]; ring
  have e₁:cPair (H.shift (-h.mom1)) (sub25 (ξ⁻¹ • h.negShift) q) = cPair (sub25 (ξ⁻¹ • h) q) (H.shift (-h.mom1)) := by
    rw [L2F.negShift, natAbs9 (inv_ne_zero h0), natAbs11, L2F.matE26, m0, mul_zero, add_zero,
      matE]
  have e₂:cPair (H.shift (-h.mom1)) (sub25 z.negShift q) = cPair (sub25 z q) H-h.mom1*(sub25 z q).mom1 := by
    rw [L2F.negShift, natAbs11, L2F.matE26, m0, mul_zero, add_zero, L2F.mat33, matE]; ring
  rw [bound, e₁, e₂, add422] at evalBd
  rw [hMatEqPow5, L2F.matE26 (sub25 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith
end sm28
end BinFm
end APF
end
end

/- P.M99299 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {k:ℕ}
/-- 用c.intSubr控制商 -/
theorem geGtTopLe (D:Data M k) (hk:2 ≤ k) {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
    (hoff:D.saMvP (oneMat g)) (ξ:ℝ≥0) (hξ:(k:ℝ)-2 ≤ ξ) (h0:ξ ≠ 0) (c:SaturatedFil M) :
    D.saturatedFil.limCofinite c/ξ ≤ c.intSubr g (ξ⁻¹ • D.saturatedFil.fiber (oneMat g)) := sm28.geGtTopLe hg D hk hoff hξ h0 c
/-- 由natAbsInlBdEq推得addBd2 -/
theorem addBd2 (hM:M.mass = 1) (D:Data M k) (hk:2 ≤ k) (g:Matrix (Fin 2) (Fin 2) K) (hg:g.det ≠ 0)
    (hoff:D.saMvP (-g 0 1, g 0 0)) (ξ:ℝ≥0) (hξ:(k:ℝ)-2 ≤ ξ) (h0:ξ ≠ 0) (z':M.F) (R':ℕ)
    (hz:IntStep z' R'):let x := (D.rHBd (-g 0 1, g 0 0)).negShift
    radius x^2/ξ-dist z'.negShift (ξ⁻¹ • x)*radius x ≤
      (D.h hM).matUnder g z' R'-z'.mom1 * ∑ v, (D.z v).mom1 := by
  have := sm28.distBd149 hg D hk hoff hξ h0 hM z'
  rw [D.saturatedFil.natAbsInlBdEq hg hz, oneMat, D.sum3 hoff.1, D.stepVarEq hoff] at this
  exact le_sub_iff_add_le.2 this
/-- 改写证核对fiber与数乘相等 -/
theorem smPowGe (Λ:Frobenius K) (D D':Data M k) (hg: ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz: ∀ v, D'.z v = (Λ.q:ℝ≥0) • D.z v) (p:K × K) (hp:p ≠ 0) :
    D'.saturatedFil.fiber p = (Λ.q:ℝ≥0) • D.saturatedFil.fiber (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.apply_eq_pow, Λ.apply_eq_pow]
  exact sm28.pow140 (sm28.expandH2 Λ) D D' (fun v a => (hg v a).trans (Λ.apply_eq_pow _)) hz hp
/-- 化简证核对fiber与数乘相等 -/
theorem valBd3 (P i:ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D':Data M k) (p:K × K) (hp:p ≠ 0)
    (hg: ∀ v a, D.g v 0 a = D'.g v 0 a^P^i) (hz: ∀ v, D'.z v = ((P:ℝ≥0)^i) • D.z v) :
    D'.saturatedFil.fiber p = ((P:ℝ≥0)^i) • D.saturatedFil.fiber (p.1^P^i, p.2^P^i) := by
  simpa only [Nat.cast_pow] using sm28.pow140 (sm28.expandH P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end BinFm
end APF
end
end

/- P.M76080 -/
section
open Polynomial TensorProduct
noncomputable section
namespace APF.ResGeo.RatOnePt
open BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 由analyticAtE构造lab -/
def lab (D:Data M k) (v:Fin k) (a:ℤ):Submodule K M.W := analyticAtE ((D.z v).step a)
variable {D:Data M k} {b:Fin k → K}
/-- 二元型滤过中lab D v反单调 -/
theorem antitoneLab (v:Fin k):Antitone (lab D v) := fun _ _ h => hALe ((D.z v).anti (Int.cast_le.2 h))
/-- 转换数域得lab D v a=⊥ -/
theorem labEqBot (v:Fin k) (a:ℤ) (ha:(D.R v:ℤ) < a):lab D v a = ⊥ := by
  have h:(D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _:Unit => x) = 0 from h hx) ()
variable (hg: ∀ v, D.g v = toZeroMat (b v:OnePoint K))
include hg
/-- 反证证b为单射 -/
theorem inj23:Function.Injective b := fun v w h => by_contra fun hNeA => by
  simpa [hg, toZeroMat, h] using D.pairwise_point_ne hNeA
/-- 逐项，将D.vanPoly化为积 -/
theorem mul766:D.vanPoly = monicMonic b fun v => 2*D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, rowPoly, toZeroMat, sub_eq_add_neg]
/-- 用存在性刻画x -/
theorem arActIff2 {e:ℕ} {x:Fin e → M.W}:x ∈ (D.sections e).1 ↔ ∀ v, ∃ u:Fin e → M.W,
    (∀ j:Fin e, u j ∈ lab D v (D.R v-(j:ℕ))) ∧ arAct M.W (symMat (toZeroMat (b v:OnePoint K)) e) u = x := by
  rw [Data.sections, ← Finset.inf_univ_eq_iInf, SMS.Sub.infIff]
  simp only [Finset.mem_univ, forall_const, SMS.Sub.specIffTop, iffEquiv, hg, lab, iffIffSub4, Int.cast_sub, Int.cast_natCast]
/-- 构造mvPS2所需见证 -/
theorem labSup {e:ℕ} {x:Fin e → M.W} (hx:x ∈ (D.sections e).1) {c:ℤ} (hc:c+e ≤ D.sumR+1) :
    mvPS2 b (lab D) c ((mNePoly (monicMonic b D.R))⁻¹ • supId K e x) := by
  refine ⟨fun v => ?_, fun s hs => nMapMem (detNe (evalNeZero13 _ hs)) (wOnePt (supAct s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (arActIff2 hg).1 hx v
    obtain ⟨q, hq, e⟩ := evalNePow D.R (inj23 hg) v
    rw [supIdEqSum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert evalMem3 _ (detNe hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, subEqEvalE, neg_sub, zpow_sub₀ (evalNeZero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [supEqMap, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine smSpanMem (ratOnePt c (valNeZero62 _ _) ?_) trivial
    rw [natDegree_X_pow, natEqSum]
    have := j.2
    rw [Data.sumR] at hc
    omega
/-- 推出supId K e x∈gen b (lab D) c -/
theorem supGen3 {e:ℕ} {x:Fin e → M.W} (hx:x ∈ (D.sections e).1) {c:ℤ} (hc:c+e ≤ D.sumR+1) :
    supId K e x ∈ gen b (lab D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (iffNotIffNotNotNot (valNeZero62 b D.R)))).1
    (Submodule.subset_span (labSup hg hx hc))
/-- 推出supId K e' x∈gen b (lab D) c -/
theorem supGen2 {e e':ℕ} (he:e ≤ e') {x:Fin e' → M.W} (hx:x ∈ (D.generatedSections e e').1) {c:ℤ}
    (hc:c+e ≤ D.sumR+1):supId K e' x ∈ gen b (lab D) c := by
  have hJA:(D.generatedSections e e').1 ≤ ((gen b (lab D) c).restrictScalars K).comap (supId K e') := by
    rw [Data.generatedSections, ← Finset.sup_univ_eq_iSup, SMS.Sub.supId2L]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi:e+(X^(i:ℕ):K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, sup7 hi]
    exact Submodule.smul_mem (gen b (lab D) c) _ (supGen3 hg hγ hc)
  exact hJA hx
/-- 推出supId K e y∈gen b (lab D) c -/
theorem supGen {e:ℕ} {y:Fin e → M.W} (hy:y ∈ (D.saturatedFam e e).1) {c:ℤ} (hc:c+e ≤ D.sumR+1) :
    supId K e y ∈ gen b (lab D) c := by
  have h := supGen2 hg (c := c) (by omega) (SMS.Sub.sysActIff.1 hy) (by omega)
  rw [mul766 hg, sup7 (by simp [natEqSum, Data.sumR, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (iffNotIffNotNotNot (valNeZero62 _ _))).1 h
/-- 转换数域证u j属于lab -/
theorem labMem2 {e:ℕ} (v:Fin k) {u:Fin e → M.W} {w} (hw:w ∈ smFunc (b v) (lab D v))
    (h: ∑ j:Fin e, mNePoly ((X-C (b v))^(j:ℕ)) ⊗ₜ[K] u j = mNePoly (monicMonic b D.R) • w) (j:Fin e) :
    u j ∈ lab D v (D.R v-(j:ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := evalNePow D.R (inj23 hg) v
  have hr := evalOnePt4 (antitoneLab v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine valEqZero274 (c := b v) (fun j => φ (u j)) j
    (powDvdP2 (mul_mem (onePtMem (b v) q) hr) ?_)
  have hu:aevalId (b v)^D.R v = aevalId (b v)^((j:ℕ)+1)*aevalId (b v)^((D.R v:ℤ)-(j:ℕ)-1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (evalNeZero _)]
    congr 1; push_cast; ring
  rw [← monomialE, h, map_smul, e, map_mul, map_pow, subEqEvalE, hu, smul_eq_mul]
  ring
variable [IsAlgClosed K]
/-- 选取x实现supId K e x等式 -/
theorem sup27 {c:ℤ} {w} (hw:mvPS2 b (lab D) c w) {e:ℕ} (he:(D.sumR:ℤ) < c+e) :
    ∃ x ∈ (D.sections e).1, supId K e x = mNePoly (monicMonic b D.R) • w := by
  have hP := iffNotIffNotNotNot (valNeZero62 b D.R)
  obtain ⟨e', y, hy⟩ := strictEqVal (w := mNePoly (monicMonic b D.R) • w) fun s => by
    by_cases hs: ∀ v, s ≠ b v
    · exact nMapMem (onePtMem s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩: ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := evalNePow D.R (inj23 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, subEqEvalE]
      exact nMapMem (onePtMem _ q) (evalOnePt2  (labEqBot v) (hw.node v))
  obtain ⟨x, hx⟩ := sup8 y (valNeZero62 b D.R) (c := c) (e := e) (by rwa [natEqSum])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (arActIff2 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd:IsUnit (symMat (toZeroMat (b v:OnePoint K)) e).det :=
    (matNeZero2 (by rw [matEqOne2]; exact one_ne_zero) e).isUnit
  have hu:arAct M.W (symMat (toZeroMat (b v:OnePoint K)) e)
      (arAct M.W (symMat (toZeroMat (b v:OnePoint K)) e)⁻¹ x) = x := by
    rw [arAct4, Matrix.mul_nonsing_inv _ hd, arEqEval]
  exact ⟨_, labMem2 hg v (hw.node v) (by rw [← supIdEqSum, hu, hx, hy]), hu⟩
/-- 整数运算证x属于analyticAtE -/
theorem xStep {c:ℤ} {w} (hw:w ∈ gen b (lab D) c) {s:K} {x:M.W} (hx:OneSm s w x) :
    x ∈ analyticAtE ((D.saturatedFil.fiber (s, 1)).step c) := by
  refine iffFin (D.saturatedHull (D.sectionAt c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := sup27 hg hw (e := D.sectionAt c) (by rw [Data.sectionAt, Int.ceil_intCast]; omega)
  exact ⟨_, valNeZero62 b D.R, _, y, D.leMonotoneLe le_rfl hy, e.symm⟩
/-- 选取w使OneSm s w x -/
theorem appE2 {c:ℤ} {s:K} {x:M.W} (hx:x ∈ analyticAtE ((D.saturatedFil.fiber (s, 1)).step c)) :
    ∃ w ∈ gen b (lab D) c, OneSm s w x := by
  rw [D.stepE4, D.isSaturatedE _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ supAct s _ y⟩
  rcases le_or_gt (c+D.sectionAt c) (D.sumR+1) with hc | hc
  · exact supGen hg hy hc
  · have h₀:D.sectionAt c = 0 := by rw [Data.sectionAt, Int.ceil_intCast] at hc ⊢; omega
    have:IsEmpty (Fin (D.sectionAt c)) := h₀ ▸ Fin.isEmpty
    simp [supEqMap]
end APF.ResGeo.RatOnePt
end
end

/- P.M30082 -/
section
open Filter Topology
noncomputable section
namespace APF
namespace BinFm
namespace CofiniteLat
open RLat
variable {K:Type} [Field K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 核对𝔟.pull与𝔟.at相等 -/
theorem pull14 (𝔟:SatF M) (f:ℕ):(𝔟.pull Λ).at Λ (f+1) = 𝔟.at Λ f := funext fun s => by
  rw [SatF.at, SatF.at, SatF.pull3 _ _ _ (valNeZero4 _), ← Frobenius.suppMonomialEq2, Frobenius.add84]
/-- 归纳得∃𝔠,SuccH Λ x g 𝔠 ε -/
theorem exReflStep {x:OnePoint K → M.Sub Unit} {f g:ℕ} {𝔟:SatF M} {ε:ℝ} (h:SuccH Λ x f 𝔟 ε)
    (hfg:f ≤ g): ∃ 𝔠, SuccH Λ x g 𝔠 ε := by
  induction hfg with
  | refl => exact ⟨𝔟, h⟩
  | step _ ih =>
    obtain ⟨𝔠, hc⟩ := ih
    exact ⟨𝔠.pull Λ, (𝔠.pull2 Λ).2.1.2 hc.1, fun s => (pull14 𝔠 _).symm ▸ hc.2 s⟩
/-- 选取f满足SuccH -/
theorem exHaLeMaxLeft (x y:monEnd2 Λ M) {ε:ℝ} (hε:0 < ε) :
    ∃ f 𝔞 𝔟, SuccH Λ x.1 f 𝔞 ε ∧ SuccH Λ y.1 f 𝔟 ε := by
  obtain ⟨f, 𝔞, ha⟩ := x.2 ε hε
  obtain ⟨g, 𝔟, hb⟩ := y.2 ε hε
  obtain ⟨hHaSingle, ha'⟩ := exReflStep ha (le_max_left f g)
  obtain ⟨lim3, hb'⟩ := exReflStep hb (le_max_right f g)
  exact ⟨_, hHaSingle, lim3, ha', hb'⟩
/-- 推出val (𝔟.at Λ f s)=𝔟.rank -/
theorem cofinEq (𝔟:SatF M) (f:ℕ) (s:OnePoint K):val (𝔟.at Λ f s) = 𝔟.rank := 𝔟.tendstoUniqueEq (valNeZero4 _)
/-- 改写得val (x.1 s)=x.rkLeMinpoly -/
theorem evalEqEval2 (x:monEnd2 Λ M) (s:OnePoint K):val (x.1 s) = x.rkLeMinpoly := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
  have h₁ := abs_le.1 ((subBd _ _).trans (hb.2 s))
  have h₂ := abs_le.1 ((subBd _ _).trans (hb.2 OnePoint.infty))
  rw [cofinEq] at h₁ h₂
  rw [monEnd2.rkLeMinpoly, ← FMS.subCardEq, abs_le]
  constructor <;> linarith
/-- 线性组合得SMonOnePt Λ g -/
theorem halfPos {g:OnePoint K → M.Sub Unit} (h: ∀ ε > 0, ∃ c:monEnd2 Λ M, ∀ s, rkDist (g s) (c.1 s) ≤ ε) :
    SMonOnePt Λ g := fun ε hε => by
  obtain ⟨c, hc⟩ := h _ (half_pos hε)
  obtain ⟨f, 𝔟, hb⟩ := c.2 _ (half_pos hε)
  exact ⟨f, 𝔟, hb.1, fun s => by linarith [relBd4 (g s) (c.1 s) (𝔟.at Λ f s), hc s, hb.2 s]⟩
/-- 选取b控制rkDist -/
theorem exSMonEnd (c:ℕ → monEnd2 Λ M) {δ:ℕ → ℝ} (hδ:Tendsto δ atTop (𝓝 0))
    (h: ∀ m n s, rkDist ((c m).1 s) ((c n).1 s) ≤ δ m+δ n): ∃ b:monEnd2 Λ M, ∀ n s, rkDist (b.1 s) ((c n).1 s) ≤ δ n := by
  have lim: ∀ s, ∃ b, Tendsto (fun n => rkDist ((c n).1 s) b) atTop (𝓝 0) := fun s => exLimSig _ fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually_lt_const (half_pos hε))
    exact ⟨k, fun m hm n hn => by linarith [h m n s, hk m hm, hk n hn]⟩
  choose b hb using lim
  have opTgt: ∀ n s, rkDist (b s) ((c n).1 s) ≤ δ n := fun n s => by
    refine ge_of_tendsto' (by simpa using ((hb s).add hδ).add_const (δ n)) fun m => ?_
    linarith [relBd4 (b s) ((c m).1 s) ((c n).1 s), supInfCommEq (b s) ((c m).1 s), h m n s]
  refine ⟨⟨b, halfPos fun ε hε => ?_⟩, opTgt⟩
  obtain ⟨n, hn⟩ := (hδ.eventually_lt_const hε).exists
  exact ⟨c n, fun s => (opTgt n s).trans hn.le⟩
/-- 证rkDist对交次可加 -/
theorem addBd31 {L:Type*} [Lattice L] [RLat L] (a b a' b':L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b+rkDist a' b' := by
  linarith [addBd35 a b a' b', valNonneg8 (a ⊔ a') (b ⊔ b')]
/-- 证rkDist对并次可加 -/
theorem addBd39 {L:Type*} [Lattice L] [RLat L] (a b a' b':L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b+rkDist a' b' := by
  linarith [addBd35 a b a' b', valNonneg8 (a ⊓ a') (b ⊓ b')]
/-- 子模系中(Λ.down的收敛性 -/
theorem tendstoCofin3 (f:ℕ):Tendsto (Λ.down f) cofinite cofinite :=
  (Function.LeftInverse.injective (Λ.sId5 f)).tendsto_cofinite
variable [Infinite K]
/-- 核验子模系中的Tendsto -/
theorem tendstoGtCofin4 {𝔞 𝔟:SatF M} (ha:𝔞.HasDeg) (hb:𝔟.HasDeg) (f:ℕ) :
    Tendsto (fun s => val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s)) cofinite (𝓝 (𝔞.degLeN 𝔟).rank) :=
  (SatF.tendstoGt2 ha hb).comp (tendstoCofin3 f)
/-- 推出c≤val (x.1 s⊓y.1 s) -/
theorem cBd21 (x y:monEnd2 Λ M) {c:ℝ} (h: ∀ᶠ s in cofinite, c ≤ val (x.1 s ⊓ y.1 s))
    (s:OnePoint K):c ≤ val (x.1 s ⊓ y.1 s) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := exHaLeMaxLeft x y (ε := ε/4) (by positivity)
  have opTgt: ∀ t, |val (x.1 t ⊓ y.1 t)-val (𝔞.at Λ f t ⊓ 𝔟.at Λ f t)| ≤ ε/2 := fun t => by
    linarith [subBd (x.1 t ⊓ y.1 t) (𝔞.at Λ f t ⊓ 𝔟.at Λ f t),
      addBd31 (x.1 t) (𝔞.at Λ f t) (y.1 t) (𝔟.at Λ f t), ha.2 t, hb.2 t]
  have h₁:c-ε/2 ≤ (𝔞.degLeN 𝔟).rank :=
    ge_of_tendsto (tendstoGtCofin4 (Λ := Λ) ha.1 hb.1 f)
      (h.mono fun t ht => by linarith [(abs_le.1 (opTgt t)).2])
  have h₂:(𝔞.degLeN 𝔟).rank ≤ val (𝔞.at Λ f s ⊓ 𝔟.at Λ f s) := SatF.leInfInfLeLeftLe2 𝔞 𝔟 (valNeZero4 _)
  linarith [(abs_le.1 (opTgt s)).1]
/-- 化简得rel (x.1 s) (y.1 s)≤ε -/
theorem relBd64 (x y:monEnd2 Λ M) {ε:ℝ} (h: ∀ᶠ s in cofinite, rel (x.1 s) (y.1 s) ≤ ε)
    (s:OnePoint K):rel (x.1 s) (y.1 s) ≤ ε := by
  simp only [rel, evalEqEval2, sub_le_comm] at h ⊢
  exact cBd21 x y h s
/-- 化简得rkDist (x.1 s) (y.1 s)≤ε -/
theorem cMonoLe (x y:monEnd2 Λ M) {ε:ℝ} (h: ∀ᶠ s in cofinite, rkDist (x.1 s) (y.1 s) ≤ ε)
    (s:OnePoint K):rkDist (x.1 s) (y.1 s) ≤ ε := by
  simp only [add27, evalEqEval2] at h ⊢
  linarith [cBd21 x y (c := (x.rkLeMinpoly+y.rkLeMinpoly-ε)/2) (h.mono fun t ht => by linarith) s]
/-- 由单调性得x≤y -/
theorem xLeY3 {x y:monEnd2 Λ M} {δ:OnePoint K → ℝ} (hδ:Tendsto δ cofinite (𝓝 0))
    (h: ∀ s, rel (x.1 s) (y.1 s) ≤ δ s):x ≤ y := fun s =>
  aLeB (le_of_forall_pos_le_add fun ε hε => (zero_add ε).symm ▸
    relBd64 x y ((hδ.eventually_lt_const hε).mono fun t ht => (h t).trans ht.le) s)
/-- 选取c满足Tendsto -/
theorem ncardEqMap {g:OnePoint K → M.Sub Unit}
    (h: ∀ ε > 0, ∃ c:monEnd2 Λ M, ∀ᶠ s in cofinite, rkDist (c.1 s) (g s) ≤ ε) :
    ∃ c:monEnd2 Λ M, Tendsto (fun s => rkDist (c.1 s) (g s)) cofinite (𝓝 0) := by
  choose c hc using fun n:ℕ => h (1/((n:ℝ)+1)) Nat.one_div_pos_of_nat
  have lim:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b, hb⟩ := exSMonEnd c lim fun m n => cMonoLe _ _ <| by
    filter_upwards [hc m, hc n] with s hm hn
    linarith [relBd4 ((c m).1 s) (g s) ((c n).1 s), supInfCommEq (g s) ((c n).1 s)]
  refine ⟨b, tendsto_order.2 ⟨fun ε hε => .of_forall fun s => hε.trans_le (valNonneg8 _ _), fun ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [hc n] with s hs
  linarith [relBd4 (b.1 s) ((c n).1 s) (g s), hb n s]
end CofiniteLat
end BinFm
end APF
end
end
