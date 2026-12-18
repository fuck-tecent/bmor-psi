import Conjectures.Goldbach.AlreadFieldsGeneral.DenominatorBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives4
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives5
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives6
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectSums
import Conjectures.Goldbach.AlreadFieldsGeneral.LiftsAndGenerators
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry3
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry4
import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeResidueTransfer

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

/- P.M24169 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.UnivFilterH.WinWt.Top
open Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH APF APF.Ultralimits RMA
/-- 由e'推出SubmCondCond_15。 -/
theorem arithFilter : SubmCondCond_15 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHt8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHt8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩
/-- 用归纳法证明SubmCondCond_16。 -/
theorem haMatrix : SubmCondCond_16 := by
  intro _ _ _ num5 A d n S I Φ a a' μ hΦ ha ha' hμ hByEq_2 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have matrixAux_11 : 0 ≤ S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hLe_89 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 _ _ _
    have hD0 := d.valNonneg4 xEqZero
    simp only [pow_zero, one_mul] at hρ hMaxBound_2
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := valNN y.negShift
    have h2 : 0 ≤ a' * radius y.negShift := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m xEqZero ly hD hρ hMaxBound_2 hsym he hm
    have hD0 := d.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapAux_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hMaxBound_2
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.lamBinEntropy_2 := mul_nonneg (Nat.cast_nonneg j) hByEq_2
    have hDD : D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    have logBd : m + 2 * S.lamBinEntropy_2 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, hIsSymmEqMatrix⟩ := num5 S I y e m low hsym he logBd
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) S.ratFuncSubmodule := TransIsLtOne.mapTopBot (ly.mono hRStrictBound) g
    have hSupportMonomialEq_2 : BinFm.IntStep (g • y) ρ := TransIsLtOne.mapTopBot ly g
    have Dg : d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have sr8 : A.IsFinGenerated ((APF.RMA.box (y) (g • y))) := xEqZero.box fg
    have mvPolyAux_15 : BinFm.IntStep ((APF.RMA.box (y) (g • y))) (2 * ρ) := by rw [two_mul]; exact ly.box hSupportMonomialEq_2
    have prodMulDistribHprod := TransIsLtOne.logBd70 d c0 S.hA.box S.one_le xEqZero fg (ly.mono hRStrictBound) logAbs
    have SizedSubringUnivDescPochhammerClass : d.D ((APF.RMA.box (y) (g • y))) ≤ 2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := by linarith
    have hPowEq_395 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤
        S.TrdegOverCondition := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have scAux_2 : m + S.lamBinEntropy_2 + 2 * (j : ℝ) * S.lamBinEntropy_2 < S.W.card := by linarith
    have IH := ih ((APF.RMA.box (y) (g • y))) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) (2 * e + S.algIndepEqZero)
        (m + S.lamBinEntropy_2)
      sr8 mvPolyAux_15 SizedSubringUnivDescPochhammerClass algebraMapAux_151 hPowEq_395 hIsSymmEqMatrix heAux scAux_2
    have hq1Aux : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have hq0Aux : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have htle : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha hq1Aux
    have ht0Aux : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with hTdef
    set s := Real.sqrt 2 with hs
    set Y := radius y.negShift with hAlgebraMapEqAeval
    set Z := radius ((APF.RMA.box (y) (g • y))).negShift with spaceAux_38
    have hY : 0 ≤ Y := valNN _
    have hPowEqLeTrans_3 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.algIndepEqZero := by linarith
    have k2A : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.algIndepEqZero)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have k3 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hPowEqLeTrans_3
    have k4 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_89 hY) ha'
    have k5 : t * (4 * e + S.algIndepEqZero) ≤ a * (4 * e + S.algIndepEqZero) := mul_le_mul_of_nonneg_right htle hc
    have k6 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.algIndepEqZero) := mul_nonneg (by linarith) (by linarith)
    have frameAux_6 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have frameAux_7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.algIndepEqZero) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith
end Arithmetic.E.UnivFilterH.WinWt.Top
end

/- P.M31793 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
open APF APF.Ultralimits RMA CAT0 Arithmetic.E.InlH Arithmetic.E.UnivFilterH
section Copy
variable {K : Type} [Field K]
/-- 要求SMS.GeneratedBy。 -/
def SMSH (A : GsGeo K) (I : Finset MAI) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S
/-- 由mono推出SMSH。 -/
theorem SMSH.mono {A : GsGeo K} {I J : Finset MAI} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : SMSH A I S) (le : I ⊆ J) : SMSH A J S :=
  SMS.GeneratedBy.mono (𝒰 := stepSubspsOn PathP.FSF A.F I) (𝒱 := stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimFin le, e⟩) h
/-- 用归纳法证明所需的I存在。 -/
theorem atTopSubmSystem {A : GsGeo K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.StepGen S) :
    ∃ I, SMSH A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, SMSH A I S) →
      (∃ I, SMSH A I T) →
      ∃ I, SMSH A I S ∧ SMSH A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
/-- 改写后证明所需的g存在。 -/
theorem disjointEqValuationBound (A : GsGeo K) (prod : IndepMultiply PathP.FSF A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (unifEqRoot : ∀ a, A.StepGen (y.step a)) (mean : y.mom1 = 0)
    (N : Finset MAI) :
    ∃ (g : APF.renamingGroup MAI) (I I' : Finset MAI), N ⊆ I ∧ Disjoint I I' ∧ (coordPart I).move g.1 = coordPart I' ∧
      dist y (A.actFil g y) ^ 2 = 2 * RMA.radius y ^ 2 := by
  choose! J hJA using fun (S : A.M.Sub Unit) (hS : A.StepGen S) => atTopSubmSystem hS
  obtain ⟨I', g, hd, -, hSetoid_3, hSdiffSubset⟩ := KerEqFin.disjointEqMove (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, SMSH A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (hJA _ (unifEqRoot a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have hcovA : ∀ a, SMSH A I' ((A.actFil g y).step a) := fun a =>
    (A.act.hom g).matNeAbs (𝒰 := stepSubspsOn PathP.FSF A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move hSetoid_3 hSdiffSubset, e ▸ A.act_step_eq_step_move g x b hx⟩) (on a)
  have zero : ∀ I a, SMSH A I ((0 : A.M.F).step a) := fun I a => by
    rw [L2F.stepEqBot]
    split_ifs
    exacts [SMS.GeneratedBy.top _, SMS.GeneratedBy.bot _]
  have signE := FMS.Indep.dist29 (prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) A.mass on
      (zero _)
    (zero _) hcovA (mean.trans L2F.valEqZero6.symm)
  rw [boxEqTop, xIdL, dist_comm 0, ← RMA.radius, ← RMA.radius, ← matEqPow (A.actFil g y), A.mat34,
      matEqPow] at signE
  exact ⟨g, _, I', Finset.subset_union_right, hd, hSetoid_3, signE.trans (two_mul _).symm⟩
end Copy
/-- 改写后证明DependsOn。 -/
theorem dependsOn5 {Γ : Type} {g : APF.Ultralimits.sgEquiv} {I I' N : Finset MAI} (hN : N ⊆ I)
    (mv : (coordPart I).move g.1 = coordPart I') (E : MSS → Γ) (hE : DependsOn E (N : Set MAI)) :
    DependsOn (moveVar g E) (I' : Set MAI) := by
  intro ω ω' e
  have h1 : (coordPart I') ω ω' := ElimH.valBdIff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := ElimH.valBdIff.1 (ElimH.elimInrIff.1 h1)
  exact hE fun n hn => h2 n (hN hn)
/-- 改写后证明该结论。 -/
theorem subMass_3 : SubgroupEquivDisjointCond := by
  intro A y hy N
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have powLeAck : (Set.range y.negShift.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mom1, rfl⟩)
  have words' : ∀ a, A.toGsGeo.StepGen (y.negShift.step a) := fun a => hy.2 (a - -y.mom1)
  obtain ⟨g, I, I', hN, hd, mv, signE⟩ :=
    disjointEqValuationBound A.toGsGeo A.prod powLeAck words' (L2F.valEqZero13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn5 hN mv E hE⟩
  have psiLeEq : (A.actFil g y).negShift = A.actFil g y.negShift := by
    show (A.actFil g y).shift (-(A.actFil g y).mom1) = A.actFil g (y.shift (-y.mom1))
    rw [A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3]
  show dist y (A.actFil g y) ^ 2 = 2 * radius y.negShift ^ 2
  rw [L2F.distE12 hm, psiLeEq, A.toGsGeo.sgMatEq, sub_self, zero_pow two_ne_zero, add_zero]
  exact signE
/-- 由subMass_3推出ArithCond_85。 -/
theorem subMass : ArithCond_85 := fun _ _ => subMass_3
end Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
end
end

/- P.M45569 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
/-- 逐点验证NeZeroSubmCond_3。 -/
theorem existsDisjointRenaming_2 (hV : SubmCondZSubm) : NeZeroSubmCond_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointAux_23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  have hAevalEq_4 := (ResGeo.EquivPermH.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submAux_21 g V = V := funext fun α => ResGeo.Renaming.zId2 hAevalEq_4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MAI)) : Set MAI) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJA
  have hJdCore : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterEq := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterEq
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterEq))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MAI)) : Set MAI) :=
    ResGeo.EquivPermH.dependsOn4 hex hJdCore hJ'
  refine ResGeo.indepA hDepPos_3 (ResGeo.ILeSqLe.dependsSz I) ?_
  rw [Finset.disjoint_left] at hK disjointAux_23 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointAux_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
/-- 逐点验证该结论。 -/
theorem leRflZMod_2 (hW : MaxCondCardCondCond) : SubmSubgroupEquivCond_7 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCond_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω) = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar g (moveVar g⁻¹ (fun ω α => E α ω)) := congrArg (moveVar g) hh
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y := AGG.res5 P g⁻¹ y
    rw [hr, dist_smul]
    exact hd
/-- 由primesCond_5推出SubmCond_24。 -/
theorem submCond_9 (hW : MaxCondCardCondCond) : SubmCond_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCond_5 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩
/-- 由hV推出SubmCondCond_23。 -/
theorem submCond_23 : SubmCondCond_23 := fun hV _ => existsDisjointRenaming_2 hV
/-- 由hW推出SubmCondCond_21。 -/
theorem submCond_21 : SubmCondCond_21 := fun _ hW => leRflZMod_2 hW
/-- 由hW推出SubmCondCond_27。 -/
theorem submCond_19 : SubmCondCond_27 := fun _ hW => submCond_9 hW
end Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
end
end

/- P.M03444 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 由hIntermediate_2推出SubmCondCond_2。 -/
theorem arithAux_119 (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond)
    (argumentAux_69 : ArithCond_106)
    (argumentAux_71 : ArithCond_113)
    (argumentAux_84 : ArithCond_85)
    (argumentAux_74 : ArithCond_108)
    (argumentAux_80 : SubmCondCond_15)
    (argumentAux_49 : SubmCondCond_16)
    (argumentAux_73 : SubmCondCond_23)
    (argumentAux_53 : SubmCondCond_21)
    (argumentAux_58 : SubmCondCond_7)
    (argumentAux_72 : SubmCondCond_8)
    (argumentAux_56 : SubmCondCond_11)
    (argumentAux_66 : SubmCondCond_12)
    (argumentAux_60 : SubmCondCond_27)
    (argumentAux_57 : ArithCond_92) : SubmCondCond_2 := by
  have hIntermediate_2 : SubmSubgroupEquivCond_4 := argumentAux_69 hV hW
  have hIntermediate_7 : MetricSpaceMulActionCond := argumentAux_71 hV hW
  have hIntermediate_10 : SubgroupEquivDisjointCond := argumentAux_84 hV hW
  have hIntermediate : SubgroupEquivCardCond := argumentAux_74 hV hW hR hIntermediate_2 hIntermediate_7 hIntermediate_10
  have hIntermediate_6 : ArithCond_81 := argumentAux_80 hV hW
  have hIntermediate_5 : SubgroupEquivCond := argumentAux_49 hV hW hR hIntermediate
  have hIntermediate_4 : NeZeroSubmCond_3 := argumentAux_73 hV hW
  have hIntermediate_3 : SubmSubgroupEquivCond_7 := argumentAux_53 hV hW
  have hIntermediate_8 : SubmPrimesCond_5 := argumentAux_58 hV hW hR
  have hSubmCondEq_10 : SubmCond_42 := argumentAux_72 hV hW hR
  have hSubmCondEq_11 : SubmCond_26 := argumentAux_56 hV hW
  have hIntermediate_11 : SubmDistCond := argumentAux_66 hV hW
  have hSubmCondEq_9 : SubmCond_24 := argumentAux_60 hV hW
  have hIntermediate_12 : SubmLipschitzWithCond := argumentAux_57 hV hW
  exact ⟨hIntermediate_2, hIntermediate_7, hIntermediate_10, hIntermediate, hIntermediate_5, hIntermediate_6, hIntermediate_4,
      hIntermediate_3, hIntermediate_8,
    hSubmCondEq_10, hSubmCondEq_11, hIntermediate_11, hSubmCondEq_9, hIntermediate_12⟩
end Arithmetic.E.UnivFilterH
end

/- P.M27578 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH
/-- 由arithAux_119推出SubmCondCond_2。 -/
theorem indepTop (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) : SubmCondCond_2 :=
  arithAux_119 hV hW hR WinWt.Indep.arithCond_31 WinWt.Indep.locAux_31 WinWt.AtTopHQ.subMass
      WinWt.TranscendentalEval.arithFilter_3
    WinWt.Top.arithFilter WinWt.Top.haMatrix WinWt.FilterPrimesPrimes.submCond_23 WinWt.FilterPrimesPrimes.submCond_21
        WinWt.MatAlg.hBCard
    WinWt.MatAlg.hyHB WinWt.MatAlg.resAux_12 WinWt.MatAlg.evalBoundDist WinWt.FilterPrimesPrimes.submCond_19
        WinWt.MatAlg.resAct
end Arithmetic.E.UnivFilterH
end

/- P.M45028 -/
/- 处理正特征下消元的系数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.V Arithmetic.V.AlgOfSizeQuotOfSizeCond
open Arithmetic.V.AlgOfSizeQuotOfSizeCond.DenCofCond Arithmetic.V.UniformlyEncardCond Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open ResGeo (PFC)
variable {p : ℕ} [Fact p.Prime]
/-- 化简后证明幂恒等式。 -/
private lemma powEqElim {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (X i ^ e * f) = Sum.elim (fun j => C (c j)) X i ^ e * specialize c f := by
  simp [specialize]
/-- 按指数向量归纳，逐一特化变量不会增大单项式的总次数。 -/
private lemma monomialLeDegree {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (specialize c (monomial s k)).totalDegree ≤ s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize, aeval_C, MvPolynomial.algebraMap_apply, totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, powEqElim, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)
/-- 改写后证明specialize的上界。 -/
private lemma totalDegreeBound_8 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (monomialLeDegree c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_256 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have hcastAux : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = arithAux a b := rfl
    _ ≤ G b := hG.1.2 b
  have hidAux : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := hcastAux b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := hcastAux g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le hidAux 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g
open Classical in
/-- 改写后证明ev等条件同时成立。 -/
private theorem subfieldEq_8 {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ}
    {num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : XEqGetCond 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (PFC p)}
    {c : γ → WittVector p (PFC p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → psIdl (PFC p) fun _ : σ => n} {R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n}
    {h : MvPolynomial σ (PFC p)} (he : h.totalDegree ≤ e)
    (hvalAux : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalOver c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalOver c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalOver c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (hpullCore : InjectiveSubmDepCond p (PFC p) n)
    {R' : Fin m → φ → MatCoeffCarrier (PFC p) n (Option ζ)} {A' : Fin m → MatCoeffCarrier (PFC p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option ζ) S) (y : Pt p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (PFC p) S] (x : Pt p (Option σ) S) (y : Pt p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (PFC p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (PFC p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S]
    (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ) S)
    (h0 : (mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
      mvPolyWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) :
    (∀ i, ev (PFC p) _ x (inlInr_32 p _ n (R' i) -
      grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
    ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den) *
        grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationEq s)) (aevalEq_19 e h)) -
      ∑ i, pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PFC p) S).injective p
  simp only [derivationEq_4] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c' g)
    with hcSCore
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (PFC p) S) (c g) with hcc
  have hden : IsUnit (evalAt cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨hExistsLeftInv, hSubringEq_4⟩ := hN.exists_left_inv
  have hInlEq_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringEq_4
  set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l))) with adicAbvAddLeMax_2
  have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlEq_9
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -evalAt cc t (𝒜.W.coeff 0) with wittVectorDerivation
  have hΘ : evalOver cc t Θ 𝒜.W = 0 := by
    rw [evalOver, 𝒜.monic.eq_X_add_C hW]
    simp [wittVectorDerivation]
  obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
  obtain ⟨-, -, hD, hB, hnuCore, -, -⟩ := hunit.1 hden
  obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz hE1 hidAux hnuCore
  obtain ⟨hMvPolySpecialises, hHahnSeriesEq_2⟩ := hD.exists_left_inv
  obtain ⟨q, hq, hEvalDerivation⟩ := hvalAux S t Θ (fun f => hMvPolySpecialises * evalOver cc t Θ (𝒜.β f))
    (fun f j => hMvPolySpecialises * evalOver cc t Θ (𝒜.z f j)) (coeffNeZero hD) hΘ
    (fun f j => mulEqY hHahnSeriesEq_2 _) (fun f => mulEqY hHahnSeriesEq_2 _)
  have hQ : ∀ i f, q i = wittVector_19 p n S (hMvPolySpecialises * evalOver cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalOver cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, mvPolyIteratedPreimage, wittVectorEqCoeff_2]
  have complexAux_13 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b)) * (hMvPolySpecialises * evalOver cc t Θ (𝒜.z f j)) := fun f b j => by
    linear_combination hMvPolySpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesEq_2
  have hValueEqZero_16 : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) =
      wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
        ev (PFC p) _ (fun j => hMvPolySpecialises * evalOver cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(hpullCore _ (injectiveInlInr b f)).2.2.1 S x]
    exact hR' i f S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuCore f b)) (fun j => complexAux_13 f b j)
  have hd : wittVector_19 p n S hMvPolySpecialises * wittVector_19 p n S (evalAt cc t 𝒜.D) = 1 := by
    rw [← map_mul, hHahnSeriesEq_2, map_one]
  have hcoordEach : ∀ i f b, ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) *
      wittVector_19 p n S (evalOver cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
          wittVector_19 p n S (evalAt cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [hValueEqZero_16, hQ i f, map_mul]
    linear_combination -(wittVector_19 p n S (x (.inl (LeadInlCarrier.polynomialMvPoly_5 f b))) ^ (n * k) *
      wittVector_19 p n S (evalOver cc t Θ (𝒜.β f)) *
      ev (PFC p) _ (fun j => hMvPolySpecialises * evalOver cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f))) *
        ∏ f, wittVector_19 p n S (evalOver cc t Θ (𝒜.β f)) =
      wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (evalAt cc t 𝒜.D)
          (fun f => evalOver cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalOver cc t Θ (𝒜.β f'))) * hcoordEach i f b
  have hprodA : ∏ f, wittVector_19 p n S (evalOver cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
  have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
  have hidCore_2 := congrArg (wittVector_19 p n S) hidAux
  simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidCore_2
  have hEquivPerm : ∀ i (j : Fin 4) b, ev (PFC p) _ x (cexpAux_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
      ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (PFC p) _ x (pull p _ n (inlInr_26 b f) (R' i f)) := fun i j b => by
    simp only [cexpAux_3, map_sum, map_mul, coeffEq_9 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm,
      coeffEq_9 hn, coeffEq_9 hn, coeffEq_9 hn]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
      q i * hPowBoundEqZero
  ·
    have hSubfieldEq_3 : ev (PFC p) _ x (aevalEqInl p _ n (β := InrInlCarrier ζ φ) (specialize c' den)) =
        wittVector_19 p n S (evalAt cS (x ∘ Sum.inl) den) := by
      rw [aevalEqInl, map_pow, aevalEqEqCoeff_2 hn Sum.inl, derivationEq_4]
      rfl
    have tendstoAux_16 := grpOverEqAeval (K := PFC p) hn (fun l => t (.inl l)) h
    have hSubfieldGt : ev (PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ => n) x
        (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.isOfFinOrderEqValuationEq s)) (aevalEq_19 e h))) =
        wittVector_19 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) *
          q i := by
      rw [grpOverEqAeval hn, aeval_rename,
        aevalEq_38 he _ (fun l => wittVector_19 p n S (t (.inl l))) (fun l => by
        change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
          wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
        rw [ht', map_mul])]
      rw [← tendstoAux_16, hEvalDerivation]
      rfl
    have hAv : ∀ i, ev (PFC p) _ x (pull p _ n Sum.inl (aevalEqCof p _ n c' cof (A' i))) =
        wittVector_19 p n S (evalAt cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(hpullCore _ Sum.inl_injective).2.2.1, aevalEqCof, map_mul, map_pow,
        aevalEqEqCoeff_2 hn (fun a => a), (hpullCore _ injectiveAux_22).2.2.1,
        derivationEq_4,
        hA' i S ((x ∘ Sum.inl) ∘ LeadInlCarrier.isOfFinOrderEqValuationEq) (fun l => t (.inl l)) (coeffNeZero hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, hSubfieldEq_3, hSubfieldGt, map_sum]
    simp only [map_mul, hAv, inlInr_32, coeffEq_9 hn, hEquivPerm]
    refine (mul_left_inj' hprodA).1 ?_
    rw [zero_mul]
    have hs : (∑ i, wittVector_19 p n S (evalAt cS (x ∘ Sum.inl) cof) *
          (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (PFC p) _ (fun l => t (.inl l)) (A i)) * (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (PFC p) _ x (pull p _ n (inlInr_26 true f) (R' i f)))) *
          ∏ f, wittVector_19 p n S (evalOver cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (evalAt cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl)
            (evalAt cc t 𝒜.D) (fun f => evalOver cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (wittVector_19 p n S (evalAt cS (x ∘ Sum.inl) cof) *
        wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) * ev (PFC p) _ (fun l => t (.inl l)) (A i) *
        wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (PFC p) _ (fun l => t (.inl l)) (A i) * q i) * hidCore_2 - hs
/-- 由线性关系推出DenCofCond_2。 -/
theorem HeightResidueShortCoversData.denCof : IntermediateFieldSubmMatrixData DenCofCond_2 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ hValuedStrictBound _
    p _ c' c hc kHk τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, supportCoeff_37, hvalAux⟩ := kHk
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (addBound_256 hG (by omega) (by omega)).trans hk''
  have hpullCore : InjectiveSubmDepCond p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.primeCharP_2 p (PFC p) n
  have hclear : AvoidsCenters p (PFC p) n := Arithmetic.submoduleMatrix.ConstSaturation.clear p (PFC p) n
  choose R' hR' using fun i f => hclear (ζ := ζ) k (R i f) hn ((supportCoeff_37 i).2 f)
  choose A' hA' using fun i => hclear (ζ := σ) k (A i) hn (supportCoeff_37 i).1
  have key := subfieldEq_8 hn hW hP hc he hvalAux hpullCore
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, pull p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullCore _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpAux_3 p (PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (submDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, pull p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullCore _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalEqCof p _ n c' cof (A' i), aevalEq_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalEqNeZero_2 he h0, aevalEqHomog he,
    evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (submDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (submDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (submDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulDep (submDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulDep (aevalEqMemTotalDegree hn _)
      ((hpullCore _ injectiveAux_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have : ((specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (totalDegreeBound_8 c' cof).trans hValuedStrictBound.1
    linarith
  · exact evalCondDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i
end Arithmetic.V.SubIffFam
end
end
end

/- P.M30564 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore
open Arithmetic.V.SubIffFam.WittVectorCond_3
open Arithmetic.submoduleMatrix.Core (BinGauss)
open APF.ResGeo (PFC)
section Main
/-- 由IsAdmissible推出IsAdmissible。 -/
private theorem isAdmissibleAux_4 {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : BinGauss γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I := by
  unfold IsAdmissible CardBoundedDegreeCond PolyDegreeBound BddDegA at *
  obtain ⟨h1, h2, hb1, hb2, ⟨coeffAux_53, realAux_35⟩, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨coeffAux_53.trans hg, fun k => ⟨(realAux_35 k).1.trans hg, (realAux_35 k).2.trans hp⟩⟩,
    fun f => ⟨(hBernoulliEqBernoulli'EqZeroOfOdd f).1.trans hg, fun k => ⟨((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).1.trans hg, ((hBernoulliEqBernoulli'EqZeroOfOdd f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hVAddEqB β).1.trans hg, (hVAddEqB β).2.trans hp⟩⟩
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold arithAux
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLeAdd_27 {a : ℕ} {G G' : ℕ → ℕ} (hstepA : MatIsSymmCases a G G') {g d E : ℕ}
    (torsionPoints : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hstepA.1
  have hPowLeX_3 : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hPowLeX_3 x).trans (powBoundAux_231 hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (powBoundAux_231 hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hstepA.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hy4Core : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have polynomialEval_19 := powBoundAux_231 hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (torsionPoints.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (torsionPoints.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega
/-- 分情形证明WittVectorCond_3。 -/
theorem hstepIsAdmissible : WittVectorCond_3 := by
  intro a G G' hstepA hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : IsAdmissible (2 * g) 𝓜 I := isAdmissibleAux_4 (by omega) hV
  obtain ⟨hM, hAdjoinRoot_9, hB⟩ := hV
  unfold CardBoundedDegreeCond PolyDegreeBound BddDegA at hB
  obtain ⟨E, hE, hJA⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have torsionPoints : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hMulEqEqSqrt, hPb⟩ := mulLeAdd_27 hstepA torsionPoints hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (WittVectorCond_3.elimInr_2 hm1 i) : psIdl (PFC p) fun _ : ι => m + 1) ∈ smDep p _ _ 1 w :=
    fun i => by
      rw [hw, ← elimInrEqPow (p := p) hm1 i]
      exact depMembership_6 _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hAdjoinRoot_9
  set subfieldAux_132 : psIdl (PFC p) (fun _ : Φ => m + 1) :=
    X (WittVectorCond_3.elimInr_2 hm1 a₁) - X (WittVectorCond_3.elimInr_2 hm1 a₂) with hLeMulOfOneLeLeftEq
  have hDifferentiableAtEqDifferentiable : subfieldAux_132 ∈ smDep p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * subfieldAux_132 ^ (i : ℕ) ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine qMemDep_3 ?_ (mulDep hP (powDep hDifferentiableAtEqDifferentiable i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans torsionPoints)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hMdCore hMatrixDistinct using fun i : Fin d => hJA p c hc (P * subfieldAux_132 ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMatrixDistinct
  obtain ⟨subalgebraAux_6, hMulEqOne_2⟩ : ∃ subalgebraAux_6 : Matrix (Fin d) (Fin d) (psIdl (PFC p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = subalgebraAux_6 i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hMulEqOne_2] at hMdCore hMatrixDistinct
  let pull : (psIdl (PFC p) fun _ : Fin s => m + 1) →ₐ[PFC p] psIdl (PFC p) fun _ : Φ => m + 1 :=
    aeval fun u => X (elimInr_26 (𝓜.fr 𝓜.root) u)
  have hnAux : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S)
      (Θ : WittVector p S) (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v →
      (∀ Q, ev (PFC p) _ v (pull Q) = ev (PFC p) _ T Q) ∧ ev (PFC p) _ v subfieldAux_132 = Θ.coeff 0 := by
    intro S _ _ T Θ v hptAux
    have hsatAux : AevalCond_2 I fun g => WittVector.map (algebraMap (PFC p) S) (c g) :=
      mapZeroAevalDefGt (WittVector.map (algebraMap (PFC p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    have hK' := hK (WittVector p S) _ T Θ v hsatAux hptAux.1 hptAux.2.1 hptAux.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (PFC p) (fun _ : Φ => m + 1) v).comp pull = ev (PFC p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [depEqCoeff, depEqCoeff]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hLeMulOfOneLeLeftEq, map_sub, depEqCoeff, depEqCoeff, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := depthAux_2 p (m + 1) hm1 c 𝓜.dl with hδ
  have hSubfieldWittVector : ∀ (S : Type) [CommRing S] [Algebra (PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), IsPointWittVectorCond 𝓜 p c T Θ v → IsUnit (ev (PFC p) _ T δ) := fun S _ _ T Θ v hptAux => by
    rw [hδ, subfieldEqDerivation]
    exact hptAux.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hValueNonneg : δ = 0
  · refine ⟨1, qMemDep_3 (by positivity) depMembership_2, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hptAux
    have hu := hSubfieldWittVector S T Θ v hptAux
    rw [hValueNonneg, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := subalgebraAux_6.charpoly with hχ
  have hHasFDerivAtEqDifferentiableAt : ∀ k, χ.coeff k ∈ smDep p _ _ 1 ((d : ℝ) * b) :=
    charpolyMemDep subalgebraAux_6 (Nat.cast_nonneg _) fun i j => hMdCore i j
  have hMulEqLeMulOfOneLeRight : δ ∈ smDep p _ _ 1 ((g : ℝ) * w) := by
    have hEvalEq_3 : δ = eval₂ (Int.castRingHom _)
        (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) 𝓜.dl := rfl
    have h := evalMemDep (p := p) 𝓜.dl
      (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (WittVectorCond_3.elimInr_2 hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact qMemDep_3 hw0 (depMembership_5 _)
        | inr i => exact hX i
    rw [hEvalEq_3]
    exact qMemDep_3 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : psIdl (PFC p) fun _ : Fin s => m + 1}, Q ∈ smDep p _ _ 1 x →
      pull Q ∈ smDep p (fun _ : Φ => m + 1) (PFC p) 1 x := fun hQ =>
    aevalMemDep _ (fun u => by rw [← elimInrEq_2 (𝓜.fr 𝓜.root) u]; exact depMembership_6 _) hQ
  set Dt := pull δ ^ (E * p ^ m) with hDt
  have hSubmDepEqBy_6 : Dt ∈ smDep p _ _ 1 ((E : ℝ) * g) := by
    refine qMemDep_3 (le_of_eq ?_) (powDep (hpd hMulEqLeMulOfOneLeRight) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(Dt * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (Dt * P) ^ k) with hP'
  have hCoeffEqInvMulCancel : P' ∈ smDep p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mulDep hSubmDepEqBy_6 (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine qMemDep_3 ?_ (mulDep (hpd (hHasFDerivAtEqDifferentiableAt (k + 1))) (powDep (mulDep hSubmDepEqBy_6 hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, qMemDep_3 (by exact_mod_cast hMulEqEqSqrt) (hHasFDerivAtEqDifferentiableAt 0), P',
    qMemDep_3 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hCoeffEqInvMulCancel, ?_, ?_⟩
  · have hdetAux : subalgebraAux_6.det ≠ 0 := by
      obtain ⟨ComapEqSubmCond_2, wittVectorAdjoinRoot, valuationIff_5, hValuationIff_10, hTuCore, hMulLeU⟩ := isPointEqAdjoinRoot 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hValueNonneg)
      have hpu := hnAux _ ComapEqSubmCond_2 wittVectorAdjoinRoot valuationIff_5 hValuationIff_10
      have mulLeAdd : ∀ i : Fin d, ((evalAt (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (subalgebraAux_6 i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMatrixDistinct i _ ComapEqSubmCond_2 wittVectorAdjoinRoot valuationIff_5 hValuationIff_10
        rw [map_mul, map_pow, hpu.2, hMulLeU] at h
        simp only [hTuCore] at h
        rw [mul_assoc]
        exact h
      generalize hyuAux : ((evalAt (fun g => WittVector.map
          (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g)) ComapEqSubmCond_2 𝓜.dl).coeff 0 ^
            (E * p ^ m) *
            ev (PFC p) _ valuationIff_5 P) = hLogBound_4 at mulLeAdd
      have hmonAux := monicAux_4 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hmonAux).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, polynomialLocalization, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hmonAux).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hmat : Algebra.leftMulMatrix bs hLogBound_4 =
          (subalgebraAux_6.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, mulLeAdd j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))
              (algebraMap _ _ (subalgebraAux_6 j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (subalgebraAux_6 j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) hLogBound_4 = algebraMap _ (Localization.Away δ) subalgebraAux_6.det := by
        rw [Algebra.norm_eq_matrix_det bs, hmat, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hNeA := normNeZero 𝓜 hm1 c hValueNonneg ComapEqSubmCond_2 hTuCore hLogBound_4 fun Ω _ _ ψ hinj => by
        have hmapAux := isPointGt_2 𝓜 (WittVector.map (ψ : _ →+* Ω)) hValuationIff_10
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (PFC p) (AdjoinRoot (polynomialLocalization 𝓜 hm1 c))) (c g))) =
            fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hmapAux
        have hP0 := hgen Ω _ _ _ hmapAux hinj
        have h1 : ψ (ev (PFC p) _ ComapEqSubmCond_2 δ) =
            ev (PFC p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (ComapEqSubmCond_2 i)) δ :=
          sfE ψ ComapEqSubmCond_2 δ
        rw [hδ, subfieldEqDerivation, subfieldEqDerivation] at h1
        rw [← hyuAux, map_mul, map_pow, h1, sfE]
        have hu := hmapAux.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hNeA
      rw [hnorm, h0, map_zero]
    intro h0
    apply hdetAux
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hptAux
    obtain ⟨hpullCore, algebraMapAux_168⟩ := hnAux S T Θ v hptAux
    have hPeriodPairEq_4 : ev (PFC p) _ v Dt =
        (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDt, map_pow, hpullCore, hδ, subfieldEqDerivation]
    have mulLeAdd : ∀ i : Fin d, ∑ j, ev (PFC p) _ T (subalgebraAux_6 i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (PFC p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMatrixDistinct i S T Θ v hptAux, map_mul, map_pow, algebraMapAux_168]
      ring
    generalize (evalAt (fun g => WittVector.map (algebraMap (PFC p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at mulLeAdd hPeriodPairEq_4
    rcases Nat.eq_zero_or_pos d with hd0Aux | hDPos
    · have hW1Core : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hd0Aux
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hptAux.2.1
      simp only [hW1Core, evalOver, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have periodPair : (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (PFC p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact mulLeAdd i
    have hCLeH_2 := polynomialEqEval_6 _ w' _ periodPair
      (subalgebraAux_6.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCLeH_2
    have h0 := congrFun hCLeH_2 ⟨0, hDPos⟩
    have hlt : (χ.map (ev (PFC p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ (k + 1) =
        (D * ev (PFC p) _ v P) *
          ∑ k ∈ Finset.range d, ev (PFC p) _ T (χ.coeff (k + 1)) * (D * ev (PFC p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hpullCore, hPeriodPairEq_4]
    linear_combination (-1 : S) * h0 - hs
end Main
end Arithmetic.V.SubIffFam
end
end
end

/- P.M48137 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP Arithmetic.V
/-- 逐点定义elimAux_46。 -/
def elimAux_46 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : Pt p ι S) (Z : φ → Pt p ζ S)
    (β : φ → WittVector p S) : Pt p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)
variable {p : ℕ} [Fact p.Prime]
/-- 用外延性验证WittVector.truncate恒等式。 -/
private theorem wittIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2
/-- 化简后证明WittVector.map恒等式。 -/
private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (evalAt c x P) =
      evalAt (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (evalAt c x) =
      evalAt (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · intro v
      cases v <;> simp [evalAt]
  exact RingHom.congr_fun h P
/-- 化简后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evalAt c x P) = WittVector.truncate n (evalAt c x' P) := by
  have e : (WittVector.truncate n).comp (evalAt c x) =
      (WittVector.truncate n).comp (evalAt c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · intro v
      cases v <;> simp [evalAt, h]
  exact RingHom.congr_fun e P
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_35 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]
/-- 改写后证明WittVector.map恒等式。 -/
private theorem wittVectorEqDerivation_2 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (evalAt (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      evalAt (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [wittVectorEqDerivation]
  simp only [wittVectorEq_17]
/-- 改写后证明evalOver恒等式。 -/
private theorem evalDerivationEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalOver c x 0 a = evalAt c x (a.coeff 0) := by
  rw [evalOver, Polynomial.eval₂_at_zero]
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
private theorem evalId5L {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : psIdl K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : inrE dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]
/-- 用归纳法证明ev恒等式。 -/
private theorem aevalEq_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : psIdl K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]
omit [Fact p.Prime] in
/-- 由aeval_X推出ev恒等式。 -/
private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : Pt p ι S) (v : inrE dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : psIdl K dep) :
    ev K dep (aevalId p dep K) Q = Q := by
  have h : (fun v : inrE dep => (aevalId p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [aevalId, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_24 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    {S : Type} [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) x : _ →+* S)
        (evalAt
          (fun g => WittVector.map
            (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)) (c g))
          (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)) := by
  rw [wittVectorEqDerivation_2]
  apply wittVectorEq_30
  intro l
  rw [wittIffCoeff]
  intro j hj
  simp only [aevalId, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (depEqCoeff (K := ResGeo.PFC p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm
/-- 逐点验证Pt.map恒等式。 -/
private theorem elimEq_41 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : Pt p ι A) (Z : φ → Pt p ζ A) (β : φ → WittVector p A) :
    Pt.map g (elimAux_46 x Z β) =
      elimAux_46 (Pt.map g x) (fun f => Pt.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl
/-- 分情形证明Field等条件至少一项成立。 -/
theorem wittVectorNeDerivation {γ σ ν ζ φ : Type} (ℬ : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (ResGeo.PFC p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (ResGeo.PFC p) Ω)
      (x₀ : Pt p (σ ⊕ ν) Ω) (Z₀ : φ → Pt p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        evalOver (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        evalOver (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : psIdl (ResGeo.PFC p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
          (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
          (evalAt c' x ℬ.D).coeff 0 ≠ 0 → evalOver c' x Θ ℬ.W = 0 →
          (∀ f i, evalAt c' x ℬ.D * Z f i = evalOver c' x Θ (ℬ.z f i)) →
          (∀ f, evalAt c' x ℬ.D * β f = evalOver c' x Θ (ℬ.β f)) →
          ev (ResGeo.PFC p) _ (elimAux_46 x Z β) G = 0 := by
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : psIdl (ResGeo.PFC p) (fun _ : σ ⊕ ν => n),
      (evalAt
        (fun g => WittVector.map
          (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 =
        ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittIffCoeff.1 (wittVectorEq_24 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : logDetGt = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have hpowA := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowA
  have : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)
    (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away logDetGt) hpowA
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) :=
    Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))
  let c₀ := fun g => WittVector.map (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)) (c g)
  have hDerivationEq : (evalAt c₀ x₀ ℬ.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (wittVectorEqDerivation_2 i₀ c (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := evalAt c₀ x₀ ℬ.D)
    (by rw [hDerivationEq, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = evalAt c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → Pt p ζ (Localization.Away logDetGt) := fun f i =>
    ↑u⁻¹ * evalAt c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away logDetGt) := fun f =>
    ↑u⁻¹ * evalAt c₀ x₀ ((ℬ.β f).coeff 0)
  have dependsOnAux_13 : ∀ f i, evalAt c₀ x₀ ℬ.D * Z₀ f i = evalAt c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, evalAt c₀ x₀ ℬ.D * β₀ f = evalAt c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  let alg : Algebra (ResGeo.PFC p) Ω₀ :=
    (ι₀.comp (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResGeo.PFC p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := hInjectiveEqAlgebraMap_2
  have hSpecNeWittVector : ∀ P, evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (evalAt c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have htRank : ∀ Q, ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [aevalEq_11]
    change j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))) Q) = _
    rw [aevalEq_11, depEqQ]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, Pt.map (j₀ : _ →+* Ω₀) x₀,
    fun f => Pt.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (hMulLeAdd ((htRank a).symm.trans (hab.trans (htRank b))))
  · rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationEq]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  · intro f i
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnAux_13 f i, map_mul]
    rfl
  · intro f
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 := by
    apply hMulLeAdd
    rw [map_zero, ← aevalEq_11, elimEq_41]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD hMonic hZImpl hβ
  have hΘ : Θ = 0 := by rwa [hW, evalOver, Polynomial.eval₂_X] at hMonic
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
  let hMap_299 := ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S :=
    IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := fun a =>
    IsLocalization.lift_eq _ a
  have finsuppSingle_55 : ∀ r, ψ (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt) r) =
      algebraMap (ResGeo.PFC p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n),
      hψ]
    exact hMap_299.commutes r
  let hMap_302 : Localization.Away logDetGt →ₐ[ResGeo.PFC p] S := { ψ with commutes' := finsuppSingle_55 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    intro l
    rw [wittIffCoeff]
    intro j hj
    have hu : (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalId, hj]
    change _ = hMap_302 (i₀ ((aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g))
      (Pt.map (hMap_302 : _ →+* S) x₀) P = WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 hMap_302 c x₀ P).symm
  have htrAux : ∀ P, WittVector.truncate n
      (evalAt (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact wittVectorEq_30 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (Z₀ f i) =
        WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnAux_13 f i]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hZImpl f i).trans (evalDerivationEqDerivation _ _ _)) h'
  have hWittVectorEq : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (β₀ f) =
        WittVector.map (hMap_302 : _ →+* S) (evalAt c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hβ f).trans (evalDerivationEqDerivation _ _ _)) h'
  have e := congrArg hMap_302 hE
  rw [map_zero, ← aevalEq_11, elimEq_41] at e
  rw [← e]
  refine evalId5L (K := ResGeo.PFC p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact wittIffCoeff.1 (hx l) j hj
  · exact wittIffCoeff.1 (hZS f i) j hj
  · exact wittIffCoeff.1 (hWittVectorEq f) j hj
end Arithmetic.LeadInlCarrier
end
end

/- P.M61965 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond
section norm
variable {σ : Type}
/-- 以求和定义supportCoeff_2。 -/
private def integerCoeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 逐步推得和式的上界。 -/
private theorem supportCoeffBound_13 (P Q : MvPolynomial σ ℤ) :
    integerCoeffNorm (P + Q) ≤ integerCoeffNorm P + integerCoeffNorm Q := by
  classical
  have hP : integerCoeffNorm P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : integerCoeffNorm Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc integerCoeffNorm (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = integerCoeffNorm P + integerCoeffNorm Q := by rw [Finset.sum_add_distrib, hP, hQ]
/-- 用归纳法证明和式的上界。 -/
private theorem integerCoeffNormSum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integerCoeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, integerCoeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerCoeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (Nat.add_le_add_left ih _)
/-- 分情形证明supportCoeff_2恒等式。 -/
private theorem integerCoeffNormMonomial (d : σ →₀ ℕ) (r : ℤ) :
    integerCoeffNorm (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [integerCoeffNorm, MvPolynomial.support_monomial, h]
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqNatAbs_2 (r : ℤ) :
    integerCoeffNorm (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, integerCoeffNormMonomial]
/-- 改写后证明supportCoeff_2为一。 -/
private theorem supportCoeffEqOne_3 : integerCoeffNorm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, supportCoeffEqNatAbs_2]
  rfl
/-- 改写后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEqN (n : ℕ) : integerCoeffNorm (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), supportCoeffEqNatAbs_2, Int.natAbs_natCast]
/-- 化简后证明supportCoeff_2恒等式。 -/
private theorem supportCoeffEq_2 (P : MvPolynomial σ ℤ) : integerCoeffNorm (-P) = integerCoeffNorm P := by
  simp [integerCoeffNorm, MvPolynomial.support_neg]
/-- 改写后证明乘积的上界。 -/
private theorem supportCoeffBound_14 (P Q : MvPolynomial σ ℤ) :
    integerCoeffNorm (P * Q) ≤ integerCoeffNorm P * integerCoeffNorm Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (integerCoeffNormSum _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => integerCoeffNormSum _ _).trans_eq ?_
  simp only [integerCoeffNormMonomial, Int.natAbs_mul]
  rw [integerCoeffNorm, integerCoeffNorm, Finset.sum_mul_sum]
/-- 用归纳法证明乘积的上界。 -/
private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integerCoeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, integerCoeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, supportCoeffEqOne_3]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul_left _ ih)
end norm
section esymmAux_2
variable (N : ℕ)
/-- 按条件分段定义mvPolyAux_230。 -/
private def mvPolyAux_230 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0
/-- 按条件分段定义mvPolyAux_332。 -/
private def mvPolyAux_332 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then mvPolyAux_230 N (N - j) else 0
/-- 定义mvPolyAux_353的取值规则。 -/
private def mvPolyAux_353 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1) -
      ∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 (m - i)
/-- 以求和定义mvPolyAux_344。 -/
private def mvPolyAux_344 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) *
      mvPolyAux_353 N (∑ t, ((f t : ℕ) + 1))
end esymmAux_2
section evaluation
open Arithmetic.V.UniformlyEncardCond
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)
/-- 改写后证明乘积恒等式。 -/
private theorem coeffEqUniv {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp
/-- 化简后证明乘积的上界。 -/
private theorem natDegreeLeN_5 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)
/-- 由整数约束推出乘积恒等式。 -/
private theorem mvPolyEqCoeff_8 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_230 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold mvPolyAux_230
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeffEqUniv ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegreeLeN_5 ε).trans_lt (by omega))]
/-- 改写后证明Finset.univ.val.map为零。 -/
private theorem univEqZero_3 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp
/-- 由整数约束推出乘积恒等式。 -/
private theorem mvPolyEqUniv (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_332 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold mvPolyAux_332
  split_ifs with h
  · rw [mvPolyEqCoeff_8, coeffEqUniv ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, univEqZero_3 ε (by omega), mul_zero]
/-- 改写后证明属于antidiagonal。 -/
private theorem hasAntidiagonalEqRange {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]
/-- 整理多项式得和式恒等式。 -/
private theorem polynomialEq_7 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [hasAntidiagonalEqRange] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring
/-- 用归纳法证明乘积恒等式。 -/
private theorem mvPolyEqSum_7 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolyAux_353 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353]
    | succ m =>
      rw [mvPolyAux_353, polynomialEq_7 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvPolyEqUniv]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]
/-- 由整数约束推出expBd恒等式。 -/
private theorem finsuppEqInl (j : Fin N) :
    expBd ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegreeLeN_5 ε; omega)
  rw [expBd, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring
/-- 改写后证明MvPolyAevalCond_6。 -/
private theorem mvPolyAux_312 (E : ℕ) : MvPolyAevalCond_6 E (mvPolyAux_344 N E) := by
  intro S _ ε
  simp only [mvPolyAux_344, map_sum, map_mul, map_prod, map_natCast, mvPolyEqCoeff_8,
    mvPolyEqSum_7, finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
end evaluation
section normLeEval
variable (N : ℕ)
/-- 改写后证明MvPolynomial为零。 -/
private theorem mvPolyEqZero_9 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]
/-- 化简后证明mvPolyAux_230至多为一。 -/
private theorem mvPolyLeOne_9 (j : ℕ) : (mvPolyAux_230 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp
/-- 改写后证明supportCoeff_2至多为一。 -/
private theorem supportCoeffLeOne_4 (j : ℕ) : integerCoeffNorm (mvPolyAux_230 N j) ≤ 1 := by
  unfold mvPolyAux_230
  split_ifs
  · rw [MvPolynomial.X, integerCoeffNormMonomial]
    rfl
  · rw [supportCoeffEqOne_3]
  · simp [integerCoeffNorm]
/-- 化简后证明mvPolyAux_332至多为一。 -/
private theorem mvPolyLeOne_7 (j : ℕ) : (mvPolyAux_332 N j).totalDegree ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact mvPolyLeOne_9 N _
  · simp
/-- 化简后证明supportCoeff_2至多为一。 -/
private theorem supportCoeffLeOne_3 (j : ℕ) : integerCoeffNorm (mvPolyAux_332 N j) ≤ 1 := by
  unfold mvPolyAux_332
  split_ifs
  · exact supportCoeffLeOne_4 N _
  · simp [integerCoeffNorm]
/-- 用归纳法证明mvPolyAux_353的上界。 -/
private theorem mvPolyLeK (k : ℕ) : (mvPolyAux_353 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, mvPolyEqZero_9]
    | succ m =>
      rw [mvPolyAux_353]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvPolyEqZero_9]
        have := mvPolyLeOne_7 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := mvPolyLeOne_7 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega
/-- 用归纳法证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeFactorial (k : ℕ) :
    integerCoeffNorm (mvPolyAux_353 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolyAux_353, supportCoeffEqN]
    | succ m =>
      have hsum : integerCoeffNorm (∑ i ∈ Finset.range m, mvPolyAux_332 N (i + 1) * mvPolyAux_353 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (integerCoeffNormSum _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (supportCoeffBound_14 _ _).trans ?_
        calc integerCoeffNorm (mvPolyAux_332 N (i + 1)) * integerCoeffNorm (mvPolyAux_353 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (supportCoeffLeOne_3 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hOneBound_24 :
          integerCoeffNorm (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_332 N (m + 1)) ≤ m + 1 := by
        refine (supportCoeffBound_14 _ _).trans ?_
        rw [supportCoeffEq_2, supportCoeffEqN]
        simpa using Nat.mul_le_mul_left (m + 1) (supportCoeffLeOne_3 N (m + 1))
      rw [mvPolyAux_353, sub_eq_add_neg]
      refine (supportCoeffBound_13 _ _).trans ?_
      rw [supportCoeffEq_2, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mvPolyLeSupportCoeff {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)).totalDegree ≤ E ∧
      integerCoeffNorm (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolyAux_230 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (supportCoeffLeCard _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvPolyEqZero_9, zero_add]
    exact mvPolyLeOne_9 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (supportCoeffBound_14 _ _).trans ?_
    rw [supportCoeffEqN]
    have := (f t).isLt
    have := supportCoeffLeOne_4 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp
/-- 由整数约束推出mvPolyAux_344的上界。 -/
private theorem mvPolyLeAdd_2 (E : ℕ) :
    (mvPolyAux_344 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvPolyLeSupportCoeff N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvPolyLeK N (∑ t, ((f t : ℕ) + 1))
  omega
/-- 化简后证明supportCoeff_2的上界。 -/
private theorem supportCoeffLeFactorial_2 (E : ℕ) :
    integerCoeffNorm (mvPolyAux_344 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (integerCoeffNormSum _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvPolyLeSupportCoeff N f
  refine (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (supportCoeffLeFactorial N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeFactorial_2 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hKInclusion : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hKInclusion ⊢
  have hc2Core : 2 ≤ c := by omega
  have memComplSingletonIff_2 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2Core hc2Core
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2Core
  have hLogEq_13 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) memComplSingletonIff_2
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hc2Core
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_488 (a b : ℕ) : (b + 2) ^ 5 ≤ arithAux a b := by
  unfold arithAux
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
/-- 由整数约束推出G'的上界。 -/
private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hcastAux x)
    unfold arithAux
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hiterCore := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hiterCore (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h9Aux b
end normLeEval
/-- 选取辅助多项式，用同一增长函数控制总次数以及系数绝对值之和的对数。 -/
theorem HeightResidueShortCoversData.powBoundHnorm : IntermediateFieldSubmMatrixData MvPolyBoundedDegreeCond_5 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (powBoundAux_488 a (N + E)).trans ((hS.1.2 (N + E)).trans (hmonoLeTransLe hS (N + E)))
  obtain ⟨hdegAux, hnorm⟩ := addLeFactorial_2 N E
  refine ⟨mvPolyAux_344 N E, ⟨?_, ?_⟩, mvPolyAux_312 E⟩
  · exact (mvPolyLeAdd_2 N E).trans (hdegAux.trans hG)
  · exact (supportCoeffLeFactorial_2 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))
end Arithmetic.V.SubIffFam
end
end
end

/- P.M22574 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF RMA
namespace RangeMaxCond
/-- 改写后证明积分恒等式。 -/
private theorem iocEqMin {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]
/-- 改写后证明Integrable。 -/
private theorem integrableIoc_2 (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
/-- 用外延性验证和式非负。 -/
private theorem minNonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integrableIoc_2 (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← iocEqMin (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring
/-- 整理多项式得该结论。 -/
private theorem elimRangeMap (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have hbCore : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    hbCore, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring
/-- 由多项式不等式推出属于Finset.range。 -/
private theorem rangeLeMul_8 (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (hb0Aux : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have distBd4 : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := minNonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, hb0Aux])
    rw [elimRangeMap a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero distBd4
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]
/-- 用归纳法证明属于Finset.range。 -/
private theorem rangeEq_103 {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring
/-- 改写后证明差恒等式。 -/
private theorem maxEqMin (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]
variable {A : SmMask}
/-- 改写后证明秩非负。 -/
private theorem stepNonneg (y : A.M.F) (s : ℝ) : 0 ≤ FMS.rank (y.step s) ∧
    FMS.rank (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (FMS.strictrank.monotone le_top).trans_eq ?_⟩
  rw [FMS.rankmass, A.mass]
  simp
/-- 借助单调性证明Monotone。 -/
private theorem monotoneGtStep_2 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    FMS.rank (y.step ((R : ℝ) - j)) :=
  fun _ _ h => FMS.strictrank.monotone (y.anti (by gcongr))
/-- 整理多项式得幂恒等式。 -/
private theorem powEqRange_4 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    radius y.negShift ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (FMS.rank (y.step ((R : ℝ) - j))) (FMS.rank (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.addEqRange
  have norm := hy.powEqRk
  rw [A.mass] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * FMS.rank (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [L2F.pow3 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass),
      rangeEq_103 (monotoneGtStep_2 y R),
    coeff, ← mean, norm]
  ring
end RangeMaxCond
open RangeMaxCond in
/-- 由线性关系推出RangeMaxCond。 -/
theorem mulOneStep : RangeMaxCond := by
  intro A y z R' R hy hz
  have my := hy.addEqRange
  have idealMvPolynomial := hz.addEqRange
  rw [A.mass, mul_one] at my idealMvPolynomial
  have evalEqFderiv := rangeLeMul_8 (fun j => FMS.rank (y.step ((R' : ℝ) - j)))
      (fun i => FMS.rank (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (stepNonneg y _).1) (fun j => (stepNonneg y _).2)
        (fun i => (stepNonneg z _).1)
    (fun i => (stepNonneg z _).2) (valNN y.negShift) (valNN z.negShift) (powEqRange_4 hy)
        (powEqRange_4 hz)
  simp only [maxEqMin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← idealMvPolynomial] at evalEqFderiv
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [evalEqFderiv]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField
/-- 逐点定义matrixAux_189。 -/
private abbrev matrixAux_189 {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c
/-- 用外延性验证乘积恒等式。 -/
private theorem scalarMatrixMul {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a * b) =
    matrixAux_189 a * matrixAux_189 b := by
  ext i j
  simp [Matrix.mul_apply]
/-- 用外延性验证和式恒等式。 -/
private theorem matrixEq_791 {R : Type} [CommRing R] (a b : R) : matrixAux_189 (a + b) =
    matrixAux_189 a + matrixAux_189 b := by
  ext i j
  simp
/-- 改写后证明A.B.op的上界。 -/
private theorem scalarOperatorMonotone (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.psIdl)
    {S S' : (A.natNeEval2 ℓ).T.toSMS.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 用外延性验证A.B.op的上界。 -/
private theorem scalarImageLeRealization (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 c) (A.B.realize ℓ U) ≤ A.B.realize ℓ U := by
  refine (A.B.matrixSub_2 ℓ _ U).trans ((A.B.realize ℓ).mono ?_)
  have e : mvPolyFractionRing (matrixAux_189 c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (SMS.Sub.matLeS _ _ U).trans (SMS.Sub.matEqS U).le
/-- 改写后证明A.B.realize恒等式。 -/
private theorem grpOverEq_29 (A : SmMask) (ℓ : Nat.Primes) : A.B.realize ℓ (⊤ : A.M.Sub Unit) =
    (A.natNeEval2 ℓ).T.o := by
  rw [A.B.realize_eq_pl]
  exact (A.natNeEval2 ℓ).subE2
/-- 改写后证明A.B.realize的上界。 -/
private theorem realizationLeOrigin (A : SmMask) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.realize ℓ U ≤
    (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact (A.B.realize ℓ).mono le_top
/-- 改写后证明A.B.op的上界。 -/
private theorem scalarImageOriginLeOrigin (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) :
    A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ (A.natNeEval2 ℓ).T.o := by
  rw [← grpOverEq_29 A ℓ]
  exact scalarImageLeRealization A ℓ c ⊤
/-- 用外延性验证A.B.op恒等式。 -/
private theorem matrixEqGrpOver (A : SmMask) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.realize ℓ U) = A.B.realize ℓ U := by
  have e : matrixAux_189 (m : A.psIdl) = matZ A.psIdl ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.realize ℓ U ∈ (A.natNeEval2 ℓ).T.C Unit := (A.B.isPurerank ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have hvAux : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrixAux_101, A.B.map_smul_eq_scale_padicValInt ℓ _ hC _ hm0, hvAux, Nat.cast_zero]
  exact CSys.sId hC
/-- 验证A.B.op的上界。 -/
private theorem matrixBound_173 (A : SmMask) (ℓ : Nat.Primes) (c : A.psIdl) {S : (A.natNeEval2 ℓ).T.toSMS.Sub Unit}
    (h : S ≤ (A.natNeEval2 ℓ).T.o) : A.B.op ℓ (matrixAux_189 c) S ≤ A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o :=
  scalarOperatorMonotone A ℓ _ h
/-- 逐步推得A.B.realize的上界。 -/
private theorem grpOverBound_16 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.realize ℓ U ≤ (A.B.realize ℓ U ⊓ Y) ⊔ (A.B.realize ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.psIdl) (W : (A.natNeEval2 ℓ).T.toSMS.Sub Unit), A.B.op ℓ (matrixAux_189 c) (A.natNeEval2 ℓ).T.o ≤ W →
      A.B.op ℓ (matrixAux_189 (d * c)) (A.B.realize ℓ U) ≤ A.B.realize ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (scalarImageLeRealization A ℓ _ U) ?_
    rw [mul_comm, scalarMatrixMul, A.B.op_mul]
    exact (matrixBound_173 A ℓ c ((scalarImageLeRealization A ℓ d U).trans (realizationLeOrigin A ℓ U))).trans hW
  calc A.B.realize ℓ U = A.B.op ℓ (matrixAux_189 (m : A.psIdl)) (A.B.realize ℓ U) := (matrixEqGrpOver A ℓ m hm U).symm
    _ = A.B.op ℓ (matrixAux_189 (x * α) + matrixAux_189 (y * β)) (A.B.realize ℓ U) := by rw [← matrixEq_791, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z hZImpl))
/-- 改写后证明和式恒等式。 -/
private theorem relEq_81 (A : SmMask) (ℓ : Nat.Primes) (α β : A.psIdl) (hαβ : ArithAllDegreesFormCond_45 ℓ α β)
    (Y Z : (A.natNeEval2 ℓ).T.toSMS.Sub Unit) (hY : A.B.op ℓ (matrixAux_189 α) (A.natNeEval2 ℓ).T.o ≤ Y)
    (hZImpl : A.B.op ℓ (matrixAux_189 β) (A.natNeEval2 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) Y + (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) Z =
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (Y ⊓ Z) := by
  have val_sup_add_val_inf := (A.natNeEval2 ℓ).T.rel5 (A := A.B.realize ℓ U) (B := A.B.realize ℓ U)
      (a := A.B.realize ℓ U ⊓ Y)
    (b := A.B.realize ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.natNeEval2 ℓ).T.rel_inf, (A.natNeEval2 ℓ).T.rel_inf, sup_idem, inf_idem,
    (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (grpOverBound_16 A ℓ α β hαβ Y Z hY hZImpl U), zero_add] at val_sup_add_val_inf
  rw [val_sup_add_val_inf, ← (A.natNeEval2 ℓ).T.rel_inf (A.B.realize ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]
/-- 整理多项式得该结论。 -/
private theorem hmPrime {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : ArithAllDegreesFormCond_45 ℓ a b)
    (hc : ArithAllDegreesFormCond_45 ℓ a c) : ArithAllDegreesFormCond_45 ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring
/-- 化简后证明该结论。 -/
private theorem oneLtNe {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : ArithAllDegreesFormCond_45 ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩
/-- 用归纳法证明PrimesSubCond_8。 -/
theorem relGrpOver_8 : PrimesSubCond_8 := by
  intro A ℓ k a Y X U hcoAux hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (Y v) =
      (A.natNeEval2 ℓ).T.rel (A.B.realize ℓ U) (s.inf Y) ∧ A.B.op ℓ (matrixAux_189 (∏ v ∈ s, a v)) (A.natNeEval2 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_top], le_top⟩
    | insert v s hvAux ih =>
      have hcop : ArithAllDegreesFormCond_45 ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => hmPrime ℓ) (oneLtNe ℓ _)
          fun w hw => hcoAux (fun e => hvAux (e ▸ hw))
      rw [Finset.sum_insert hvAux, Finset.inf_insert, Finset.prod_insert hvAux, ih.1]
      refine ⟨relEq_81 A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [scalarMatrixMul, A.B.op_mul]
        exact (scalarOperatorMonotone A ℓ _ (scalarImageOriginLeOrigin A ℓ _)).trans (hY v).1
      · rw [mul_comm, scalarMatrixMul, A.B.op_mul]
        exact (scalarOperatorMonotone A ℓ _ (scalarImageOriginLeOrigin A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.natNeEval2 ℓ).T.relBd _ (Finset.le_inf fun v _ => (hY v).2)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF
namespace MatrixCond_38
/-- 按条件分段定义matrixAux_632。 -/
def matrixAux_632 {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0
/-- 化简后证明乘积恒等式。 -/
theorem suppEqSucc {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * BinFm.linMat α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, BinFm.linMat, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end MatrixCond_38
open MatrixCond_38 in
/-- 分情形证明MatrixCond_38。 -/
theorem matrixCond_33 : MatrixCond_38 := by
  intro R _ s Q e
  refine ⟨matrixAux_632 s Q e, ?_, ?_⟩
  · ext i k
    rw [suppEqSucc]
    simp only [matrixAux_632, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hNeA, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have hNeA : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hNeA]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [matrixAux_632, ite_eq_left h]⟩
    · exact Or.inl (by simp only [matrixAux_632, ite_eq_right h])
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M54815 -/
/- 把剩余几何实现为模，并追踪作用与纤维。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
namespace PrimeMatrixCond_8
section FinsuppWt
variable {A : Type} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]
/-- 要求Matrix恒等式。 -/
def MatrixCond_33 (s : Finset A) (g : Matrix A A R) : Prop := ∀ i ∉ s, ∀ j, g i j = (1 : Matrix A A R) i j
/-- 由hmul推出该结论。 -/
private lemma matrixMulAssoc {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (Matrix.transvection a b c * g)) :
        Q g := by
  have := hmul _ _ (hT a b (-c) hab) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this
/-- 由hmul推出该结论。 -/
private lemma matrixMulAssoc_3 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (g * Matrix.transvection a b c)) :
        Q g := by
  have := hmul _ _ h (hT a b (-c) hab)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this
/-- 改写后证明MatrixCond_33。 -/
private lemma matrixCondMatrix_3 {s : Finset A} {g : Matrix A A R} (hg : MatrixCond_33 s g) {a : A}
    (ha : a ∈ s)
    (b : A) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j
/-- 化简后证明乘积恒等式。 -/
private lemma matrixEqDet_2 {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 化简后证明乘积恒等式。 -/
private lemma matrixEqDet {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]
/-- 用外延性验证乘积恒等式。 -/
private lemma matrixEq_380 {a b : A} (hab : a ≠ b) {d e : R}
    (hde : d * e = 1) (y : R) :
    Matrix.diagonal (Function.update 1 a d) * Matrix.transvection a b y * Matrix.diagonal
        (Function.update 1 a e) =
      Matrix.transvection a b (d * y) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Function.update_apply,
    Pi.one_apply]
  split_ifs <;> grind
/-- 用归纳法证明该结论。 -/
private lemma matrixIsUnit_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → i ∉ t → g i k = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk h0 => H g hg hd hk fun i hi => h0 i hi (Finset.notMem_empty i)
  | insert i t hitAux ih =>
    intro g hg hd hk h0
    by_cases hz : i = k ∨ g i k = 0
    · refine ih g hg hd hk fun j hj hjtCore => ?_
      by_cases hji : j = i
      · subst hji; exact hz.resolve_left hj
      · exact h0 j hj (by simp [hji, hjtCore])
    push Not at hz
    have hmem : i ∈ insert k s := by
      by_contra hi
      exact hz.2 (by rw [hg i hi k, Matrix.one_apply_ne hz.1])
    apply matrixMulAssoc hT hmul hz.1 (-(g i k * Ring.inverse u))
    refine ih _ (matrixCondMatrix_3 hg hmem _ _) (by rw [matrixEqDet_2 hz.1, hd]) ?_ ?_
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hz.1), hk]
    · intro j hj hjtCore
      by_cases hji : j = i
      · subst hji
        rw [Matrix.transvection_mul_apply_same, hk, neg_mul, mul_assoc,
            Ring.inverse_mul_cancel _ hu, mul_one,
          (add_neg_cancel)]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hji]
        exact h0 j hj (by simp [hji, hjtCore])
/-- 用归纳法证明该结论。 -/
private lemma matrixMatrixCond {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
        (∀ i, i ≠ k → g i k = 0) →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk hc h0 => H g hg hd hk hc fun j hj =>
               h0 j hj (Finset.notMem_empty j)
  | insert j t hjtCore ih =>
    intro g hg hd hk hc h0
    by_cases hz : j = k
    · refine ih g hg hd hk hc fun l hl hlt => h0 l hl (by simp [hlt, hz ▸ hl])
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz) (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b =
        g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    have mulLeAdd : ∀ i, i ≠ k → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i j =
        g i j := by
      intro i hi
      rw [Matrix.mul_transvection_apply_same, hc i hi, mul_zero, add_zero]
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz), hd])
        (by rw [hcol _ _ (Ne.symm hz), hk])
      (fun i hi => by rw [hcol _ _ (Ne.symm hz), hc i hi]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
      by_cases hb : b = j
      · subst hb; rw [mulLeAdd i hik]; exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hk, neg_mul, mul_right_comm,
            Ring.inverse_mul_cancel _ hu,
          one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])
/-- 分情形证明MatrixCond_33。 -/
private lemma matrixCond_35 {k : A} {s : Finset A} {u : R} (hs : s.Nonempty → u = 1)
    (g : Matrix A A R)
    (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hk : g k k = u) (hr : ∀ j, j ≠ k → g k j = 0) :
    MatrixCond_33 s g := by
  have hu : u = 1 := by
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have hdiag : g = Matrix.diagonal (Function.update 1 k u) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [hk]
          · simp [hr j hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · rw [hg i (by simpa using hi) j]
          by_cases hj : i = j
          · subst hj; simp [hi]
          · simp [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hd
      simpa using hd
    · exact hs hNeA
  intro i hi j
  by_cases hik : i = k
  · subst hik
    by_cases hj : j = i
    · subst hj; rw [hk, hu, Matrix.one_apply_eq]
    · rw [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
  · exact hg i (by simp [hik, hi]) j
/-- 改写后证明该结论。 -/
private lemma eqEmptyOrNonemptyAbsurd {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} (mul8 : k ∉ s)
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) →
        (s.Nonempty → g k k = 1) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) (hu : IsUnit (g k k)) :
        Q g := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · exact H g hg hd hu fun h => absurd hs h.ne_empty
  have hjk : j ≠ k := fun h => mul8 (h ▸ hj)
  have hjm : j ∈ insert k s := Finset.mem_insert_of_mem hj
  apply matrixMulAssoc hT hmul hjk ((1 - g j k) * Ring.inverse (g k k))
  set g₁ := Matrix.transvection j k ((1 - g j k) * Ring.inverse (g k k)) * g with hg₁
  have hMatrixEq_62 : g₁ k k = g k k := Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hjk) _ _
  have hTransvection : g₁ j k = 1 := by
    rw [hg₁, Matrix.transvection_mul_apply_same, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
      (add_sub_cancel)]
  apply matrixMulAssoc hT hmul (Ne.symm hjk) (1 - g₁ k k)
  have h₂ : (Matrix.transvection k j (1 - g₁ k k) * g₁) k k = 1 := by
    rw [Matrix.transvection_mul_apply_same, hTransvection, mul_one, add_sub_cancel]
  refine H _ (matrixCondMatrix_3 (matrixCondMatrix_3 hg hjm _ _)
      (Finset.mem_insert_self k s) _ _)
    (by rw [matrixEqDet_2 (Ne.symm hjk), matrixEqDet_2 hjk, hd])
        (by rw [h₂]; exact isUnit_one)
    fun _ => h₂
variable {K : Type*} [Field K]
/-- 用反证法证明该结论。 -/
private lemma pushNotAux_4 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : A} {s : Finset A}
    (H : ∀ g : Matrix A A R, MatrixCond_33 (insert k s) g → g.det = 1 → IsUnit (g k k) → Q g)
    (g : Matrix A A R) (hg : MatrixCond_33 (insert k s) g) (hd : g.det = 1) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [hd, map_one, Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simpa using h i)] at h1
    exact one_ne_zero h1
  by_cases hkkCore : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkCore)
    have hmem : i ∈ insert k s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    apply matrixMulAssoc hT hmul (Ne.symm hik) 1
    refine H _ (matrixCondMatrix_3 hg (Finset.mem_insert_self k s) _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik), hd]) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkCore, one_mul, zero_add]
    exact hi
  · exact H g hg hd (hφ _ hkkCore)
/-- 用归纳法证明该结论。 -/
theorem matrixMatrixCond_2 {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (h1 : Q 1)
    (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) (g : Matrix A A R) (hd : g.det = 1) : Q g := by
  suffices ∀ s : Finset A, ∀ g : Matrix A A R, MatrixCond_33 s g → g.det = 1 → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
    exact this ▸ h1
  | insert k s mul8 ih =>
    refine pushNotAux_4 hT hmul φ hφ (eqEmptyOrNonemptyAbsurd hT hmul mul8 fun g hg hd hu hs => ?_)
    refine matrixIsUnit_2 hT hmul hu (fun g hg hd hk hc => ?_) Finset.univ g hg hd rfl
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    refine matrixMatrixCond hT hmul hu (fun g hg hd hk hc hr => ?_) Finset.univ g hg hd hk hc
        (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    exact ih g (matrixCond_35 (fun h => hk ▸ hs h) g hg hd hk hr) hd
end FinsuppWt
section Witt
variable {p : ℕ} [Fact p.Prime]
/-- 分情形证明所需的z存在。 -/
private lemma xEqWittVector_2 (x : WittField p) :
    ∃ z : WittField p, x = WittVector.teichmuller p (x.coeff 0) + (p : WittField p) * z := by
  by_cases h0 : x - WittVector.teichmuller p (x.coeff 0) = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp h0⟩
  obtain ⟨m, b, hb, hdb⟩ := WittVector.exists_eq_pow_p_mul _ h0
  have hc : (x - WittVector.teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero (x - WittVector.teichmuller p (x.coeff 0))
        (WittVector.teichmuller p (x.coeff 0))
    rw [sub_add_cancel, WittVector.teichmuller_coeff_zero] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rcases m with _ | m
  · rw [hdb, pow_zero, one_mul] at hc
    exact absurd hc hb
  · refine ⟨(p : WittField p) ^ m * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', ← hdb, add_sub_cancel]
variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A (WittField p) → Prop}
/-- 用归纳法证明Matrix.transvection。 -/
theorem matrixTransvection_4 (hZImpl : ∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : WittField p)))
    (hD : ∀ a (t : (PFC p)ˣ), Q (Matrix.diagonal
        (Function.update 1 a (WittVector.teichmuller p (t : PFC p)))))
    (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (hcong : ∀ g h, (∀ a b, (p : WittField p) ^ n ∣ g a b - h a b) → Q g → Q h) {a b : A} (hab : a ≠ b)
    (x : WittField p) :
    Q (Matrix.transvection a b x) := by
  have hzeroA : Q (Matrix.transvection a b 0) := by rw [Matrix.transvection_zero]; exact h1
  have haddAux : ∀ x y, Q (Matrix.transvection a b x) → Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (x + y)) := fun x y hx hy => by
    rw [← Matrix.transvection_mul_transvection_same _ _ hab]; exact hmul _ _ hx hy
  have hnatCore : ∀ (k : ℕ) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (k * y)) := by
    intro k y hy
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact hzeroA
    | succ k ih => rw [Nat.cast_succ, add_one_mul]; exact haddAux _ _ ih hy
  have hWittVectorEq_3 : ∀ (t : PFC p) y, Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (WittVector.teichmuller p t * y)) := by
    intro t y hy
    by_cases ht : t = 0
    · rw [ht, WittVector.teichmuller_zero, zero_mul]; exact hzeroA
    have hinv : WittVector.teichmuller p ((Units.mk0 t ht : (PFC p)ˣ) : PFC p) *
        WittVector.teichmuller p (((Units.mk0 t ht)⁻¹ : (PFC p)ˣ) : PFC p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have key := matrixEq_380 hab hinv y
    simp only [Units.val_mk0] at key
    rw [← key]
    exact hmul _ _ (hmul _ _ (hD a (Units.mk0 t ht)) hy) (hD a _)
  have honeA : Q (Matrix.transvection a b 1) := by simpa using hZImpl a b 1 hab
  have orderTopAux_2 : ∀ (k : ℕ) (x : WittField p), ∃ y, Q (Matrix.transvection a b y) ∧
      (p : WittField p) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, hzeroA, by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := xEqWittVector_2 x
      obtain ⟨y, hy, hzy⟩ := ih z
      refine ⟨WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittField p) * y,
          haddAux _ _ (hWittVectorEq_3 _ _ honeA) (hnatCore p y hy), ?_⟩
      have hxy : x - (WittVector.teichmuller p (x.coeff 0) * 1 + (p : WittField p) * y) =
          (p : WittField p) * (z - y) := by
        rw [mul_one]; nth_rewrite 1 [hz]; ring
      rw [hxy, pow_succ']
      exact mul_dvd_mul_left _ hzy
  obtain ⟨y, hy, hxy⟩ := orderTopAux_2 n x
  refine hcong _ _ (fun i j => ?_) hy
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]; exact dvd_sub_comm.mp hxy
  · rw [sub_self]; exact dvd_zero _
end Witt
end PrimeMatrixCond_8
open PrimeMatrixCond_8 in
/-- 由hZImpl推出PrimeMatrixCond_8。 -/
theorem hcongMatrix : PrimeMatrixCond_8 := by
  intro p _ n A _ _ Q hZImpl hD h1 hmul hcong
  have hT : ∀ a b (x : WittField p), a ≠ b → Q (Matrix.transvection a b x) :=
    fun a b x hab => matrixTransvection_4 hZImpl hD h1 hmul hcong hab x
  exact ⟨hT, fun g hg => matrixMatrixCond_2 hT h1 hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) g hg⟩
end Arithmetic.AllDegreesForm
end
end
