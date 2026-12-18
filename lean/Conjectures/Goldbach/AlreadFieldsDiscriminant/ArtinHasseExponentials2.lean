import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ShearFamilies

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

/- P.M84160 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamilyCore
open APF.ResGeo (PFC ResGG)
section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 要求幂恒等式。 -/
def AlgebraMapDefsCond (D : ℕ) (x : inrE dep → WittField p) (y : ι → WittField p) : Prop :=
  ∀ β : inrE dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)
/-- 要求constantCoeff恒等式。 -/
def MvPolyConstantCoeffCond (π : ∀ N : ℝ, psIdl (PFC p) dep →ₗ[PFC p] DualCarrier p dep (PFC p) N) (e : psIdl (PFC p) dep) (y : ι → WittField p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((smDep10 p dep (PFC p) (valLtOne2 T) θ).map (LinearMap.mulLeft (PFC p) e)).map (π N) =
      natEqPoly p dep (PFC p) N (smDep4 dep (PFC p) y (valLtOne2 T) θ)
/-- 要求所需的J存在。 -/
def MatrixValueZModIntCastData {A : Type} [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A)
    (ϱ : psIdl (PFC p) dep →ₐ[PFC p] A) (e : psIdl (PFC p) dep) (x : inrE dep → WittField p) : Prop :=
  ∃ J ∈ iteratedPreimage p (PFC p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ iteratedPreimage p (PFC p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra
/-- 要求所需的π存在。 -/
def PrimeDepCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → WittField p) → psIdl (PFC p) dep, DepSurjDep p dep (PFC p) π e ∧ (∀ y, MvPolyConstantCoeffCond π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A), SmBd p (PFC p) t →
      (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) →
      ∃ ϱ ν, Lift p (PFC p) D t e ϱ ν ∧ ∀ x y, AlgebraMapDefsCond D x y → MatrixValueZModIntCastData D t ϱ (χ y) x
/-- 要求所需的m存在。 -/
def PrimeSubfieldCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω j κ) (P : BindD), P.SrLam j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : SACell X D c,
    ∃ m : distLeAdd X P D, ∀ (x : B → WittField p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β) → (m.a.G.midFldGt {d}).sub3 (idealSpan m.a.T x) ≤ m.lift (Y a)
section PrimeDepDepthDepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 汇集len、move等数据。 -/
structure SubLenAevalEqDepData (y : ι → WittField S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FMS.rank (S.X.M S.P ⊓ Y a ⊔ S.X.psIdl S.P) = FMS.rank (S.X.M S.P ⊓ S.X.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ S.X.psIdl S.P)
  move : ∃ (x : inrE dep → WittField S.p) (e : psIdl (PFC S.p) dep), MvPolyConstantCoeffCond S.h.π e y ∧ MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y a)
/-- 要求evalEqZero3等条件至少一项成立。 -/
def ExpAlgebraMapCond (Z : S.Ω.Sub Unit) (b : Submodule (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (evalEqZero3 dep T).Nonempty ∧ SubLenAevalEqDepData S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P ∧
    b = natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ)) ∨ S.Pair Z b
end PrimeDepDepthDepData
/-- 要求基数的上界。 -/
def DepDepCondCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ y T Y θ, (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData S y T Y →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
      (S.subDep t (natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ))) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求维数的上界。 -/
def DepDepCondCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (maxAux_15 (sgEval dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) → (y.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (finrankAux (x.eval b) (y.eval b) /
      Module.finrank (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 要求求值恒等式。 -/
def PrimeNeZeroCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) (Z' : A' → MSS → ZMod (p ^ n))
  (w' : G.mat2 dep → A' → WittField p) (x : sm6 (G.DepTight dep (ι → WittField p))), FibreTransport ζ ξ κ l → LocU (fun ω α => Z α ω) →
    OrthonormalCond (Matrix.of w) → LocU (fun ω α => Z' α ω) → OrthonormalCond (Matrix.of w') →
    RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ Z' w' σ))
/-- 要求所需的d存在。 -/
def PrimeNeZeroCond_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (s : Finset (ι → WittField p)), p ≠ 2 → (∀ i, dep i ≤ n) → FibreTransport ζ ξ κ l → LocU (fun ω α => E α ω) →
    ∃ (d : CardSubMemH ζ κ (fIff dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : SACell d.midMem D c, ∀ y ∈ s, ∀ x, AlgebraMapDefsCond D x y →
      ∀ (T : Finset (inrE dep)) (a : ℝ), (d.midMem.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤
        subAux_29 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), eval3 T, 0, a - c / (p : ℝ) ^ D⟩
/-- 要求DepDepCondCond_8。 -/
def ComparisonConstantDiagonalCond : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_8
/-- 要求DepDepCondCond_5。 -/
def ComparisonConstantDiagonalCond_2 : Prop := DepDepCondCond_6 → DepDepCondCond_8 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepDepCondCond_5
/-- 要求DepCardCond_3。 -/
def ArithCond_53 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepDepCondCond_5 →
  DepCardCond_3 comparisonConstantDiagonalCore
end Arithmetic.AllDegreesForm
end
end

/- P.M00784 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
/-- 逐点定义valuationDistinct_6。 -/
def valuationDistinct_6 : G.mat2 dep → G.mat2 dep → WittField p := fun α => Pi.single α 1
variable {dep p} [NeZero p] {W : ResGG p} {n : ℕ}
/-- 组合各分量定义subAux_105。 -/
def subAux_105 (ξ : SubmZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (z : ι → WittField p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  subAux_29 ξ E (valuationDistinct_6 dep p) 1 ⟨z, eval3 (evalEqZero3 dep T), 0, a⟩
end Frame
section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 要求v₀的上界。 -/
def PrimeNeZeroCond_85 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) {V : Type}
    (y : V → ι → WittField p), FibreTransport ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → OrthonormalCond (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ Z w σ s * evalSubmSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s
/-- 要求v₀的上界。 -/
def PrimeNeZeroCond_88 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.mat2 dep → MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → WittField p), FibreTransport ζ ξ (σ ^ 2) l →
    LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ relDep_2 ξ E (valuationDistinct_6 dep p) σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) →
      x'.ForAllA (IhCases.SrLam k) → saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ E (valuationDistinct_6 dep p) σ s * evalSubmSubfield p dep (s.N * σ) y x x'| ≤
        1 / k * relDep_2 ξ E (valuationDistinct_6 dep p) σ s
end Constants
/-- 要求PrimeNeZeroCond_85。 -/
def DepConstantFamilyCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamilyCore.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamilyCore.maxAux_15 (E.ConstantFamilyCore.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_85 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
/-- 要求PrimeNeZeroCond_88。 -/
def DepConstantFamilyCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamilyCore.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamilyCore.maxAux_15 (E.ConstantFamilyCore.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_88 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M02549 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo FMS SMS
namespace PrimeSubfieldCond_20
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
omit [Fintype B] [DecidableEq B] in
/-- 由fst推出Measurable。 -/
private theorem measurableGt_25 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst
/-- 分情形证明X.algIndepEqZero的上界。 -/
private theorem cellBd2 (X : MatZeroLocus p Ω j κ) (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.C.cellBd (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]
variable (p) in
/-- 由mvPEqZero构造subringAux_68。 -/
private def subringAux_68 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) :=
  {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}
omit [DecidableEq B] [Fact p.Prime] in
/-- 由Measurable推出MeasurableSet。 -/
private theorem measurableSetSubring_10 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (subringAux_68 p P D H) := by
  have m : Measurable (MatZeroLocus.mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurableGt_25 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
variable (p B) in
/-- 逐点定义piFinsetRange_4。 -/
private def piFinsetRange_4 (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)
omit [Fact p.Prime] in
/-- 由线性关系推出属于subringAux_68。 -/
private theorem subringMembership_88 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) :
    ω ∈ subringAux_68 p P D (piFinsetRange_4 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (MatZeroLocus.mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, MatZeroLocus.mvPEqZero]
    omega
  · have := normLeEval β
    simp only [MatZeroLocus.mvPEqZero]
    omega
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
/-- 由线性关系推出幂小于一。 -/
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]
omit [Fintype B] [DecidableEq B] in
/-- 清分母后证明幂的上界。 -/
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (WittGeo.comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [WittGeo.comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l
omit [Fintype B] [DecidableEq B] in
/-- 清分母后证明差的上界。 -/
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - WittGeo.comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : WittGeo.comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : WittGeo.comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [WittGeo.comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]
section Lift
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
/-- 改写后证明Monotone。 -/
private theorem monotoneLift : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]
omit [Fintype B] in
/-- 改写后证明g.lift恒等式。 -/
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end Lift
/-- 由线性关系推出秩至多为一。 -/
private theorem oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith
/-- 化简后证明degNeEval恒等式。 -/
private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [WittGeo.degNeEval, WittGeo.eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]
section Window
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))
omit [DecidableEq B] [Fact p.Prime] in
/-- 改写后证明MeasurableSet。 -/
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const
include hw
/-- 由hw推出w.G.midFldGt的上界。 -/
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : subringAux_68 p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (cellBd2 X P (measurableSetSubring_10 P D H) hF h)
/-- 由g.liftBd推出g.a.G.midFldGt的上界。 -/
private theorem maxBound_3 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (monotoneLift g (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩
/-- 改写后证明g.lift的上界。 -/
private theorem liftLeSub (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine cellBd2 X P hE (measurableSetSubring_10 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := subringMembership_88 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (monotoneLift g cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩
/-- 用反证法证明WittGeo.comapA的上界。 -/
private theorem addBound_510 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    WittGeo.comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := maxBound_3 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, liftEqSucc g, le_bot_iff, WittGeo.SASupp.midFldGt, WittGeo.SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this
/-- 由多项式不等式推出g.a.G.midFldGt的上界。 -/
private theorem idealSpanLeLift_4 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (x : WCP.Pt p B (midCl p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T x) ≤ g.lift (X.algIndepEqZero P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - WittGeo.comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ WittGeo.comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (monotoneLift g ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]
/-- 改写后证明g.a.G.midFldGt的上界。 -/
private theorem idealSpanLeLift_3 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  exact idealSpanLeLift_4 g hw u hc hU _ hT (u.pt z T) d a ha
end Window
end PrimeSubfieldCond_20
open PrimeSubfieldCond_20 in
/-- 由多项式不等式推出PrimeSubfieldCond_20。 -/
theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := (monotoneLift g).comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [oneBound_117 X P S]
    top := addBound_510 g hw (boundedDegree_140.trans pow)
    liftBound_2 := maxBound_3 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeSub g hw (boundedDegree_140.trans pow)
    move := idealSpanLeLift_3 g hw u (hComputableGt.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact idealSpanLeLift_4 g hw u (hComputableGt.trans pow) hU x hT hY d a ha
end Arithmetic.AllDegreesForm
end
end

/- P.M04605 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo Arithmetic.E.ConstantFamilyCore
open FMS SMS
open APF.ResGeo (PFC)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ResidueParameter dep)
/-- 由线性关系推出乘积的上界。 -/
private theorem depMvPoly_5 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WCP.inrE dep → WittField S.p) (T : Finset ι)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤
      θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3 (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubm_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homMove _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (ProbabilityMono.castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [ProbabilityMono.comapEq_17 S d w β, (ProbabilityMono.powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, ProbabilityMono.elimInrE] at ha
  simp only [← ProbabilityMono.aevalEqEq_32, ProbabilityMono.evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
/-- 改写后证明基数的上界。 -/
private theorem depLeLift_2 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WCP.inrE dep → WittField S.p} {e : WCP.psIdl (PFC S.p) dep}
    (T : Finset ι) (θ : ℝ) (htrAux : MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map (LinearMap.mulLeft (midCl S.p) e) ≤
      ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (ProbabilityMono.mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := htrAux
  have main := (depMvPoly_5 S h x T homMove ha hJA).trans (ProbabilityMono.liftBound_6 _)
  have small := (ProbabilityMono.logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
/-- 改写后证明基数的上界。 -/
private theorem depBound_27 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) {y : ι → WittField S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y) (θ : ℝ) :
    S.subDep t (WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ))) ≤
      S.existsAlgebraicIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) := by
  obtain ⟨x, e, real21, tr, mv⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe]
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ le_sup_right (depLeLift_2 S h T θ tr mv hφ)
/-- 改写后证明WCP.natEqPoly的上界。 -/
private theorem depBound_29 {y : ι → WittField S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ) ≤
      WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ') := by
  obtain ⟨x, e, real21, -⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe, ← real21.2 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))
/-- 用外延性验证维数恒等式。 -/
private theorem finrankEqDep_6 (y : ι → WittField S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (WCP.natEqPoly S.p dep (PFC S.p) S.P.N
        (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ)) : ℝ) =
      ProbabilityMono.logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [WCP.finrankEqDep, ProbabilityMono.logLeRk]
  simp only [ProbabilityMono.aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ))
    (Set.ext fun a => (ProbabilityMono.ptsIff S _ θ a).symm)
/-- 由线性关系推出基数的上界。 -/
private theorem depBound_28 {y : ι → WittField S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    (θ : ℝ) : rank (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) - rank (S.X.psIdl S.P) ≤
      (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalCond (fun β => eval3 (evalEqZero3 dep T) β)
        (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
/-- 由线性关系推出该结论。 -/
theorem depWide_2 : ComparisonConstantDiagonalCond := by
  intro depAux_140 encardBoundDep encardBd2 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := ProbabilityMono.submGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  set Z := S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P with hZImpl
  set b := fun c : ℝ => WCP.natEqPoly S.p dep (PFC S.p) S.P.N
    (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) c) with hb
  have below : S.subDep t (b θ') ≤ S.existsAlgebraicIndepOnInjective t Z := depBound_27 S h hY θ
  have hIioE : S.subDep t (b θ') ≤ S.subDep t (b θ) :=
    ProbabilityMono.leRflSubmLe S t (depBound_29 S hY (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t (b θ')) (S.subDep t (b θ))
  rw [RLat.supInfCommEq _ (S.subDep t (b θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, hb, finrankEqDep_6] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.interSubsetLeftEventuallyLELe))).2
  have szZMod := depBound_28 S hY θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, Arithmetic.E.ConstantFamilyCore.sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
end Arithmetic.AllDegreesForm
end
end

/- P.M64578 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamilyCore Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section TruncCarrier
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 逐点定义matrixMatrix_11。 -/
def matrixMatrix_11 (dep : ι → ℕ) (y : ι → WittField p) : Matrix (G.mat2 dep) (G.mat2 dep) (WittField p) :=
  Matrix.of (G.rkE dep y fun a => Pi.single a 1)
/-- 逐点定义matrixDep_12。 -/
def matrixDep_12 (dep : ι → ℕ) : G.mat2 dep → G.mat2 dep → WittField p := fun a => Pi.single a 1
end TruncCarrier
/-- 要求OrthonormalCond等条件同时成立。 -/
def PrimeNeZeroCond_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittField p) (w : G.mat2 dep → A → WittField p),
    OrthonormalCond (matrixMatrix_11 dep y) ∧ Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w
/-- 要求Tendsto。 -/
def SubmTendstoCond_2 : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f : α → L2F L) (b : α → ℝ),
  Tendsto (fun ε => RLat.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (RLat.val (x.eval fun a => (f a).step (b a))))
/-- 要求求值恒等式。 -/
def SubmLatticeHomCond : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f g : α → L2F L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, RLat.val (Θ u) = RLat.val u) ∧
    x.ForAllA fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  RLat.val (x.eval fun a => (f a).step (b a)) = RLat.val (x.eval fun a => (g a).step (b a))
/-- 要求所需的E存在。 -/
def PrimeNeZeroCond_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittField p))),
    FibreTransport ζ ξ κ l → LocU (fun ω α => Z α ω) → OrthonormalCond (Matrix.of w) →
    ∃ E : G.mat2 dep → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧
      RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ))
/-- 要求求值恒等式。 -/
def PrimeNeZeroCond_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.mat2 dep → MSS → ZMod (p ^ n)) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittField p))),
    FibreTransport ζ ξ κ l → LocU (fun ω α => E α ω) → LocU (fun ω α => E' α ω) →
    RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) = RLat.val (x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ))
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M08118 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF APF.PPM
/-- 用归纳法证明求值的上界。 -/
private theorem evalBd7 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : sm6 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy
/-- 由线性关系推出并的上界。 -/
private theorem subLeAdd_21 {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (inf_le_inf h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']
/-- 由线性关系推出交的上界。 -/
private theorem subLeAdd {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (sup_le_sup h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']
/-- 由线性关系推出Tendsto。 -/
private theorem tendstoGt_40 {L : Type*} [Lattice L] [RLat L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (minimalPeriodA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hvAux : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hupAux := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hvAux.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hupAux
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupAux ?_ ?_
  · filter_upwards [minimalPeriodA, hv₀] with ε h h' using RLat.strictMonotoneLe (mono h h')
  · filter_upwards [minimalPeriodA, hv₀] with ε h h'
    linarith [bound h h']
/-- 由线性关系推出Tendsto。 -/
private theorem tendstoGtStep_16 {L : Type*} [CRL L] (y : L2F L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hIsGLBEqBy : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CRL.isGLBGt (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (RLat.strictMonotoneLe (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hIsGLBEqBy.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (RLat.strictMonotoneLe (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt
/-- 用归纳法证明SubmTendstoCond_2。 -/
theorem lowEval : SubmTendstoCond_2 := by
  intro α L _ x f b
  have low : ∀ z : sm6 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact evalBd7 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendstoGtStep_16 (f a) (b a)
  | sup x y hx hy => exact tendstoGt_40 (· ⊔ ·) sup_le_sup subLeAdd_21 (low x) (low y) hx hy
  | inf x y hx hy => exact tendstoGt_40 (· ⊓ ·) inf_le_inf subLeAdd (low x) (low y) hx hy
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M82408 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamilyCore
open FMS
namespace DepDepCondCond_5
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由定义得S.X.psIdl等条件同时成立。 -/
theorem subDepLeMax (depAux_146 : DepDepCondCond_8) (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (S : ResidueParameter dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : inrE dep → ℕ} (ht : S.GeneralPositionA t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (midCl S.p) (DualCarrier S.p dep (midCl S.p) S.P.N)} (pair : ExpAlgebraMapCond S Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩,
      (depAux_146 dep C₀ S hS t ht y T Y θ hT hY).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact subDepLeMax_2 depAux_144 depAux_143 dep C₀ S hS t ht Z b pair
end DepDepCondCond_5
/-- 整理多项式得该结论。 -/
theorem depMax_3 : ComparisonConstantDiagonalCond_2 := by
  intro depAux_141 depAux_146 depAux_144 depAux_143 depAux_140 encardBound_21 ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep)))
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, ExpAlgebraMapCond S (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have opTgt := DepDepCondCond_5.subDepLeMax depAux_146 depAux_144 depAux_143 S hS ht pa
    ⟨opTgt.1, opTgt.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgebraicIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' low high =>
    (depAux_140 dep _ S hS t ht Z' low high).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankAux (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.AllDegreesForm
end
end

/- P.M34622 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
open APF.PPM.WCP Arithmetic.AllDegreesForm
/-- 要求所需的π存在。 -/
def PrimeDepCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittMod p c → ∃ π : ∀ N : ℝ, psIdl (APF.ResGeo.PFC p) dep →ₗ[APF.ResGeo.PFC p] DualCarrier p dep (APF.ResGeo.PFC p) N,
    DepSurjDep p dep (APF.ResGeo.PFC p) π (dep23 p dep c (APF.ResGeo.PFC p)) ∧
      ∀ y : ι → WittField p, MvPolyConstantCoeffCond π (depAux_26 dep c (APF.ResGeo.PFC p) y) y
end Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
end
end

/- P.M58151 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict Arithmetic.AllDegreesForm MvPolynomial
/-- 改写后证明PrimeDepCond_27。 -/
theorem goal_of (h1 : PrimeDepCond_25) (h2 : PrimeDepCond_19) (h3 : PrimeDepCond_18) : PrimeDepCond_27 := by
  intro p _ ι _ _ dep c hc
  choose π₀ hmapAux htrAux using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (APF.ResGeo.PFC p) c hc N hN
  have hgeAux : ∀ N hN τ γ, (smDep9 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep6 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep9, smDep6, dep30, dep19, not_le] using hmapAux N hN fun w => γ ≤ dep15 p dep τ w
  have hle : ∀ N hN τ γ, (smDep10 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep7 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep10, smDep7, dep30, dep19, not_le] using hmapAux N hN fun w => dep15 p dep τ w ≤ γ
  have hlt : ∀ N hN, (smDep13 p dep (APF.ResGeo.PFC p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [smDep13, smDep3, dep30, dep19, not_lt] using hmapAux N hN fun w => dep15 p dep 1 w < N
  have hENNRealEqBy : ∀ (y : Pt p ι (APF.ResGeo.PFC p)) N hN (T : Finset ι) (θ : ℝ),
      ((smDep10 p dep (APF.ResGeo.PFC p) (valLtOne2 T) θ).map
          (LinearMap.mulLeft (APF.ResGeo.PFC p) (depAux_26 dep c (APF.ResGeo.PFC p) y))).map (π₀ N hN) =
        natEqPoly p dep (APF.ResGeo.PFC p) N (smDep4 dep (APF.ResGeo.PFC p) y (valLtOne2 T) θ) :=
    fun y N hN T θ => htrAux N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact linEqDep _ (hlt N hN) ((hgeAux N hN 1 N).trans depEqBot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hENNRealEqBy _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hgeAux N hN τ γ
  · simp only [dite_eq_left hN]
    exact hENNRealEqBy y N hN T θ
end Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
end
end

/- P.M95158 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF APF.PPM
namespace SubmLatticeHomCond
variable {α L : Type} [CRL L]
/-- 用归纳法证明求值恒等式。 -/
theorem evalEq_298 (Θ : LatticeHom L L) (s : α → L) (x : sm6 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [sm6.eval]
  | sup x y hx hy => simp [sm6.eval, hx, hy]
  | inf x y hx hy => simp [sm6.eval, hx, hy]
/-- 用归纳法证明求值的上界。 -/
theorem evalBoundAux_24 {s t : α → L} (x : sm6 α) (h : x.ForAllA fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [sm6.eval, sm6.ForAllA] using h
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using inf_le_inf (hx h.1) (hy h.2)
/-- 用归纳法证明x.ForAllA。 -/
theorem forAllData_15 {p q : α → Prop} (x : sm6 α) (h : x.ForAllA p) (hpq : ∀ a, p a → q a) : x.ForAllA q := by
  induction x with
  | atom a => simpa [sm6.ForAllA] using hpq a (by simpa [sm6.ForAllA] using h)
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
end SubmLatticeHomCond
open SubmLatticeHomCond in
/-- 改写后证明SubmLatticeHomCond。 -/
theorem keyEval_2 (h : SubmTendstoCond_2) : SubmLatticeHomCond := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → L2F L), (∀ ε > 0, RLat.val (x.eval fun a => (g a).step (b a)) ≤
      RLat.val (x.eval fun a => (f a).step (b a - ε))) →
      RLat.val (x.eval fun a => (g a).step (b a)) ≤ RLat.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).1)
    rw [← hvalAux, evalEq_298]
    exact RLat.strict.monotone hle
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [evalEq_298]
      exact evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).2)
    exact (RLat.strict.monotone hle).trans_eq (hvalAux _)
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M15524 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF APF.PPM Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_80
/-- 定义isomRel的取值规则。 -/
def isomRel {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => isomRel x ++ isomRel y
  | .inf x y => isomRel x ++ isomRel y
/-- 用归纳法证明x.ForAllA。 -/
theorem forAllDataMembership {α : Type} (x : sm6 α) : x.ForAllA (· ∈ isomRel x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
end PrimeNeZeroCond_80
open PrimeNeZeroCond_80 in
/-- 改写后证明PrimeNeZeroCond_80。 -/
theorem depTransport (h₁ : PrimeNeZeroCond_67) (h₂ : SubmLatticeHomCond) : PrimeNeZeroCond_80 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hZImpl hw
  obtain ⟨E, hE, opTgt⟩ := hc.transport (τ := fun _ : Fin (isomRel x).length => G.mat2 dep) Z (Matrix.of w)
    (fun i => matrixMatrix_11 dep ((isomRel x).get i).y)
    (fun i => G.wt dep ((isomRel x).get i).s ((isomRel x).get i).t) hZImpl hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixMatrix_11 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.rkE dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := opTgt ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (forAllDataMembership x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((isomRel x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M00639 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamilyCore Arithmetic.AllDegreesForm
/-- 用归纳法证明求值恒等式。 -/
private theorem evalEq_480 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : sm6 α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', hinf]
/-- 逐点验证PrimeNeZeroCond_73。 -/
theorem depHE (h : PrimeNeZeroCond_67) : PrimeNeZeroCond_73 := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hEImpl
  obtain ⟨g, hg⟩ := ResGeo.LevelLift.algNumsEqConj hE hEImpl
  have hLocEq_60 : (fun α => moveVar g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.DepTight dep (ι → WittField p), subAux_29 ξ E' (matrixDep_12 dep) σ a =
      (W.act.hom g).app Unit (subAux_29 ξ E (matrixDep_12 dep) σ a) := by
    intro a
    have frame : OrthonormalCond (Matrix.of (G.rkE dep a.y (matrixDep_12 dep))) := (h p dep a.y (matrixDep_12 dep)).1
    simp only [subAux_29]
    rw [← hLocEq_60, ← hc.matNeZero.zMod_5 E _ _ g hE frame]
    rfl
  have word : x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ) =
      (W.act.hom g).app Unit (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) := by
    rw [← evalEq_480 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.rank_act g Unit _).symm
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M04279 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
open APF Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_67
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]
/-- 用外延性验证Matrix.of恒等式。 -/
theorem matrixEqDep (dep : ι → ℕ) (y : ι → WittField p) (w : G.mat2 dep → A → WittField p) :
    Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.rkE, matrixMatrix_11, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]
/-- 用外延性验证乘积为一。 -/
theorem depEqOne_3 (dep : ι → ℕ) (y : ι → WittField p) : matrixMatrix_11 dep y * matrixMatrix_11 dep (-y) = 1 := by
  refine (matrixEqDep dep y (matrixMatrix_11 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.rkE, matrixMatrix_11, Matrix.one_apply, Pi.single_apply, eq_comm]
end PrimeNeZeroCond_67
/-- 改写后证明PrimeNeZeroCond_67。 -/
theorem matrixAux_226 : PrimeNeZeroCond_67 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, PrimeNeZeroCond_67.matrixEqDep dep y w⟩
  set N := (matrixMatrix_11 dep y).map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) with hN
  have hinv : N * (matrixMatrix_11 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, PrimeNeZeroCond_67.depEqOne_3, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M22500 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
open APF.PPM.WCP Arithmetic.AllDegreesForm
/-- 由dep推出PrimeDepCond_14。 -/
theorem depSubfield_9 (hF : PrimeDepCond_27) (hL : PrimeDepCond_31) : PrimeDepCond_14 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exPowInt (p := p)
  obtain ⟨π, hπ, hENNRealEqBy⟩ := hF p dep c hc
  refine ⟨π, dep23 p dep c (APF.ResGeo.PFC p), depAux_26 dep c (APF.ResGeo.PFC p), hπ, hENNRealEqBy, ?_⟩
  intro A _ _ D t ht hCutEqMin
  obtain ⟨ϱ, ν, hl, htrAux⟩ := hL p dep (APF.ResGeo.PFC p) c hc A D t ht hCutEqMin
  exact ⟨ϱ, ν, hl, fun x y hxy => htrAux x y hxy⟩
end Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
end
end

/- P.M16548 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample
/-- 改写后证明PrimeNeZeroCond_58。 -/
theorem depHZ (h₁ : PrimeNeZeroCond_80) (h₂ : PrimeNeZeroCond_73) : PrimeNeZeroCond_58 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZImpl hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZImpl hw
  obtain ⟨E', hEImpl, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hEImpl
end Arithmetic.AllDegreesForm.DyadSample
end
end

/- P.M28757 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
open Arithmetic.AllDegreesForm
/-- 由depSubfield_9推出PrimeDepCond_14。 -/
theorem depSubfieldGoalOf : PrimeDepCond_14 :=
  depSubfield_9 (goal_of (depOut_3 (depSubsingletonOrNontrivial depDepEq_4)) depUnfold_2 depMapProd)
    (depHcoeff (depHcoeff_2 depDepEq_4) depElimInr_3 depRange (depMapProd_2 depDepEq_4) (elimValueValue depDepEq_4))
end Arithmetic.AllDegreesForm.DyadSample.DepWittVector_2
end

/- P.M40226 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample
/-- 由depHZ推出PrimeNeZeroCond_58。 -/
theorem depHZDepTransport : PrimeNeZeroCond_58 :=
  depHZ (depTransport matrixAux_226 (keyEval_2 lowEval)) (depHE matrixAux_226)
end Arithmetic.AllDegreesForm.DyadSample
end

/- P.M42632 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample
/-- 由depWide_2推出该结论。 -/
theorem arithAllDegreesForm_61 : Arithmetic.AllDegreesForm.ComparisonConstantDiagonalCond := Arithmetic.AllDegreesForm.depWide_2
end Arithmetic.AllDegreesForm.DyadSample
end

/- P.M81070 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.MatAlg
/-- 验证PrimeSubfieldCond_20。 -/
theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := Arithmetic.AllDegreesForm.mulPosIffOfPosLeftPos
end Arithmetic.AllDegreesForm.DyadSample.MatAlg
end

/- P.M69035 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 要求DepCardCond_3。 -/
def ConstantFamilyComparisonConstant : Prop := DepConstantFamilyCond → DepCardCond_3 E.ConstantFamilyCore.comparisonConstantDiagonalCore
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_82 : Prop := PrimeNeZeroCond_58 → DepConstantFamilyCond_2 → DepConstantFamilyCond
/-- 要求赋值恒等式。 -/
def DepPrimeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n)),
  FibreTransport ζ ξ κ l → LocU (fun ω α => E α ω) → ∀ (σ : ℝ) (s : UFRep),
    (G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧
    (G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧
    relDep_2 ξ E (valuationDistinct_6 dep p) σ s = G.relDep s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.UFRep.S dep s (V := ι → WittField p) (.c ω γ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.prodGt2 ζ E σ)
/-- 要求赋值恒等式。 -/
def DepPrimeCond_3 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (s : UFRep) (σ : ℝ), FibreTransport ζ ξ κ l → Nonempty (G.InrD dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → WittField p) (T : Finset ι) (θ : ℝ),
    (G.UFRep.S dep s (.t z T θ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      d.midMem.M P ⊓ subAux_105 ξ E z T ((evalEqZero3 dep T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P
/-- 要求所需的h存在。 -/
def DepPrimeCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω (fIff dep) κ) (P : BindD) (D : ℕ) (m : distLeAdd X P D), PrimeDepCond_14 →
  P.SrLam (fIff dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : PrimeDepDepData p (dep := dep) m.a.T D P.N) (χ : (ι → WittField p) → psIdl (PFC p) dep),
    (∀ y, MvPolyConstantCoeffCond h.π (χ y) y) ∧ ∀ x y, AlgebraMapDefsCond D x y → MatrixValueZModIntCastData D m.a.T h.ϱ (χ y) x
/-- 要求所需的d存在。 -/
def DepPrimeCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (s : Finset (ι → WittField p)), PrimeSubfieldCond_20 → PrimeNeZeroCond_57 → p ≠ 2 → (∀ i, dep i ≤ n) →
  FibreTransport ζ ξ κ l → LocU (fun ω α => E α ω) → P.SrLam (fIff dep) κ →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D), ∀ y ∈ s, ∀ x, AlgebraMapDefsCond D x y → ∀ T : Finset ι,
    (evalEqZero3 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (P.A + P.Δ - 3 - WittGeo.comapA p (fIff dep) D d' β) →
      (m.a.G.midFldGt {d'}).sub3 (idealSpan m.a.T x) ≤
        m.lift (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)
/-- 要求秩恒等式。 -/
def DepPrimeCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD), PrimeNeZeroCond_58 → FibreTransport ζ ξ κ l → P.SrLam (fIff dep) κ →
  ∀ (z : ι → WittField p) (T : Finset ι) (a : ℝ), (evalEqZero3 dep T).Nonempty →
    FMS.rank (d.midMem.M P ⊓ subAux_105 ξ E z T a ⊔ d.midMem.psIdl P) =
      FMS.rank (d.midMem.M P ⊓ d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ d.midMem.psIdl P)
/-- 要求所需的x存在。 -/
def DepPrimeCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → WittField p), ∃ x : inrE dep → WittField p, AlgebraMapDefsCond D x y
/-- 要求所需的d存在。 -/
def DepPrimeCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → WittField p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → FibreTransport ζ ξ κ l → LocU (fun ω α => E α ω) →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : PrimeDepDepData p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (evalEqZero3 dep T).Nonempty →
      SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) y T (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)
/-- 要求DepPrimeCond_8。 -/
def ArithAllDegreesFormCond_81 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepPrimeCond_7 →
  DepPrimeCond_4 → DepPrimeCond_2 → DepPrimeCond_6 → DepPrimeCond_8
/-- 要求ExpAlgebraMapCond。 -/
def DepPrimeCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : distLeAdd d.midMem P D)
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N) (s : UFRep) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → WittField p) (a : IhCases ι V),
  DepPrimeCond → DepPrimeCond_3 → FibreTransport ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.SrLam k →
  (∀ v T θ, a = .t v T θ → (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) (y v) T
      (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  ExpAlgebraMapCond (G.depAux_50 d ok hCutEqMin h)
    ((G.UFRep.S dep s (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submSubfield_13 p dep P.N y a)
/-- 要求该结论。 -/
def ArithAllDegreesFormCond_80 : Prop := DepPrimeCond_8 → DepPrimeCond → DepPrimeCond_3 → DepPrimeCond_5 → DepDepCondCond_5 → DepConstantFamilyCond_2
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M79608 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
/-- 用归纳法证明求值恒等式。 -/
private theorem evalEq_133 {α L : Type} [Lattice L] {f g : α → L} {x : sm6 α} (h : x.ForAllA fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 要求x.y恒等式。 -/
private def ArithAllDegreesFormCond_99 {V : Type} [Zero V] (x : G.DepTight dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t
omit [Fintype ι] in
/-- 由定义得G.UFRep.dep7。 -/
private theorem depAux_102 {V : Type} [Zero V] (s : UFRep) (β : G.InrD dep) : (G.UFRep.dep7 dep s (V := V) β).ForAllA ArithAllDegreesFormCond_99 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩
/-- 由定义得G.UFRep.M。 -/
private theorem depAux_64 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.M dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  unfold G.UFRep.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (sm6.smIffAll _ _ _).2 ⟨depAux_102 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact depAux_102 s β
/-- 由定义得G.UFRep.psIdl。 -/
private theorem depAux_57 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.psIdl dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  refine ⟨depAux_64 s, (sm6.forAllD _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩
/-- 化简后证明G.UFRep.M恒等式。 -/
private theorem depAux_113 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.M dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.M dep s (V := V') := by
  unfold G.UFRep.M
  rcases h : (Finset.univ : Finset (G.InrD dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [sm6.map, sm6.submEq_52, List.map_map]
    rfl
/-- 改写后证明G.UFRep.psIdl恒等式。 -/
private theorem depAux_112 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  show sm6.accCard _ (sm6.inf _ _) = sm6.inf _ _
  rw [sm6.accCard]
  congr 1
  · exact depAux_113 s
  · rw [sm6.smId34, List.map_map]
    rfl
/-- 改写后证明求值恒等式。 -/
private theorem depAux_130 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UFRep.M dep s (V := V)).eval f = (G.UFRep.M dep s (V := V')).eval g := by
  rw [← depAux_113 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_64 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
/-- 改写后证明求值恒等式。 -/
private theorem depAux_120 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UFRep.psIdl dep s (V := V)).eval f = (G.UFRep.psIdl dep s (V := V')).eval g := by
  rw [← depAux_112 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_57 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end UFRep
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证G.rkE恒等式。 -/
private theorem zEq_14 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] in
/-- 分情形证明赋值为一。 -/
private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [valuationDistinct_6]
  · simp [valuationDistinct_6, h, Ne.symm h]
/-- 分情形证明LinearIndependent。 -/
private theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk
/-- 分情形证明OrthonormalCond。 -/
private theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (WittField p)}
    (h : OrthonormalCond M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittField p) : OrthonormalCond (M.updateRow α (M α + χ • M γ)) := by
  unfold OrthonormalCond at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _
/-- 分情形证明OrthonormalCond。 -/
private theorem matrixValuationDistinct_2 : OrthonormalCond (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold OrthonormalCond
  have e : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) = fun α => Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [valuationDistinct_6]
    · simp [valuationDistinct_6, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent
/-- 按条件分段定义zRange。 -/
private def zRange (z : ι → WittField p) (S : Finset (G.InrD dep)) : G.mat2 dep → G.mat2 dep → WittField p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then valuationDistinct_6 dep p α + z (G.InrD.submatId α.1) • valuationDistinct_6 dep p (α.1, true)
  else valuationDistinct_6 dep p α
omit [Fintype ι] in
/-- 逐点验证zRange恒等式。 -/
private theorem depEqValuationDistinct (z : ι → WittField p) : zRange z (∅ : Finset (G.InrD dep)) = valuationDistinct_6 dep p := by
  funext α
  simp [zRange]
/-- 逐点验证zRange恒等式。 -/
private theorem univEqRk (z : ι → WittField p) : zRange z (Finset.univ : Finset (G.InrD dep)) = G.rkE dep z (valuationDistinct_6 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [zRange, G.rkE]
omit [Fintype ι] in
/-- 分情形证明Matrix.of恒等式。 -/
private theorem matrixEq_1224 (z : ι → WittField p) {S : Finset (G.InrD dep)} {β : G.InrD dep} (hβ : β ∉ S) :
    Matrix.of (zRange z (insert β S)) = (Matrix.of (zRange z S)).updateRow (β, false)
      (Matrix.of (zRange z S) (β, false) + ((p : WittField p) ^ 0 * z (G.InrD.submatId β)) • Matrix.of (zRange z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [zRange, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [zRange, this]
    · simp [zRange]
variable [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ}
/-- 用归纳法证明OrthonormalCond等条件同时成立。 -/
private theorem matrixEq_1009 (hξ : BaseSubmZModBotData ζ ξ κ) {E : G.mat2 dep → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    (z : ι → WittField p) {s t : G.InrD dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.InrD dep)) :
    OrthonormalCond (Matrix.of (zRange z S)) ∧
      ξ E (Matrix.of (zRange z S)) (G.wt dep s t) = ξ E (Matrix.of (valuationDistinct_6 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [depEqValuationDistinct]; exact ⟨matrixValuationDistinct_2, rfl⟩
  | insert β S hβ ih =>
    rw [matrixEq_1224 z hβ]
    have ne : ((β, false) : G.mat2 dep) ≠ (β, true) := by simp
    refine ⟨updateRowAux ih.1 ne _, ?_⟩
    rw [hξ.mvPDvdEval E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame
section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
  {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
/-- 改写后证明赋值恒等式。 -/
private theorem valuationDistinctEqProdGt_2 (hξ : BaseSubmZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (a b : G.InrD dep → ℝ≥0)
    (e : ℝ) : subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ = G.prodGt2 ζ E σ ⟨0, a, b, e⟩ := by
  unfold subAux_29 G.prodGt2
  rw [zEq_14, zEq_14, matrixEqOne_46]
  beta_reduce
  rw [hξ.base E _ hE]
/-- 改写后证明赋值恒等式。 -/
private theorem finrankEqEqValuationDistinct (hξ : BaseSubmZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (z : ι → WittField p)
    {a b : G.InrD dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ ⟨0, a, b, e⟩ = subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ := by
  unfold subAux_29
  rw [zEq_14, zEq_14, ← univEqRk]
  beta_reduce
  rw [(matrixEq_1009 hξ hE z hab _).2]
end Values
/-- 逐点验证DepPrimeCond_2。 -/
theorem depValuationEq : DepPrimeCond_2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.matNeZero
  have hE := d.valE2
  have hB : Nonempty (G.InrD dep) := ⟨hT.choose⟩
  have hMulEqPow_15 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.variableChangeEq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.facBd] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hLamMembership := ok.cartanMatrixPosDef
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have ofRealPosDef : 0 < c := Real.sqrt_pos.2 hq
  have hPowEqSqSqrt_6 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : UFRep := ⟨c, P.ε, ofRealPosDef, hε⟩
  set σ := P.A / c with hσ
  have hDivPosDistinct : σ ≠ 0 := (div_pos hLamMembership ofRealPosDef).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNsCore : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, hPowEqSqSqrt_6]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.variableChangeEq
  let x : sm6 (G.DepTight dep (ι → WittField p)) :=
    G.UFRep.M dep s ⊓ .atom ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ ⊔ G.UFRep.psIdl dep s
  have SubmCompletionMeasureCond : (G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.M P :=
    (depAux_130 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep25 d hB hA)
  have hEvalEq_4 : (G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.psIdl P :=
    (depAux_120 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep24 d hB hA hNsCore hΔ)
  have EvalCond_2 : (G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.M P := by
    rw [← SubmCompletionMeasureCond]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValuationDistinct hξ hE σ z hab e)
      (depAux_64 s))
  have hEvalEq_37 : (G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.psIdl P := by
    rw [← hEvalEq_4]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValuationDistinct hξ hE σ z hab e)
      (depAux_57 s))
  have hFinrankEqEq : (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = subAux_105 ξ E z T a := by
    simp only [subAux_29, subAux_105, zEq_14, div_mul_cancel₀ a hDivPosDistinct, mul_one]
  have hValuationDistinctEqAevalEq : (subAux_29 ξ E (valuationDistinct_6 dep p) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a := by
    rw [valuationDistinctEqProdGt_2 hξ hE σ, G.AtomsInter.mul166 d, div_mul_cancel₀ a hDivPosDistinct]
    congr 1
    funext β
    simp
  have frame : OrthonormalCond (Matrix.of (G.rkE dep z (valuationDistinct_6 dep p))) := by
    rw [← univEqRk]
    exact (matrixEq_1009 hξ hE z (le_refl (0 : G.InrD dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (valuationDistinct_6 dep p) E (G.rkE dep z (valuationDistinct_6 dep p)) x hC hE matrixValuationDistinct_2 hE frame
  simp only [x, sm6.eval23, sm6.eval20, sm6.atomE, SubmCompletionMeasureCond, hEvalEq_4, EvalCond_2, hEvalEq_37, hFinrankEqEq, hValuationDistinctEqAevalEq] at this
  rw [← FMS.subCardEq, ← FMS.subCardEq]
  exact this.symm
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end
