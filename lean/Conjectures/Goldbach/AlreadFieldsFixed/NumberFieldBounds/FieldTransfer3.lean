import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms5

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

/- P.M11860 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.MatAlg
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH

/-- 求出 L2F.mapRank f hvAux ht (L2F.comp φ h x) 的等价表达式。 -/
theorem pushNegEq {L L' : Type*} [CRL L] [CRL L'] (f : L →o L') (hvAux) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2F.PrimesPmin φ) (hc : Continuous φ) (x : L2F L) :
    L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  apply L2F.ext; funext a
  rw [L2F.stepE2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2,
        L2F.IntAemeasurable.stepEqBot4 h _ h2,
      L2F.bot2 f hvAux]
  push Not at h1 h2
  obtain ⟨b0A, hb0Aux⟩ := h1
  obtain ⟨b1A, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0A, fun b hb => by
    by_contra hlt
    push Not at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0Aux)⟩
  have hNeA : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1A, hb1⟩
  have hclAux : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hclAux.csInf_mem hNeA hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2F.IntAemeasurable.step21 h _ hiff, L2F.IntAemeasurable.step21 h _ hiff]
  all_goals exact rfl

theorem hBCard : SubmodCondCond_7 := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    have hEImpl := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHt8.1 _ hEImpl⟩
    rw [hw P hP _ g hEImpl.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

/-- 逐步推得条件 SubmodCondCond_8。 -/
theorem hyHB : SubmodCondCond_8 := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨(APF.RMA.box u u'), fun g hg => ?_, ?_⟩
    · show (A.res P).actFil g (APF.RMA.box u u') = (APF.RMA.box u u')
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (APF.RMA.box · ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u u')
      linarith

theorem resAux_12 : SubmodCondCond_11 := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).actFil g (ξ • u) = ξ • u
    rw [GsGeo.sgAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [AGG.resE, APF.RMA.distE]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem evalBoundDist : SubmodCondCond_12 := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBd : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y' y
  have triA := dist_triangle (A.reduceFil P y') (A.reduceFil P y) u
  linarith

theorem resAct : ArithCond_92 := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP logHt8 E hE
  refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := pushNegEq (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).rank_act g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop2 P) hφ hL.continuous y
    rw [e1]
    refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end Arithmetic.E.UnivFilterH.WinWt.MatAlg
end
end

/- P.M24169 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.UnivFilterH.WinWt.Top
open Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH APF APF.Ultralimits RMA

theorem arithmeticFilter : SubmodCondCond_15 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP logHt8 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP logHt8
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

/-- 用归纳法证明条件 SubmodCondCond_16。 -/
theorem haMatrix : SubmodCondCond_16 := by
  intro _ _ _ num5 A d n S I Φ a a' μ hΦ ha ha' hμ hByEq_2 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have matrixAux_11 : 0 ≤ S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hLe_89 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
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
    have algMap151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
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
    have hSupportMonomEq_2 : BinFm.IntStep (g • y) ρ := TransIsLtOne.mapTopBot ly g
    have Dg : d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have sr8 : A.IsFinGenerated (APF.RMA.box y (g • y)) := xEqZero.box fg
    have two : BinFm.IntStep (APF.RMA.box y (g • y)) (2 * ρ) := by rw [two_mul]; exact ly.box hSupportMonomEq_2
    have prodMulDistribHprod := TransIsLtOne.logBd70 d c0 S.hA.box S.one_le xEqZero fg (ly.mono hRStrictBound) logAbs
    have SizedSubringUnivDescPochhammerClass : d.D (APF.RMA.box y (g • y)) ≤ 2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := by linarith
    have hPowEq_395 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤
        S.TrdegOverCondition := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have scAux_2 : m + S.lamBinEntropy_2 + 2 * (j : ℝ) * S.lamBinEntropy_2 < S.W.card := by linarith
    have IH := ih (APF.RMA.box y (g • y)) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) (2 * e + S.algIndepEqZero)
        (m + S.lamBinEntropy_2)
      sr8 two SizedSubringUnivDescPochhammerClass algMap151 hPowEq_395 hIsSymmEqMatrix heAux scAux_2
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
    set Z := radius (APF.RMA.box y (g • y)).negShift with space38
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
    have frameA6 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have frame7 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.algIndepEqZero) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end Arithmetic.E.UnivFilterH.WinWt.Top
end

/- P.M31793 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
open APF APF.Ultralimits RMA CAT0 Arithmetic.E.InlH Arithmetic.E.UnivFilterH

section Copy
variable {K : Type} [Field K]

def SMSH (A : GsGeo K) (I : Finset MAI) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  SMS.GeneratedBy (stepSubspsOn PathP.FSF A.F I) ι S

theorem SMSH.mono {A : GsGeo K} {I J : Finset MAI} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : SMSH A I S) (le : I ⊆ J) : SMSH A J S :=
  SMS.GeneratedBy.mono (𝒰 := stepSubspsOn PathP.FSF A.F I) (𝒱 := stepSubspsOn PathP.FSF A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.elimFin le, e⟩) h

theorem atTopSubmodSystem {A : GsGeo K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.StepGen S) :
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

/-- 构造满足半径条件的 g。 -/
theorem disjointEqValBound (A : GsGeo K) (prod : IndepMultiply PathP.FSF A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (unifEqRoot : ∀ a, A.StepGen (y.step a)) (mean : y.mom1 = 0)
    (N : Finset MAI) :
    ∃ (g : APF.renamingGroup MAI) (I I' : Finset MAI), N ⊆ I ∧ Disjoint I I' ∧ (coordPart I).move g.1 = coordPart I' ∧
      dist y (A.actFil g y) ^ 2 = 2 * RMA.radius y ^ 2 := by
  choose! J hJA using fun (S : A.M.Sub Unit) (hS : A.StepGen S) => atTopSubmodSystem hS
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

theorem dependsOn5 {Γ : Type} {g : sgEquiv} {I I' N : Finset MAI} (hN : N ⊆ I)
    (mv : (coordPart I).move g.1 = coordPart I') (E : MSS → Γ) (hE : DependsOn E (N : Set MAI)) :
    DependsOn (moveVar g E) (I' : Set MAI) := by
  intro ω ω' e
  have h1 : (coordPart I') ω ω' := ElimH.valBdIff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := ElimH.valBdIff.1 (ElimH.elimInrIff.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem subMass_3 : SubgroupEquivDisjointCond := by
  intro A y hy N
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have powLeAck : (Set.range y.negShift.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.mom1, rfl⟩)
  have words' : ∀ a, A.toGsGeo.StepGen (y.negShift.step a) := fun a => hy.2 (a - -y.mom1)
  obtain ⟨g, I, I', hN, hd, mv, signE⟩ :=
    disjointEqValBound A.toGsGeo A.prod powLeAck words' (L2F.valEqZero13 hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => dependsOn5 hN mv E hE⟩
  have psiLeEq : (A.actFil g y).negShift = A.actFil g y.negShift := by
    show (A.actFil g y).shift (-(A.actFil g y).mom1) = A.actFil g (y.shift (-y.mom1))
    rw [A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3]
  show dist y (A.actFil g y) ^ 2 = 2 * radius y.negShift ^ 2
  rw [L2F.distE12 hm, psiLeEq, A.toGsGeo.sgMatEq, sub_self, zero_pow two_ne_zero, add_zero]
  exact signE

theorem subMass : ArithCond_85 := fun _ _ => subMass_3

end Arithmetic.E.UnivFilterH.WinWt.AtTopHQ
end
end

/- P.M45569 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH

/-- 逐点验证条件 NeZeroSubmodCond_3。 -/
theorem existsDisjointRenaming_2 (hV : SubmodCondZSubmod) : NeZeroSubmodCond_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointAux_23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  have hEval4 := (ResGeo.EquivPermH.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submodAux_21 g V = V := funext fun α => ResGeo.Renaming.zId2 hEval4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MAI)) : Set MAI) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJA
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterEq := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterEq
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterEq))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MAI)) : Set MAI) :=
    ResGeo.EquivPermH.dependsOn4 hex hJdImpl hJ'
  refine ResGeo.indepA hDepPos_3 (ResGeo.ILeSqLe.dependsSz I) ?_
  rw [Finset.disjoint_left] at hK disjointAux_23 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointAux_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem leRflZMod_2 (hW : MaxCondCardCondCond) : SubmodSubgroupEquivCond_7 := by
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

theorem submodCond_9 (hW : MaxCondCardCondCond) : SubmodCond_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCond_5 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem submodCond_23 : SubmodCondCond_23 := fun hV _ => existsDisjointRenaming_2 hV
theorem submodCond_21 : SubmodCondCond_21 := fun _ hW => leRflZMod_2 hW
theorem submodCond_19 : SubmodCondCond_27 := fun _ hW => submodCond_9 hW

end Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
end
end

/- P.M14574 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA Arithmetic.E
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)

namespace DepPrimesCond_2

theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeA : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeA)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end DepPrimesCond_2

/-- 用反证法证明条件 DepCondCond_6。 -/
theorem varArithDep_4 : DepCondCond_6 := by
  intro parAux_21 hDepEq_6 coeUnitOfCoprime shift6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar,
    -, -, -, -, submodCond_68, -, varArithVar_2, -⟩ := arithmeticElimInr
  have hFilterEq_6 : UnivFilterH.NeZeroSubmodCond_3 := UnivFilterH.WinWt.FilterPrimesPrimes.existsDisjointRenaming_2 arithmeticElimInr
  have pderivGt := hDepEq_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  let e₀ : mat2 dep × K.C ↪ toLexA K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have elimAux_171 : LocMes (R.Z ∘ e₀) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inr)) 0 :=
    hDep_7 R.Z (K.filterAux_4 (logLeRk2 K dep)) 0 R.hElimGt e₀
  have hfam := ((shift6 K hN).2 (R.Z ∘ e₀) (logLeRk2 K dep ∘ Sum.inr) elimAux_171 pderivGt.card.2.2).1
    (fun α => (pderivGt.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : mat2 dep × K.C → sm16 := fun β ω => eNNRealId (powNeZero (depAux_8 K dep τ u)) R.Z (algMap K dep τ β.1, β.2) ω
  have hDepGt : saMvP L (submodAux_21 g R.F) (K.π / 4) :=
    submodCond_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : mat2 dep × K.C) v => v (algMap K dep τ β.1, β.2))
  change K.S.EvalGtNcard 1 _
  refine (parAux_21 K.S).mono ((parAux_21 K.S).ne q) le_rfl fun P hP realAux_31 => ?_
  obtain ⟨E₀, dist12⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hFilterEq_6 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsOnInr α.1 α.2) R.disjointSpan dist12
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    DepPrimesCond_2.isUnitZMod_3 realAux_31 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : InrD dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepEq_3 u β).choose
  let Y : ResGeo.ExpDep.SzCarrier2 R.I → K.C → DepMatrixCarrier K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extendZero R.I c)
  let w : mat2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rangeInc K τ (G.InrD.submatId α.1.1)
  let s : ResGeo.ExpDep.SzCarrier2 R.I → mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : ResGeo.ExpDep.SzCarrier2 R.I →
      (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (mat2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResGeo.Indep.mvPDvdEval hE.1 hind e
  let E₁ : mat2 dep × K.C → MSS → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (ResGeo.smSz R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.hDepEq_3 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (ResGeo.smSz R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => ResGeo.ExpDep.smSzE (R.dependsOnInl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResGeo.smSz R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (ResGeo.smSz R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rangeInc K τ (G.InrD.submatId β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((depAux_8 K dep τ u (fun α => R.Z (α, I) ω) (algMap K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (ResGeo.smSz R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hCoeffMemBd : ZMod2 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monic35 : ZMod2 ((P.1 : ℕ) ^ n) (submodAux_21 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    resAux_22 _ _ _ E₁ _ (K.π / 4) hCoeffMemBd hDepGt
  have hloc : ∀ β, Loc (submodAux_21 g R.F β) := fun β => (R.hElimGt.1 (algMap K dep τ β.1, β.2)).locA g
  have hMonoE := hVarArithVar _ (submodAux_21 g R.F) E₁ _ monic35 hloc g⁻¹
  have hback : submodAux_21 g⁻¹ (submodAux_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoE
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithVar_2 _ _ _ _ _ hMonoE (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => moveVar g ((fun α => moveVar g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0

namespace ExplicitInequalitiesCond
variable {A : SmMask} {q : Nat.Primes}
/-- 逐步推得半径的比较关系。 -/
theorem mulBoundAux_265 (midpoint : PlaceMatrixCond) {c : ℝ} (domDeg : PrimesSubgroupEquivPolyData A c) {U T : A.M.F} {h : sgEquiv}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.IsFinGenerated U) (lab : BinFm.IntStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.negShift ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.scalarIm q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarIm q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.negShift ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ * μ) • (APF.RMA.box U (h • U)))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.negShift := mul_nonneg μ.2 (valNN _)
  have constZeroA : 0 ≤ B := s0.trans hB
  have exMatFull : ∀ y z : A.M.F, (A.natNeEval2 q).isUnitIffEval (h • y) = h • (A.natNeEval2 q).isUnitIffEval y ∧
      (A.natNeEval2 q).b (h • z) (h • (A.natNeEval2 q).isUnitIffEval y) = (A.natNeEval2 q).b z ((A.natNeEval2 q).isUnitIffEval y) :=
          fun y z => A.placeEq q h y z _
  have norm : radius (h • U).negShift = radius U.negShift := by
    rw [← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, (exMatFull U U).1,
        ← dist_smul h ((A.natNeEval2 q).isUnitIffEval U),
      (A.intE3 q h L2Pt.o).2]
  have cross : ∀ w Θ : A.M.F, A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → radius Θ.negShift =
      radius U.negShift →
      A.B.scalarIm q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonom q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (domDeg.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natNeEval2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valStrictBd h) lab (TransIsLtOne.mapTopBot lab h) norm c₁)
    (cross (h • U) U (fin.valStrictBd h) fin (TransIsLtOne.mapTopBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).negShift * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), L2F.eqNeSimpEq, val3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toGsGeo.sgAbsEq h μ U).symm
  have evalBd := (abs_le.1 (((A.natNeEval2 q).intgIdL T (h • T)).2.2.2.2 ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) L2Pt.o
    ((A.natNeEval2 q).intgIdL _ T).2.1 (A.natNeEval2 q).intEqZero)).1
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3, norm] at evalBd
  have statement_eq_proof_type : (A.natNeEval2 q).b (h • T) ((A.natNeEval2 q).isUnitIffEval (μ • h • U)) =
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (exMatFull (μ • U) T).1, (exMatFull (μ • U) T).2]
  have prod := mul_le_mul ((L2F.distBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constZeroA
  have := mul_le_mul_of_nonneg_left err (valNN T.negShift)
  rw [mul_smul, boxE μ]
  linarith
end ExplicitInequalitiesCond

set_option maxRecDepth 8192 in
/-- 用归纳法证明条件 DepCondCond_28。 -/
theorem midpointGram : DepCondCond_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelBind⟩ := R.exMatDiagonal
  have all := (gram K dep τ hN hS).all
  have g0A : 0 ≤ valLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  -- 用 g 代表上式，随后只需处理这个新变量。
  generalize valLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelBind all g0A
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBd
  have hValuePosEq_7 := hN.valPos4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powEq_14]
    ring
  have torsionPoints_2 : 100 * K.erA 60 ≤ K.lam := (hN.mulBoundAux_6 (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤
      m * (g / √2 ^ l + 2 * K.erA 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.erA 29) ^ 2 := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
    have h₃ : 100 ≤ K.erA 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundAux_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natNeEval2 q).b T (R.mvPEqEval q m) - l * (ε * B + 2 * θ * B * radius T.negShift) ≤
      (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSmDep.mvPEqEval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).negShift ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0A (root l).1]
      have step := ExplicitInequalitiesCond.mulBoundAux_265 midpoint K.S.bGt.twist (isRelBind l lt.le).1.1
          (isRelBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powBd2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natNeEval2 q).distBd13 T ((A.natNeEval2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.erA 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have pSL := valNN T.negShift
  have j0A : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constZeroA : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤ m *
      ((K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) pSL
    have h₂ := mul_le_mul_of_nonneg_right j0A (show 0 ≤ ε * B + 2 * θ * B * radius T.negShift by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.negShift) =
        m * (2 * K.erA 2 * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDep.LamLowDepData.lamEq_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matE5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosEq_6 := hN.valPos4 2
  have fst : K.L * (K.lam + 2 * K.erA 2) ≤ K.erA 11 * K.J := by
    have h₁ : K.L * K.lam = K.erA 13 * K.J := by rw [← RealDep.LamLowDepData.lamEq_3, RealDep.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.erA 2 = K.erA 15 * K.J := RealDep.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.mulBoundAux_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valPos4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.erA 2) * radius T.negShift +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matE5 (by positivity)
    _ = K.L * (K.lam + 2 * K.erA 2) * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powEq_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst pSL) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (saMvP submodAux_21)

namespace DepPrimesCond_5

theorem logLePow_20 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have diffExp : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left diffExp hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end DepPrimesCond_5

set_option maxRecDepth 8192 in
/-- 逐点验证条件 DepCondCond_17。 -/
theorem varArithLattice : DepCondCond_17 := by
  intro lattice denDom A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.natNeEval2 q).intE (R.mvPEqEval q m) = 0 := ((A.natNeEval2 q).intgIdL _ 0).2.1
  have domDeg := K.S.bGt.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := domDeg.box q (R.mvPEqEval q m) y z K.S.ratFuncSubmodule hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := DepPrimesCond_5.logLePow_20 K.S.bGt.nonneg K.S.one_le
    have hmgAux := hK.lamBinEnt
    simp only [SubRead.lamBinEnt] at hmgAux
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, hEval4⟩ := hg
    have hZImpl : submodAux_21 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => ResGeo.Renaming.zId2 hEval4 hdisj.symm (R.dependsOnInl x.1 x.2)
    have edgeAux_6 : saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [hZImpl]
      have h0 : saMvP (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [saMvP, ResGeo.eventProb]
      exact h0.trans hK.arithmeticOrder.1.le
    have hd := hfix g edgeAux_6
    have e1 := (domDeg.inv q g (g⁻¹ • R.mvPEqEval q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (domDeg.evalBd q (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) ((A.intE3 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m) = dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have logAux_150 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ radius y.negShift := dist_nonneg
    have torsionPoints_2 : 0 ≤ K.erA 60 := (hK.valPos4 60).le
    have hMBound : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.powLeF (i := 0) (j := 13) (by norm_num)
      have hL := hK.powEq_14
      have hLp := hK.valuePos_8
      have hPowEqMulLeMulOfNonnegRight_6 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.logDetEqMax.1]
    have hstepA : Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g⁻¹ • R.mvPEqEval q m) (R.mvPEqEval q m)) ≤
        K.erA 60 * K.J * radius y.negShift := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (radius y.negShift * dist (g • R.mvPEqEval q m) (R.mvPEqEval q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (radius y.negShift * (m * (3 * K.erA 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) logAux_150
        _ = K.erA 60 * radius y.negShift * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.erA 60 * radius y.negShift * K.J := mul_le_mul_of_nonneg_left hMBound (mul_nonneg torsionPoints_2 hn)
        _ = K.erA 60 * K.J * radius y.negShift := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := denDom K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.valNonneg4 hy.1
    simp only [SmMask.logAux_2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)

/-- 选取 y 使 A.IsFinGenerated y。 -/
private theorem matrixLeAffineHeight (hR : DepCond_3) (hG : DepCond_5) (hK' : StdSubmodCond) (arithmeticCond_166 : ArithCond_7)
    (hB : SubmodCardCond_5) (hD : FamDistCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hK : K.Std)
    (hS : DepTauDep K dep τ) (s t : InrD dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.IsFinGenerated y ∧ K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.erA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J := by
  have hN := hK.num
  have injectiveAlgebraMap_25 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).depAux_13 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.starPos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.powLeF (by norm_num)
  obtain ⟨y, hFilterGt, hrp, affineHeightFinsupp⟩ := hK' K hK a.F a.wittVec4 (G.wt dep s t) a.hElimGt
    (fun α => (a.size α).1) injectiveAlgebraMap_25.card.2.2 hsum
  have hfam : K.S.FamA a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.wittVec4 a.hElimGt injectiveAlgebraMap_25.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have sqrtLog_7 := (hD K hN a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.erA 60) (K.erA 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.powBoundAux_13 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrpImpl : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.erA 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (arithmeticCond_166 K hN a.F (K.mvPIffEval (mat2 dep))).mono _ y _ _ _ _ _ _ hrp (hN.powLeLeOneInvPosLe (by norm_num))
      (by norm_num) (hN.oneLePow 10)
  have hSphereMem := a.mvP4 1 s t y one_pos hst hrpImpl
  simp only [Nat.cast_one, one_mul] at hSphereMem
  have relIndexAux_2 : K.erA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.leTransOnePosLe, hN.lamStrictBd]
  have hLamEq_23 : K.erA 60 * K.lam * K.J ≤ K.erA 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.powLeLeOneInvPosLe (by norm_num)) hN.lamStrictBd.le) hN.valuePos_3.le
  refine ⟨y, hrp.1.1, hFilterGt, hrp, affineHeightFinsupp, ?_, ?_⟩
  · have := (abs_le.1 sqrtLog_7).2
    linarith
  · unfold SmMask.logAux_2
    linarith

/-- 分情况证明条件 DepCondCond_20。 -/
theorem hKDep : DepCondCond_20 := by
  intro hR hG hK' arithmeticCond_166 hB hD hyAux_3 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : InrD dep → ℝ≥0, ∃ y : A.M.F, A.IsFinGenerated y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.SmSmH2 y ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) y (K.erA 60) 100 1 ∧
      A.D y ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius y.negShift ≤ K.Q * K.lam ∧
      A.logAux_2 a.q a.Λ y ≤ 2 * K.erA 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := matrixLeAffineHeight hR hG hK' arithmeticCond_166 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hyAux_3 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : InrD dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.erA 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.oneBound_7 (i := 4) (by norm_num)
      linarith
  choose subMemL hDep subMembership_52 subMembership_53 using hl
  exact ⟨⟨x, subMemL, hxf, hxr, fun s t b => ⟨hDep s t b, subMembership_52 s t b⟩, subMembership_53⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M03444 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH

/-- 由 hIntermediate_2 推出 SubmodCondCond_2。 -/
theorem arithmeticAux_119 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_69 : ArithCond_106)
    (argumentAux_71 : ArithCond_113)
    (argumentAux_84 : ArithCond_85)
    (argumentAux_74 : ArithCond_108)
    (argumentAux_80 : SubmodCondCond_15)
    (argumentAux_49 : SubmodCondCond_16)
    (argumentAux_73 : SubmodCondCond_23)
    (argumentAux_53 : SubmodCondCond_21)
    (argumentAux_58 : SubmodCondCond_7)
    (argumentAux_72 : SubmodCondCond_8)
    (argumentAux_56 : SubmodCondCond_11)
    (argumentAux_66 : SubmodCondCond_12)
    (argumentAux_60 : SubmodCondCond_27)
    (argumentAux_57 : ArithCond_92) : SubmodCondCond_2 := by
  have hIntermediate_2 : SubmodSubgroupEquivCond_4 := argumentAux_69 hV hW
  have hIntermediate_7 : MetricSpaceMulActionCond := argumentAux_71 hV hW
  have hIntermediate_10 : SubgroupEquivDisjointCond := argumentAux_84 hV hW
  have hIntermediate : SubgroupEquivCardCond := argumentAux_74 hV hW hR hIntermediate_2 hIntermediate_7 hIntermediate_10
  have hIntermediate_6 : ArithCond_81 := argumentAux_80 hV hW
  have hIntermediate_5 : SubgroupEquivCond := argumentAux_49 hV hW hR hIntermediate
  have hIntermediate_4 : NeZeroSubmodCond_3 := argumentAux_73 hV hW
  have hIntermediate_3 : SubmodSubgroupEquivCond_7 := argumentAux_53 hV hW
  have hIntermediate_8 : SubmodPrimesCond_5 := argumentAux_58 hV hW hR
  have hSubmodCondEq_10 : SubmodCond_42 := argumentAux_72 hV hW hR
  have hSubmodCondEq_11 : SubmodCond_26 := argumentAux_56 hV hW
  have hIntermediate_11 : SubmodDistCond := argumentAux_66 hV hW
  have hSubmodCondEq_9 : SubmodCond_24 := argumentAux_60 hV hW
  have hIntermediate_12 : SubmodLipschitzWithCond := argumentAux_57 hV hW
  exact ⟨hIntermediate_2, hIntermediate_7, hIntermediate_10, hIntermediate, hIntermediate_5, hIntermediate_6, hIntermediate_4,
      hIntermediate_3, hIntermediate_8,
    hSubmodCondEq_10, hSubmodCondEq_11, hIntermediate_11, hSubmodCondEq_9, hIntermediate_12⟩

end Arithmetic.E.UnivFilterH
end

/- P.M27578 -/
section
namespace Arithmetic.E.UnivFilterH
open Arithmetic.E.InlH

theorem indepTop (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) : SubmodCondCond_2 :=
  arithmeticAux_119 hV hW hR WinWt.Indep.arithmeticCond_31 WinWt.Indep.locAux_31 WinWt.AtTopHQ.subMass
      WinWt.TranscendentalEval.arithmeticFilter_3
    WinWt.Top.arithmeticFilter WinWt.Top.haMatrix WinWt.FilterPrimesPrimes.submodCond_23 WinWt.FilterPrimesPrimes.submodCond_21
        WinWt.MatAlg.hBCard
    WinWt.MatAlg.hyHB WinWt.MatAlg.resAux_12 WinWt.MatAlg.evalBoundDist WinWt.FilterPrimesPrimes.submodCond_19
        WinWt.MatAlg.resAct

end Arithmetic.E.UnivFilterH
end

/- P.M53184 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (dep3)
open Arithmetic.G (InrD mat2)

namespace DepStdCond

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8192 in
theorem addBound_196 {K : RealDep A n} (hK : K.LamLowDepData) : K.realAux_2 + K.S.real18 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

set_option maxRecDepth 8192 in
theorem mulBoundAux_128 {K : RealDep A n} (hK : K.LamLowDepData) : 2 * K.realAux_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith

theorem divLeSelfValuePosLe {K : RealDep A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)

theorem lowEq_8 {K : RealDep A n} (hK : K.LamLowDepData) (matE5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmodCond_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SmH (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matE5.low _ _ (matE5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)

/-- 分情况证明对数的比较关系。 -/
theorem logBound_235 (liouvilleAux_17 : StdLogCond) {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matE5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSmDep K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcard K.μ fun P => (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + logLeRk2 K dep (zModGtSub K dep x.1 x.2) + K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      SgSm (X := A.X P.1) R.Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (powNeZero (updateTop (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) (zModGtSub K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59) := by
  -- 按条件 hx 是否成立分支。
  by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId x.1)).2.1
    have hi0Aux : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNeA : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) ≠ zModGtSub K dep x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hi1 hi0Aux h).2
      omega
    have hSubalgebraMemArith : IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) = IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 x.2) :=
      (pderivGt.kind.1 _ _).trans (pderivGt.kind.1 _ _).symm
    have hMatBd : logLeRk2 K dep (zModGtSub K dep x.1 x.2) + 2 * K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Aux, pderivGt.hDepEqAdd _ _ hi1]
      have := mulBoundAux_128 hK
      push_cast
      linarith
    have e1 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j)) =
        dep3 (G.InrD.matDep x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => pderivGt.hDepEq_2 _ _ j hx
    have e0 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) = dep3 (G.InrD.matDep x.1) x.2 :=
      funext fun j => pderivGt.hDepEq_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMem (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matE5.mono (liouvilleAux_17 K hK R.Z (logLeRk2 K dep) _ _ (depAux_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeA hSubalgebraMemArith hMatBd R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matE5.mono (matE5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx

end DepStdCond

open DepStdCond in
set_option maxRecDepth 8192 in
/-- 逐步推得条件 HeightTransferDepCondCond。 -/
theorem varArithDep_2 : HeightTransferDepCondCond := by
  intro finishAux transfer liouvilleAux arithmeticCond liouvilleAux_17 A n ι _ _ K dep τ hN hS R rkBd7 M hFinrankBoundBound hM hMb
  have matE5 := finishAux K.S
  have pderivGt := liouvilleAux K dep τ hN hS
  have mk := arithmeticCond K hN
  have hμ := hN.valueNonneg_10
  have hAlgNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsA := matE5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleAux_17 hN matE5 pderivGt R x
  have hMatrixEqEq_2 := matE5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.exMatDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSubmodEq_20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowEq_7 := mk.low _ _ hSubmodEq_20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matE5.and
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hU le_rfl) hLowEq_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hSubmodEq_20 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.SmH (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.exMatDiagonal.2.2 0 (Nat.zero_le _)).1
    rw [R.exMatDiagonal.1] at h0
    exact lowEq_8 hN mk _ h0 (by norm_num)
  have argumentAux_3 := matE5.all rkBd7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.B.scalarIm P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => matE5.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.depAux_16 ω).1 (hN.oneLePow 200))).2.2 le_rfl fun _ _ h => h.1
  have hLevelEq := matE5.depth M (K.Q * K.J) hM hMb
  have frobFp := matE5.and (matE5.and (matE5.and stepsA hMatrixEqEq_2) argumentAux_3) hLevelEq
  have hPowEqBy_17 := hN.powBd2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Aux : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Aux : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.powBd2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (rkBd7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hFinrankBoundBound) hQ1Aux
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realAux_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundAux_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgNeZero hPowEqBy_17.le
  have t3A : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.powBd2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Aux hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Aux) hμ
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPoly⟩, hPc⟩, hNatDegreeLeN⟩ := matE5.cardAux_4 frobFp (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.real18 := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeAux_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realAux_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realAux_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realAux_2 <
      ((⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.subA P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hSubringGtMvPoly l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1)
  have hMatBd : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      logLeRk2 K dep (zModGtSub K dep β i) + K.realAux_2 ≤ logLeRk2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)

namespace DepPrimesCond

variable {A : SmMask} {n : ℕ} {ι : Type}

theorem depAux_92 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    powNeZero (C := C) (ψ ∘ φ) = powNeZero ψ ∘ powNeZero φ := rfl

theorem depAux_90 {σ C : Type} : powNeZero (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : RealDep A n) (dep : ι → ℕ)

def depAux_54 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem depEqId (u : ℤ) : depAux_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depAux_54]
  | inr x => rfl

theorem depEq_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depAux_54 K dep u (fun β => rangeInc K τ (G.InrD.submatId β)) = depAux_8 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem depEqInl_3 (β : InrD dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem depEqRange_2 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ)
    (β : InrD dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depAux_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depAux_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depAux_54]
    simp only [hi, ↓reduceIte]

/-- 求出 depAux_54 K dep u (c + Pi.single β 1) 的等价表达式。 -/
theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : InrD dep → ℕ) (β : InrD dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depAux_54 K dep u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep β (c β + 1)) (zModGtSub K dep β (c β)) u ∘ depAux_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, updateTop]
  -- 按条件 hx 是否成立分支。
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depAux_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondImpl : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : InrD dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeA : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depAux_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcondImpl.mpr h1, ↓reduceIte]
      · have h2 := mt hcondImpl.mp h1
        simp only [h1, h2, ↓reduceIte]

end

/-- 用归纳法证明和式的比较关系。 -/
theorem sumEqDep [Fintype ι] [DecidableEq ι] (depAux_138 : PrimesLocCond) {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepA : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
      SgSm Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : InrD dep → ℕ), (∀ β, c β ≤ rangeInc K τ (G.InrD.submatId β)) → ∑ β, c β = N →
      SgSm Z pt (powNeZero (depAux_54 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hidAux, -, hcomp, -⟩ := depAux_138 Z pt hZImpl
  intro N
  -- 对 N 作归纳，分别处理初始情形与归纳步骤。
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depAux_90] using hidAux
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallAux
      push Not at hallAux
      simp [hallAux] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInc K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddEq_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInc K τ (G.InrD.submatId β) := hAddEq_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      omega
    have algMap147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepA β (c₀ β) htop)
    rw [← depAux_92, ← depEqUpdateTop u c₀ β hQ, ← hsplit] at algMap147
    convert algMap147 using 1 <;> push_cast <;> ring

end DepPrimesCond

open DepPrimesCond in
/-- 逐步推得条件 DepCondCond_10。 -/
theorem depHshape : DepCondCond_10 := by
  intro hLtAux_13 depAux_138 A n ι _ _ K dep τ hPreEq hshapeImpl q Z pt u p δ hZImpl hp hδ hstepA
  have bGt := hLtAux_13 K dep τ hPreEq hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depAux_138 Z pt hZImpl
  have hN : ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ K.Q ^ 15 :=
    calc ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ ∑ _β : InrD dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algMap147 := sumEqDep depAux_138 bGt Z pt u hZImpl (fun β i hi => hstepA β i hi) _
    (fun β => rangeInc K τ (G.InrD.submatId β)) (fun _ => le_rfl) rfl
  rw [depEq_54] at algMap147
  exact hmono _ _ _ _ _ algMap147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)

namespace DepPrimesCond_4

variable {A : SmMask} {q : Nat.Primes}

theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one y y') (Nat.cast_nonneg m)

theorem distBound_99 (g : sgEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (A.placeEq q g ((m : ℝ≥0) • y) y ((A.natNeEval2 q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.natNeEval2 q).isUnitIffEval (A.toGsGeo.sgAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y

end DepPrimesCond_4

open DepPrimesCond_4 in
set_option maxRecDepth 8192 in
/-- 逐步推得条件 DepCondCond_9。 -/
theorem depLoc : DepCondCond_9 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14 A n ι _ _ K dep τ hK hS R q m hG
  have hDepEq_6 := liouvilleAux K dep τ hK hS
  have fderivAux_19 := liouvilleAux_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realAux_2 ≤ logLeRk2 K dep α := fun α => (hDepEq_6.size α).2
  have hfam : K.S.FamA R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep) R.hElimGt hDepEq_6.card.1).1 hbig 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflEq_3 : 1 ≤ K.erA 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleAux_14 K dep τ hK hS q R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powBd2 20).le)
      (mul_nonneg hm (hK.valPos4 59).le) hG.step
    have hB := (liouvilleAux_13 R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPEqEval q m) hL
    have h5 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (depAux_5 K dep τ) R.y₀ R.yp (K.erA 60) (K.erA 60)
      100 100 1 1 hfam R.depAux_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivAux_19.topE]
    have hd : dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPEqEval q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.erA 59) = m * K.erA 44 := by
      rw [mul_left_comm, hK.powEq_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Aux : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.erA 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogEq_13 : K.erA 44 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have relIndexAux_2 : K.erA 60 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Aux hK.lamStrictBd.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powEq_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleAux_13 R.Z (R.mvPEqEval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuImpl := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuImpl]
  ·
    intro g hoff
    have hElimEq_7 : LocMes (R.Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 :=
      Arithmetic.E.arithmeticElimInr.1 R.Z _ 0 R.hElimGt
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hFamEq_2 : K.S.FamA (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hK).2 _ (logLeRk2 K dep ∘ Sum.inl) hElimEq_7 hDepEq_6.card.2.1).1 (fun α => hbig _) 10
        (by norm_num)
    have hpullImpl : TopBotCond id (K.mvPIffEval (DepMatrixCarrier K dep)) (K.mvPIffEval (DepMatrixCarrier K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (eNNRealId id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (liouvilleAux_2 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.mvPIffEval (DepMatrixCarrier K dep)) g (rangeInclusionDep K dep τ) R.y₀ (K.erA 60) 99 1 1
      (fun α => hloc _) hoff' hpullImpl R.inlDep
    have h3 := liouvilleAux_3 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ)
      (g • R.y₀) R.y₀ (K.erA 60) (K.erA 60) 99 100 1 1 hFamEq_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.erA 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.erA 60) (K.erA 60)
      100 100 1 1 hfam R.depAux_9 R.depAux_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.negShift := by
      have h := dist_nonneg (x := (A.natNeEval2 q).isUnitIffEval R.y₀) (y := L2Pt.o)
      rwa [GeoPlace.dist5] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    unfold LogDistCond DepSmDep.mvPEqEval
    rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.negShift) = (m * Real.log (q : ℕ)) * radius R.y₀.negShift := by ring
      _ ≤ K.L * radius R.y₀.negShift := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 73 * K.J := by rw [mul_add, RealDep.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hLamEq_6 : K.erA 73 ≤ K.lam :=
            (hK.powLeLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
          have h8Aux := hK.powLeF (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8Aux
          have hLamEqDivEqMulInv : K.erA 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lamStrictBd]) hK.valuePos_3.le
          linarith [fderivAux_19.all]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M14314 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField

variable {A : SmMask} {n : ℕ} {L : LiftData A n}

private theorem lamNonneg_4 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftData.κ₁
  exact ⟨add_nonneg L.S.hValueNonneg_3 (by positivity), by linarith⟩

/-- 利用单调性证明 0 ≤ L.h 等条件。 -/
private theorem topNonneg (hN : L.FieldEqSubmatrixCond) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hk0Aux, hk1Aux⟩ := lamNonneg_4 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ extAux (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJA : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have listHeightLog : 0 ≤ L.h := by
    unfold LiftData.h
    exact div_nonneg (mul_nonneg hl hJA) (by positivity)
  refine ⟨listHeightLog, ?_, ?_⟩
  · unfold LiftData.h
    rw [le_div_iff₀ hNormLeExp]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hh1Impl : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftData.h
      exact div_le_self (by positivity) (one_le_pow₀ extAux)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl hJA) (by linarith)
    unfold LiftData.top
    nlinarith

private theorem oneLeFinInf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftData.finInf z ∧ Real.log (LiftData.finInf z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (LiftData.finInf z) + 1 ∧ 0 ≤ Real.log (LiftData.finInf z) ∧
      (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftData.finInf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftData.finInf z := by exact_mod_cast hu
  have hle : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftData.finInf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftData.finInf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrA) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem logAux_31 (hN : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.SrLam z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hbig, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem oneBound_200 {j : Fin n} (q : Bool × Fin n) : arithmeticAllDegreesForm_4 j q ≤ 1 := by
  unfold arithmeticAllDegreesForm_4
  split_ifs <;> simp

private theorem addLeTop_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hAddLeN : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAddLeN (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have h6Aux : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hAddLeN hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem liftGtCond (cardFinset_3 : BaseLiftCond) (hclosedAux : BddDeg) (hN : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_5 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift realAux_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hLeSupOfLeLeftEq (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j)
      (D + D') (c + c' + 1) := by
  have hS := hclosedAux L hN realAux_2 hLeSupOfLeLeftEq (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hok hX hY
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [inlInr_5, arithmeticAllDegreesForm_4, Pi.single_apply]

/-- 分情况证明和的等式。 -/
private theorem liftGtElim (cardFinset_3 : BaseLiftCond) (cardCond_66 : CardCond_9) (hN : L.FieldEqSubmatrixCond)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (realAux_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hLeSupOfLeLeftEq i₀))
    (h : L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.psIdl) * w l)) (arithmeticAllDegreesForm_4 j) D c) :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
      (fun q => arithmeticAllDegreesForm_4 j (false, q.2)) D (c + 1) := by
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.psIdl) w) (Sum.elim w fun l => (u : A.psIdl) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hdetAux : (Matrix.of fun β β' : Unit => natDeg (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine cardCond_66 L hN (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      arithmeticAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hok ?_ ?_ (by rw [hdetAux]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.arithmeticAllDegreesFormLe.1
  · intro α β
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hdetAux]
    simp only [logNorm, intHt, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

/-- 分情况证明条件 CardCondCond_9。 -/
theorem leTransSize : CardCondCond_9 := by
  intro cardFinset_3 hclosedAux coreAux_99 cardCond_66 lamAux_120 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.arithmeticAllDegreesFormLe.1) hN.size.2.2.2
  have hz0Aux : 0 ≤ z := by linarith
  obtain ⟨hu1, hLam_19, hLam_26, hValueNonneg_92, maxAux_112⟩ := oneLeFinInf hz0Aux
  -- 用 u 代表上式，随后只需处理这个新变量。
  generalize LiftData.finInf z = u at hY hu1 hLam_19 hLam_26 hValueNonneg_92 maxAux_112
  obtain ⟨hk0Aux, -⟩ := lamNonneg_4 hN
  obtain ⟨listHeightLog, hh1Impl, hh2Impl⟩ := topNonneg hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hmainA, htop⟩ := addLeTop_2 hk0Aux hj0 hjn (by linarith) hLam_19 hLam_26 hz0Aux hzJ hh1Impl hh2Impl
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hValueNonneg_52 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hk0Aux) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hk0Aux hValueNonneg_92
  have log161 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.psIdl))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((cardFinset_3 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.psIdl))).1 unfoldLinearIndependentUniqueIffGt
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((cardFinset_3 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hbig : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := liftGtCond cardFinset_3 hclosedAux hN _ _ (fun _ : Unit => (1 : A.psIdl)) j _ _ c c' hD0 hValueNonneg_52
    (logAux_31 hN _ _ _ _ hcard hbig (by
      rintro ⟨(_ | _), k⟩ <;> simp only [inlInr_5, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX log161
  have depAux_133 := coreAux_99 L hN _ _ (fun _ : Unit => (1 : A.psIdl)) j u _ (c + c' + 1)
    (logAux_31 hN _ _ _ _ hcard hbig oneBound_200 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have isLtAux_6 := liftGtElim cardFinset_3 cardCond_66 hN _ _ (fun _ : Unit => (1 : A.psIdl)) () rfl j u _
    (c + c' + 1 + 1) (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) depAux_133
  have hAsIdealIff := lamAux_120 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.psIdl)) _ u _
    (c + c' + 1 + 1 + 1)
    (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) isLtAux_6
  have hfin := (((cardFinset_3 L hN).2 _ _).2 _ _ _ hAsIdealIff).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [arithmeticAllDegreesForm_4, Pi.single_apply]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)

namespace DepMatrixDepCond
variable {A : SmMask} {n : ℕ} (K : RealDep A n)

theorem rowEqOne (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [RealDep.row, K.hMonEqOne]

theorem emptyEq_6 {σ : Type} [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α γ : σ) :
    K.mvPIffEval σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [RealDep.mvPIffEval]
  split_ifs <;> simp [rowEqOne]

theorem rowEq_9 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (v : σ × K.C → ℤ) :
    natDeg (K.mvPIffEval σ) α v = ∑ I, K.row (IntMetricSpaceMulActionDepClass.int α) I * (v (α, I) : A.psIdl) := by
  simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem emptyEq_5 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {α : σ}
    (h : IntMetricSpaceMulActionDepClass.int α = true) (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α v = v (α, ∅) := by
  simp [rowEq_9, RealDep.row, h]

theorem matrixEqTop_4 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    natDeg (matrixAux_31 top bot e w) α v = natDeg w α v + ∑ β with top β = α, e β * natDeg w (bot β) v := by
  simp only [natDeg, matrixAux_31, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem topBotEq_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : topBot_2 top bot c v l = v l := by
  simp [topBot_2, h]

theorem topBotEq {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    topBot_2 top bot c' (topBot_2 top bot c v) = topBot_2 top bot (c + c') v := by
  funext l
  simp only [topBot_2, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem topBotEqV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : topBot_2 top bot 0 v = v := by
  funext l
  simp [topBot_2]

theorem topBotTop {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : ValFinty (topBot_2 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨topBot_2 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [topBot_2, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [topBotEq h, neg_add_cancel, topBotEqV]

theorem topNeBot {σ B : Type} [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {B : Type} [Fintype B]

theorem topBotEqTop {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α (topBot_2 top bot c v) =
      natDeg (K.mvPIffEval σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.psIdl) := by
  rw [rowEq_9, rowEq_9]
  simp only [topBot_2, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [RealDep.val, Finset.sum_mul, RealDep.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem topBotGtAdd {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.psIdl) : TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
      (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)) := by
  refine ⟨topBotTop (topNeBot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), natDeg (K.mvPIffEval σ) (bot β) u = u (bot β, ∅) :=
    fun β u => emptyEq_5 K (hk β).2 u
  have hs : ∀ β, topBot_2 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    topBotEq_2 top bot c v fun β' => topNeBot hk β' β
  rw [matrixEqTop_4, matrixEqTop_4, topBotEqTop K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] in
theorem matrixCond_37 {𝒜 : Type} (P : A.PrA) (w : σ → 𝒜 → A.psIdl)
    (h : ∀ g : σ → APF.ResGeo.PFC P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    MatrixCond_2 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

/-- 改写后证明关于矩阵的断言。 -/
theorem topBot_4 {σ : Type} [Finite σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (e : B → A.psIdl) (P : A.PrA) :
    MatrixCond_2 P (matrixAux_31 top bot e (K.mvPIffEval σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine matrixCond_37 P _ fun g hg => ?_
  have h1 : ∀ γ, IntMetricSpaceMulActionDepClass.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [matrixAux_31, emptyEq_6, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IntMetricSpaceMulActionDepClass.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [matrixAux_31, emptyEq_6, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IntMetricSpaceMulActionDepClass.int α
    · simp [h1 α hα']
    · simp [matrixAux_31, emptyEq_6, Ne.symm hα, htop _ α hα']
  · simp

/-- 分情况证明 FrameInjectiveIntBotData K σ。 -/
theorem frameMatrixCond : FrameInjectiveIntBotData K σ where
  frame P := by
    refine matrixCond_37 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [emptyEq_6, Ne.symm hα]) (by simp)] at this
    simpa [emptyEq_6] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change natDeg (K.mvPIffEval σ) (f β) v = _
    rw [rowEq_9, rowEq_9, hk]
    rfl
  add α γ u hNeA hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨powNeZero (updateTop α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [powNeZero, updateTop, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [powNeZero, updateTop, Function.update_apply, hNeA.symm]
      · simp [powNeZero, updateTop, Function.update_apply, h1]
    · simp only [matrixEqTop_4, rowEq_9]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, powNeZero, updateTop,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          (add_right_inj)]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [powNeZero, updateTop, hβ, Ne.symm hβ]
  mvPDvdEval top bot c hsep := by
    refine ⟨fun v => ?_, topBotTop (fun β β' => hsep.2 β β') c, fun hk e => topBotGtAdd K hk c e⟩
    rw [topBotEq (fun β β' => hsep.2 β β'), add_neg_cancel, topBotEqV]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem matrixDepEqMatrix (z : ι → K.C → ℤ) : matrixDep_4 K dep z = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic.G.InrD.submatId β))) (K.mvPIffEval (mat2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, matrixAux_31]

theorem addNeRat (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]

end DepMatrixDepCond

open DepMatrixDepCond in
/-- 逐点验证条件 DepCondCond_25。 -/
theorem depInt : DepCondCond_25 := by
  intro A n K
  refine ⟨fun σ _ _ _ => frameMatrixCond K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : InrD dep, IntMetricSpaceMulActionDepClass.int (((β, false) : mat2 dep)) = false ∧
      IntMetricSpaceMulActionDepClass.int (((β, true) : mat2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := topNeBot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, matrixDepEqMatrix K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, RealDep.val]
  · funext v l
    simp [matrixDep_3, topBot_2]
  · simp only [matrixDep_3]
    rw [topBotEq hsep]
    have h0 : ((fun β : InrD dep => z (Arithmetic.G.InrD.submatId β)) + fun β => (-z) (Arithmetic.G.InrD.submatId β)) = 0 := by
      funext β I
      simp
    rw [h0, topBotEqV]
  · have he : (fun β : InrD dep => K.val ((z' + z) (Arithmetic.G.InrD.submatId β))) =
        fun β => K.val (z' (Arithmetic.G.InrD.submatId β)) + K.val (z (Arithmetic.G.InrD.submatId β)) := by
      funext β
      rw [Pi.add_apply, addNeRat]
    rw [matrixDepEqMatrix, matrixDepEqMatrix, he]
    exact topBotGtAdd K hk _ _
  · rw [matrixDepEqMatrix]
    exact topBot_4 K hk _ P

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M82505 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)

namespace DepForAllDataCond

theorem arithmeticEq_10 {F' : Type} [Field F'] (B : GsGeo F') (g : sgEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp

/-- 以 (1 / (K.Q : ℝ) ^ 15) ^ 2 为上界。 -/
theorem powBoundAux_764 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {α : Type} (x : sm6 α)
    (htLeRk : saMvP2 x ≤ K.Q) :
    (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (saMvP2 x : ℝ) ≤ K.Q := by exact_mod_cast htLeRk
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.powBd2 32) (hK.relLe (by norm_num))
  have e₂ : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (saMvP2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powEq_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.powBoundAux_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powBd2 31)
  rw [e₅]
  linarith

end DepForAllDataCond

open DepForAllDataCond in
/-- 逐步推得条件 DepCondCond_22。 -/
theorem fixDep : DepCondCond_22 := by
  intro _ fix liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V x hx htLeRk
  have hat : x.ForAllA fun i => a.submodAux_47 (V.val i) (V.valBd2 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).1) hx
  have hc : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundAux_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((saMvP2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtE⟩ := (liouvilleAux_8 a hK hS).1 V.val V.valBd2 _ _ x hat hc
  have hfix : SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => V.valBd2 i P E :=
    (fix K dep).2 V.valBd2 x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10) hdim), fun P hP logHt8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  have hd := hDepGtE P hP logHt8
  refine ⟨(N : ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.valBd2 i P E), fun h hh => ?_, ?_⟩
  · change (A.rkBd P).actFil h _ = _
    rw [GsGeo.sgAbsEq, arithmeticEq_10 _ h (hfix P hP E hE.1 h hh)]
  · rw [SmMask.resE, APF.RMA.distE, SmMask.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2F.ofLatEl (A.polyE P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.valBd2 i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [APF.L2F.InfEqLeftStep.dist19]
      exact (hd E hE).trans (powBoundAux_764 hK x htLeRk)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powBd2 15)).le
    have h₁ := dist_nonneg (x := L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (y := L2F.ofLatEl (x.eval fun i => V.valBd2 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (L2F.ofLatEl (x.eval fun i => V.valBd2 i P E)) = δ at key h₁ ⊢
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M86673 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

variable {A : SmMask} {n : ℕ} {L : LiftData A n}

private theorem hmarkedLe (h : L.FieldEqSubmatrixCond) : (2 : ℝ) ≤ L.U := by
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  linarith

private theorem powBoundAux_917 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (hmarkedLe h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h)) hk.ne')

private theorem oneLeLam (h : L.FieldEqSubmatrixCond) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h))

private theorem lamBound_3 (h : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam := (oneLeLam h 30).trans h.lam.1

private theorem valueNonneg_113 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem valueNonneg_58 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem topNonneg_2 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (valueNonneg_113 h)

private theorem mulLeTop_7 (h : L.FieldEqSubmatrixCond) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (oneLeLam h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (valueNonneg_58 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftData.top]; ring

private theorem finLab_2 (h : L.FieldEqSubmatrixCond) {y : A.M.F} {E : ℝ} (hy : A.FamInter L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.SmH y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.arithmeticAllDegreesFormLe.1]) 15)).trans h.low.1
  have hMaxBound_2 : 2 * L.top ≤ L.S.TrdegOverCondition :=
    (mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num : 0 < 16)) (topNonneg_2 h)).trans
      h.low.2.1
  exact ⟨fin, BinFm.IntStep.mono lab hρ, hD.trans (hE.trans hMaxBound_2)⟩

/-- 逐步推得 L.S.lamBinEnt ≤ L.h。 -/
private theorem leOrGtMulNonposOfNonposOfNonnegLe (h : L.FieldEqSubmatrixCond) : L.S.lamBinEnt ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (valueNonneg_58 h)
  have hR : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [hmarkedLe h]) 3
  have hsq : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hAlgebraMapEqMulLeMul : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := powBoundAux_917 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hNormLeExp.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have hJA : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (valueNonneg_113 h) (one_le_pow₀ (lamBound_3 h))
  rw [LiftData.h, le_div_iff₀ hNormLeExp, SubRead.lamBinEnt]
  calc 2 * L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hAlgebraMapEqMulLeMul hc₀
    _ ≤ L.J := h.powLeAdd
    _ ≤ _ := hJA

private theorem submatrixLeTrace (h : L.FieldEqSubmatrixCond) : L.S.algIndepEqZero ≤ L.ε / 2 := by
  have hMinGt_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [hmarkedLe h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftData.ε, le_div_iff₀ hMinGt_2]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num)) hMinGt_2.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem addBound_132 (h : L.FieldEqSubmatrixCond) (h0 : 0 ≤ L.S.lamBinEntropy_2) : L.S.lamBinEntropy_2 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (oneLeLam h 15)).trans h.lamBinEntropy_2.1

private theorem spanLeW (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.real18 - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.real18 - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (powBoundAux_917 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.arithmeticOrder.2.2.1

private theorem maxBound_18 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (spanLeW h hk)
  have : 0 ≤ (n : ℝ) * L.S.real18 := mul_nonneg (Nat.cast_nonneg _) h.arithmeticOrder.2.2.2.1
  linarith

/-- 逐点验证条件 HeightTransferCond_25。 -/
theorem transferFinish : HeightTransferCond_25 := by
  intro finishAux transfer finishAux_6 finishAux_5 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZImpl
  have K := finishAux L.S
  have hInlEqArith : LocMes (Z ∘ Sum.inl) z 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inl
  have hInrEqArith : LocMes (Z ∘ Sum.inr) z' 0 := Arithmetic.E.arithmeticElimInr.1 Z _ 0 hZImpl .inr
  obtain ⟨y₁, obj₁, hObjLift_2⟩ := lift _ hInlEqArith
  obtain ⟨y₂, obj₂, hObjLift⟩ := lift' _ hInrEqArith
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.logLeRk
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.logLeRk
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.logLeRk
  have ht := ok.ht
  have hLow4 : L.S.SmH y₁ := finLab_2 hL obj₁ (by linarith [mulLeTop_7 hL hc₁])
  have hLow5 : L.S.SmH y₂ := finLab_2 hL obj₂ (by linarith [mulLeTop_7 hL hc₂])
  obtain ⟨hZeroSmul, hTransfer_13, hTransfer_12⟩ := transfer L.S y₁ y₂ hLow4 hLow5
  have rep : L.S.SmBd Z (inlInr_4 w w') (inlInr_5 a a') (APF.RMA.box y₁ y₂)
      (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2) := by
    refine K.mono (K.and (K.and hObjLift_2 hObjLift) hTransfer_12) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := finishAux_5 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZImpl.1 _) (fun α => hZImpl.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, opTgt⟩ := r
    refine ⟨fr, fun E hE => opTgt E ?_⟩
    obtain ⟨u, valLtOne3⟩ := hE
    exact ⟨u, valLtOne3.trans (by linarith [hL.arithmeticOrder.1])⟩
  have evalEqZero_3 : L.S.FamA Z L.π := by
    intro P hP
    obtain ⟨E, u, valLtOne3⟩ := (finishAux_6 Z _ L.x hZImpl).1 L.S ok.facBd P hP
    exact ⟨E, u, valLtOne3.trans (spanLeW hL ok.card)⟩
  obtain ⟨g, hg⟩ := (finishAux_6 Z _ L.x hZImpl).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : eNNRealId (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [eNNRealId]
  rw [e] at hg
  have off : saMvP (submodAux_21 g (eNNRealId id Z)) Z L.π := le_trans hg (maxBound_18 hL ok.card)
  have hDle : A.D (APF.RMA.box y₁ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [leOrGtMulNonposOfNonposOfNonnegLe hL]
  obtain ⟨hIntegrableOnGtRel_2, -, -⟩ := obj₁
  obtain ⟨hIntegrableOnGtRel, -, -⟩ := obj₂
  obtain ⟨y, hFinishInlInr_2, hFinishInlInr⟩ := finish L hL Z Z id (inlInr_4 w w') (inlInr_4 w w')
    (inlInr_5 a a') (APF.RMA.box y₁ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2)
    one_pos (hIntegrableOnGtRel_2.box hIntegrableOnGtRel) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) evalEqZero_3 hZImpl.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hFinishInlInr_2, K.mono hFinishInlInr (by push_cast; linarith [addBound_132 hL hTransfer_13]) fun P _ hq => ?_⟩
  obtain ⟨fr, opTgt⟩ := hq
  exact ⟨fr, fun E hE => (opTgt E hE).trans (by push_cast; linarith [submatrixLeTrace hL])⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 DependsMes)
open Arithmetic.E.UFRep (eNNRealId)

namespace ElimLogCond_2

variable {𝒜 : Type}

def inlInr_50 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)

theorem inlInr_73 (u : ℕ) : ValFinty (inlInr_50 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [inlInr_50, Pi.add_apply]
    ring
  · funext α
    simp [inlInr_50]

theorem inlInrGtElim [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    TopBotCond (inlInr_50 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨inlInr_73 u, fun _ v => ?_⟩
  simp only [natDeg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inlInr_50,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩

end ElimLogCond_2

open ElimLogCond_2 in
/-- 逐步推得条件 CardCondCond_6。 -/
theorem finishHlift : CardCondCond_6 := by
  intro finishAux finishAux_3 finishAux_6 finishAux_10 finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZImpl
  obtain ⟨-, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    arithmeticElimInr_2, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexpAux : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.arithmeticOrder.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hIsProbabilityMeasureEqUnfold := hL.arithmeticOrder.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have inlInr : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.real18 - L.x)).le
  have finsuppSingle_53 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) :=
          mul_le_mul h1 hexpAux (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  have hCardEqBy_49 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
    refine le_trans ?_ hIsProbabilityMeasureEqUnfold
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJA : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftData.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lamBinEntropy_2.2.2.1
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq (∅ : Finset MAI) z₂
  have hVc : LocMes V z₂ 0 := leOfEq hV
  obtain ⟨y, hy, hLevelMapEqBy⟩ := hlift V hVc
  have prodMulDistribHprod := finishAux_10 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) V = eNNRealId (inlInr_50 u) V := rfl
  rw [happ] at prodMulDistribHprod
  obtain ⟨g, hg⟩ := hZLoc _ Z z _ 0 prodMulDistribHprod hZImpl
  have hoff : saMvP (submodAux_21 g (eNNRealId (inlInr_50 u) V)) Z L.π := by
    unfold saMvP at hg ⊢
    linarith
  have hfam : L.S.FamA V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (finishAux_6 V z₂ L.x hVc).1 L.S hok.facBd P hP
    exact ⟨E, arithmeticElimInr_2 _ V E _ _ hE hCardEqBy_49⟩
  have hrep : L.S.SmBd V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (finishAux L.S).mono hLevelMapEqBy le_rfl fun P hP hq => ?_
    exact (finishAux_3 L.S P V _ a y _ _ hP hq).opTgt y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.arithmeticOrder.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hHy_5⟩ :=
    finish L hL V Z (inlInr_50 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (inlInrGtElim u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (finishAux L.S).mono hHy_5 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (finishAux_3 L.S P Z _ a y' _ _ hP hq).opTgt y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField Module Arithmetic.modularCard

variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_48 : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem logBound_462 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ logFinrank_2 F := by
  have := valueNonneg_48 (F := F)
  unfold logFinrank_2
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem valueNonneg_211 : 0 ≤ logFinrank_2 F :=
  le_trans (by positivity) (logBound_462 (F := F))

private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem emptyEq_7 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem valueEqZero_330 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [varLocalHeight, h]

private theorem valueEqZero_390 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [varLocalHeight, h]

private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (varLocalHeight x) := by
  rw [varLocalHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem oneLeExpExpLe {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : BasisFinrankHouseGramSchmidtData F ω)
    (j : Fin (finrank ℚ F)) : varLocalHeight (ω j) ≤ logFinrank_2 F := by
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp valueNonneg_48
  calc varLocalHeight (ω j) ≤ Real.log (expLog F * Real.exp (logRootDiscr F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.normLeHeight j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, expLog, Real.log_exp]
    _ ≤ logFinrank_2 F := by
        unfold logFinrank_2
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

/-- 分情况证明条件 TypCondCond。 -/
theorem basisFinrank_2 : TypCondCond := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hd0Aux : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := emptyEq_7 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clogLeMul _ hd0Aux, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact valueEqZero_330.trans_le valueNonneg_211
      | some j => exact oneLeExpExpLe hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact valueNonneg_211
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (logFinrank_2 F + varLocalHeight x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : expLog F ≤ Real.exp (logFinrank_2 F) :=
            Real.exp_le_exp.2 logBound_462
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ expLog F * house (x : F) := hω.hReprLeExpLog x j
            _ ≤ Real.exp (logFinrank_2 F) * Real.exp (varLocalHeight x) :=
              mul_le_mul hS (houseLeExp x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (logFinrank_2 F + varLocalHeight x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end
end
