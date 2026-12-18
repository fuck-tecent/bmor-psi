import Conjectures.Goldbach.AlreadFourTerm.Abc.RankWeights
import Conjectures.Goldbach.AlreadFourTerm.Abc.GradedMonomials
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M34584 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
theorem negAddRevEq_3 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
theorem dependsOnAux_10 {Γ : Type} {E : MSS → Γ} {J J' : Finset MAI} (h : DependsOn E (J : Set MAI)) (hJA : J ⊆ J') :
    DependsOn E (J' : Set MAI) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (hJA (Finset.mem_coe.1 hi)))
theorem val6 {ι : Type} (W : Finset ι) (q : ι → Finset MAI → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset MAI, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, hJA⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right hJA
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)
theorem xLeSqrt_3 {X r D δ : ℝ} (hClBallMem : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have hAddNeZero : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) hAddNeZero 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ hClBallMem hB two_ne_zero).1 hsq
theorem powEqDist {A : AGG} (g : sgEquiv) (y : A.M.F) :
    radius ((APF.RMA.box (y) (g • y))).negShift ^ 2 = 4 * radius y.negShift ^ 2 - dist y (g • y) ^ 2 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hnm : radius (g • y).negShift = radius y.negShift := CastSeparable.isoEqEq3 g y
  have spanUniv_33 : (g • y).mom1 = y.mom1 := GsGeo.sgMatEq A.toGsGeo g y
  have e1 := RMA.powEqMat y.negShift (g • y).negShift
  have e2 := RMA.intIoi y.negShift (g • y).negShift
  have e3A : dist y (g • y) ^ 2 = dist y.negShift (g • y).negShift ^ 2 := by
    rw [L2F.distE12 hm y (g • y), spanUniv_33]; ring
  rw [← negAddRevEq_3]
  rw [hnm] at e1 e2
  linarith
theorem heightTransferHlocMon (hR : HeightTransferSubmodCond) (hX : SubmodSubgroupEquivCond_4) (hD : MetricSpaceMulActionCond) (hF : SubgroupEquivDisjointCond) : SubgroupEquivCardCond := by
  classical
  have hT : HtTransferA := hR.2.2.2.1
  have hlocMon : SubgroupEquivSupportMonom := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m finrankLog_3 withTopAux_4 he hAddLeFoldl
  obtain ⟨onePtD, cAux_3, hDy⟩ := id finrankLog_3
  have transferAux_4 : ∀ g : sgEquiv, S.SmH (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := hlocMon d y S.ratFuncSubmodule g onePtD cAux_3
    exact (show A.IsFinGenerated (g • y) ∧ BinFm.IntStep (g • y) S.ratFuncSubmodule ∧ d.D (g • y) ≤ S.TrdegOverCondition from ⟨a, b, c.le.trans hDy⟩)
  have htrAux : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have algMap147 : ∀ (P : Nat.Primes) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
  obtain ⟨N₀, hN₀⟩ := val6 S.W (fun P J => P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧ (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧
      dist (A.reduceFil P y) w ≤ e)
    (fun P J J' hJA hq hP => by
      obtain ⟨Γ, E, w, hE, hrestA⟩ := hq hP
      exact ⟨Γ, E, w, dependsOnAux_10 hE hJA, hrestA⟩)
    (fun P hP => by
      by_cases logHt8 : P ∈ B1A
      · exact ⟨∅, fun h => absurd logHt8 h⟩
      · obtain ⟨Γ, E, w, overIndep_2, hfix, hdist⟩ := h1 P hP logHt8
        obtain ⟨J, hJA⟩ := overIndep_2.1
        exact ⟨J, fun _ => ⟨Γ, E, w, hJA, overIndep_2, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ B1A → ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset MAI) : Set MAI) ∧ Indep E (ResGeo.smSz I) ∧
      (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e := fun P hP logHt8 => by
    obtain ⟨Γ, E, w, hE, hrestA⟩ := hN₀ P hP logHt8
    exact ⟨Γ, E, w, dependsOnAux_10 hE Finset.subset_union_right, hrestA⟩
  obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' => Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have hsub1Impl : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have oneInfty2 : DisjointRenamingCond I g := by
    unfold DisjointRenamingCond; exact ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
  obtain ⟨g', N', hNN', hfarAux, homMove⟩ := hF y onePtD (I ∪ N₀)
  obtain ⟨MatDet, frameAux_3, h3⟩ := hT S y (g' • y) finrankLog_3 (transferAux_4 g')
  obtain ⟨P, hPW, logHt8⟩ : ∃ P ∈ S.W, P ∉ B1A ∪ MatDet := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ B1A ∪ MatDet from fun P hP => hno P hP)
    have hc2Aux := Finset.card_union_le B1A MatDet
    have hc : (S.W.card : ℝ) ≤ B1A.card + MatDet.card := by exact_mod_cast hc1.trans hc2Aux
    have h0 : (0 : ℝ) ≤ MatDet.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at logHt8
  obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN P hPW logHt8.1
  obtain ⟨-, -, lamAux_82, -⟩ := h3 P hPW logHt8.2
  rw [algMap147 P g'] at lamAux_82
  have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
  have hIndepEqHNN : Indep (moveVar g' E) E := ResGeo.indepA (homMove E primesAux_23) primesAux_23 hNN'.symm
  have heq := hD E w g g' hfix hGDivisibility.1 hIndepEqHNN
  have hlip : dist (A.reduceFil P y) (A.reduceFil P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.distBd3 P).dist_le_mul y (g • y)
  rw [algMap147 P g] at hlip
  have a1 := dist_triangle4 w (A.reduceFil P y) (g • A.reduceFil P y) (g • w)
  have a2 := dist_triangle4 (A.reduceFil P y) w (g' • w) (g' • A.reduceFil P y)
  have b1A := dist_smul g (A.reduceFil P y) w
  have b2A := dist_smul g' w (A.reduceFil P y)
  have b3A := dist_comm w (A.reduceFil P y)
  have hd' : Real.sqrt 2 * radius y.negShift ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * radius y.negShift := mul_nonneg (Real.sqrt_nonneg _) (RMA.valNN _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [hfarAux, mul_pow, hs]
  have hchain : Real.sqrt 2 * radius y.negShift - (4 * e + S.algIndepEqZero) ≤ dist y (g • y) := by linarith
  have hnorm : radius ((APF.RMA.box (y) (g • y))).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) :=
    xLeSqrt_3 (RMA.valNN _) (RMA.valNN _) (by linarith) dist_nonneg (powEqDist g y) hchain
  obtain ⟨B2A, hB2, h2⟩ := hT S y (g • y) finrankLog_3 (transferAux_4 g)
  refine ⟨g, oneInfty2, hnorm, ?_⟩
  unfold SmBd2 Frobenius.EvalGtNcard
  refine ⟨B1A ∪ B2A, ?_, fun Q hQ hQLeB => ?_⟩
  · have hc := Finset.card_union_le B1A B2A
    have hc' : ((B1A ∪ B2A).card : ℝ) ≤ B1A.card + B2A.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at hQLeB
    obtain ⟨Γ, E, w, primesAux_23, overIndep_2, hfix, hdist⟩ := hN Q hQ hQLeB.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ hQLeB.2
    rw [algMap147 Q g] at h2b
    have hGDivisibility := hX E I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl (dependsOnAux_10 primesAux_23 hsub1Impl) hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g E) E, (APF.RMA.box (w) (g • w)), hGDivisibility.2, fun h hh => ?_, ?_⟩
    · have hA : moveVar h (moveVar g E) = moveVar g E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h E = E := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show moveVar g⁻¹ (moveVar h (moveVar g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • ((APF.RMA.box (w) (g • w))) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.res Q) h w (g • w)
        _ = (APF.RMA.box (w) (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q ((APF.RMA.box (y) (g • y)))) ((APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y))) ((APF.RMA.box (w) (g • w)))
      linarith
theorem arithmeticFilter_3 : ArithCond_108 := fun _ _ hR hX hD hF => heightTransferHlocMon hR hX hD hF
end Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval
end
end
/- P.M99027 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.Indep
open APF APF.ResGeo Arithmetic.E.UnivFilterH
def elimBound_3 (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) (ω : MSS) : MSS :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n
theorem elimBoundEq_20 (I : Finset MAI) (ω : MSS) : elimBound_3 I (smSz I ω) ω = ω :=
  funext fun n => by
    unfold elimBound_3
    split_ifs with h
    · rfl
    · rfl
theorem elimBoundEq_19 {I : Finset MAI} {t : (n : I) → Fin (CoordAlph.size (n : MAI))} {ω : MSS} (h : smSz I ω = t) :
    elimBound_3 I t ω = ω := h ▸ elimBoundEq_20 I ω
theorem dependsOnGtElimBound {Γ : Type} {E : MSS → Γ} {I K : Finset MAI}
    (hE : DependsOn E ((I ∪ K : Finset MAI) : Set MAI)) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    DependsOn (fun ω => E (elimBound_3 I t ω)) (K : Set MAI) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold elimBound_3
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)
theorem submodSizePos (I : Finset MAI) (t : (n : I) → Fin (CoordAlph.size (n : MAI))) :
    0 < eventProb (fun ω => smSz I ω = t) :=
  ExpDep.valPos22 ((ExpDep.locSmSz I).comp (· = t)) (ω := extendZero I t) (ExpDep.smSzEqX I t)
theorem disjointMonoRight : SubmodSubgroupEquivCond_4 := by
  intro Γ E I K K' g hDisjointEqDisjointUnionRight hKInclusion hDepPos_3 hex hind
  classical
  have hIK : Disjoint I K := hDisjointEqDisjointUnionRight.mono_right Finset.subset_union_left
  have hGDivisibility : moveVar g (smSz I) = smSz I :=
    ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming hex).1 hDisjointEqDisjointUnionRight.symm (ExpDep.dependsSz I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (fun ω => E (elimBound_3 I t ω) = b) (K : Set MAI) := fun b t =>
    ExpDep.dependsOn3 (dependsOnGtElimBound hDepPos_3 t) (ExpDep.dependsGt _ (· = b))
  have integralClosureAdjoin : ∀ (a : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      DependsOn (moveVar g fun ω => E (elimBound_3 I t ω) = a) (K' : Set MAI) := fun a t => by
    have := ResGeo.EquivPermH.dependsOn4 hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (elimBound_3 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have algebraicClosureAux_18 : ∀ t : (n : I) → Fin (CoordAlph.size (n : MAI)),
      DependsOn (fun ω => smSz I ω = t) (I : Set MAI) := fun t =>
    ExpDep.dependsOn3 (ExpDep.dependsSz I) (ExpDep.dependsGt _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => E (elimBound_3 I t ω) = b) = eventProb (fun ω => E ω = b) := fun b t => by
    have h1 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) = eventProb (fun ω => E ω = b) * eventProb (fun ω => smSz I ω = t) :=
      hind.2.2 b t
    have h2 : eventProb (fun ω => E ω = b ∧ smSz I ω = t) =
        eventProb (fun ω => smSz I ω = t) * eventProb (fun ω => E (elimBound_3 I t ω) = b) := by
      rw [← ExpDep.mul115 (algebraicClosureAux_18 t) (hB b t) hIK]
      exact ExpDep.propextSmEq fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [elimBoundEq_19 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [elimBoundEq_19 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (submodSizePos I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (CoordAlph.size (n : MAI))),
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t) * (eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b)) := fun a b t => by
    have hDependsOnEqLoc : DependsOn (fun ω => E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)
        ((K ∪ K' : Finset MAI) : Set MAI) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (integralClosureAdjoin a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) =
        eventProb (fun ω => smSz I ω = t ∧ (E (elimBound_3 I t ω) = b ∧ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω)) := by
      refine ExpDep.propextSmEq fun ω => and_congr_right fun x => ?_
      have x' : smSz I (g.1.symm ω) = t := (congrFun hGDivisibility ω).trans x
      have s1 : (moveVar g E ω = a) ↔ moveVar g (fun ω => E (elimBound_3 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (elimBound_3 I t (g.1.symm ω)) = a
        rw [elimBoundEq_19 x']
      rw [s1, elimBoundEq_19 x, and_comm]
    rw [e1, ExpDep.mul115 (algebraicClosureAux_18 t) hDependsOnEqLoc hDisjointEqDisjointUnionRight,
      ExpDep.mul115 (hB b t) (integralClosureAdjoin a t) hKInclusion.symm,
      locE2 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (eventProb fun ω => E ω = b)]
  have hLoc : ∀ a b : Γ, Loc (fun ω => moveVar g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.locA g).evalEqZero hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have valLtOne7 : ∀ a b : Γ, eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) =
      eventProb (fun ω => E ω = a) * eventProb (fun ω => E ω = b) := fun a b => by
    rw [← ExpDep.sum27 (ExpDep.locSmSz I) (hLoc a b) (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      ExpDep.iccEqW (ExpDep.locSmSz I) fun _ => Finset.mem_univ _, one_mul]
  have sr22 : ∀ a : Γ, eventProb (fun ω => moveVar g E ω = a) = eventProb (fun ω => E ω = a) := fun a =>
    locE2 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.locA g, hind.1, fun a b => by rw [valLtOne7, sr22]⟩,
    (hind.1.locA g).evalEqZero hind.1, ExpDep.locSmSz I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b) ∧ smSz I ω = t) =
      eventProb (fun ω => smSz I ω = t ∧ (moveVar g E ω = a ∧ E ω = b)) :=
    ExpDep.propextSmEq fun ω => by rw [Prod.ext_iff, and_comm]
  have e3A : eventProb (fun ω => ResGeo.pairV (moveVar g E) E ω = (a, b)) = eventProb (fun ω => moveVar g E ω = a ∧ E ω = b) :=
    ExpDep.propextSmEq fun ω => Prod.ext_iff
  rw [e2, e3A, triple, valLtOne7, mul_comm]
theorem locAux_39 : MetricSpaceMulActionCond := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : SameLaw (moveVar g E) (moveVar g' E) := fun c =>
    (ExpDep.locA6 h1.2.1 g c).trans (ExpDep.locA6 h1.2.1 g' c).symm
  obtain ⟨γ, hSubMemIdeal_2, vecVec⟩ := ExpDep.residualEqLog (h1.1.evalEqZero h1.2.1) (h2.1.evalEqZero h2.2.1)
    (ExpDep.extIffHE h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ vecVec
  have hk : moveVar (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun hSubMemIdeal_2 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have hCardLeG_3 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, hCardLeG_3]
theorem arithmeticCond_31 : ArithCond_106 := fun _ _ => disjointMonoRight
theorem locAux_31 : ArithCond_113 := fun _ _ => locAux_39
end Arithmetic.E.UnivFilterH.WinWt.Indep
end
end
/- P.M40608 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.CountCore
theorem arithmeticBddDegree : LiftCountCond := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mBImpl at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4Impl : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0Aux : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with ratFunc_83
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0Aux : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1Aux : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0Aux.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1Aux two_ne_zero
  have hxTAux : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFtImpl⟩ := valueNeZero_59 (n := n) (m := m) hp hx1
  set F := eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) with hArgEq
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := addGeMul (l := l) hp hxTAux hT i
    apply equivEqZero l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4Impl]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T))
        = 2 ^ (l + b) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => a.wt (wittVector_8 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) ≤ 2 * F := by
    intro i
    have hu := mat88 (u := h + c') hp hz h4.le i
    apply equivEqZero h
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_10 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)))
        = 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => 2 * (h + c') * T < a.wt (wittVector_8 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4Impl, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3A : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := wittVector_35 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := sumLeSumOfSubsetOfNonnegLogNonnegLe (m := m) (z ^ 2) (wittVector_18 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wyA p i0)) with hS
    have hE2Aux : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply equivEqZero (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wyA p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => a.wt (wittVector_8 p i) < l * T)) ≤ F := by
    apply equivEqZero b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3A : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))) ≤ F := by
    apply equivEqZero c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * eNNRealLeMetric (m := m) (z ^ 2)
          (wittVector_18 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3A e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [sumEqPow_3]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3A
  have ltTransPolyEqLt : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFtImpl (by norm_num)
  by_contra hNeA
  push Not at hNeA
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => a.wt (wittVector_8 p i) < l * T)
        + ∑ i : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (wittVector_8 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wyA p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd ltTransPolyEqLt (not_lt.2 this)
end Arithmetic.E.MonicCond.WinWt
end
end
/- P.M67024 -/
section
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open MvPolynomial APF.PPM.WCP Arithmetic.E.MonicCond
section exMatDiagonal
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem grpEqDep (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    grpOver p dep K (X l) = X (FinsuppWt.numEqOne h0 l) ^ p ^ (dep l - 1) := by
  rw [grpOver, aeval_X, ← FinsuppWt.aevalIdEqZero (p := p) (FinsuppWt.numEqOne h0 l)]
  rfl
omit [DecidableEq ι] in
private theorem hNeIsHomog_2 (h1 : ∀ l, dep l = 1) {Q : psIdl K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ smDep2 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ grpOver p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := FinsuppWt.supp3 (grpEqDep (p := p) h0) (R := Q) fun b _ =>
    FinsuppWt.neZeroLeLog (fun l l' hl => congrArg (fun w : inrE dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hNeA : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdegAux : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← FinsuppWt.depFinsupp (p := p) h0]
    exact depIffSupp2.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hNeA
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hNeA, fun b hb => ?_, hdegAux a ha, hh⟩
  exact_mod_cast (hdegAux b (mem_support_iff.2 hb)).trans (hdegAux a ha).symm
private theorem elimEq_18 [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : psIdl K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ smDep2 p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : psIdl K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ smDep2 p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ depAux_49 p dep _ K Q' ∈ idealDep p 2 Q := by
  let y : inrE dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hSymplecticGroupMembership, hle₁, hPowBd73, hs₁⟩ := depDistinct hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := submodDepDistinct hy hy0 hQ₁ hSymplecticGroupMembership hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := FinsuppWt.valNonneg67 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact idealDepBound_2 hPowBd73 hD'
end exMatDiagonal
theorem algebraicClosureCharP : FacMonic2 := by
  unfold FacMonic2
  intro S
  induction S with
  | zero =>
    intro N₁
    show PrimeCharPCond_46 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hLe_74.trans_le hN), FinsuppWt.qMemIdealDep (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [addEqMax_3]
    have hκ := ih (inlA2 N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hLe_74, rfl⟩ := hNeIsHomog_2 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hLe_74.trans_le hN)), FinsuppWt.qMemIdealDep (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2Aux : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elimEq_18 hl2Aux hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0Aux, hS'⟩ := FinsuppWt.updateLeS h0 hl2Aux hS
    obtain ⟨h, δ, hh, hδ, hMulBound_30, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0Aux hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hMulBound_30, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depEqGrpOver hle h0Aux h, h2]
    exact idealDepBound_2 hD (depLiftMem hle hb)
theorem submodDistinctSupportNonempty_2 : MonicCondCond_2 := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depA 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end Arithmetic.E.MonicCond.WinWt
end
end
/- P.M60974 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond.WinWt
open Arithmetic.E.MonicCond
open WVD WVD.EmbDomainInjectiveTsumSum in
theorem outPrime_3 : ArithMonicCondCond_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actEqY (A := ProjH n m) (C := Option (Fin q) × IsCMCond_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMemL p n m l c T cc.2) hx0 hx1
    (by rw [isCMCondEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialCondArith (hsome b) i,
    fun b e i0 i => arithActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialCondArith_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supEqEqD (supportedMembership_4 u) hd
  have hupAux : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialCondArith hnone i (supId a) (by rwa [arEqEval, depEqQ])
    rwa [finsuppEq_24] at this
  rw [finsuppEq_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupAux i
    _ = n * ((l + c) * T) := by simp
open APF.PPM.WCP in
theorem mulLeMulRightMatrix : ArithMonicCondCond_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  · have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end Arithmetic.E.MonicCond.WinWt
end
end
/- P.M18023 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodPrimesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem evalAddMonoidHomZMod_2 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod q}
    (h : ResGeo.LocU (fun ω α => E α ω)) (β : σ) : ResGeo.LocU (E β) :=
  h.comp (ResGeo.cardEqSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c => ⟨fun _ => c, rfl⟩)
section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
theorem subsingletonElimGt_2 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ) (hF : ResGeo.LocU (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl
theorem distLeSum_8 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(ResGeo.H fun ω => E β ω - E' β ω) := by
  rw [subsingletonElimGt_2 hz E a β hE, subsingletonElimGt_2 hz E' a β hEImpl]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (evalAddMonoidHomZMod_2 hE β) (evalAddMonoidHomZMod_2 hEImpl β)
theorem distLeSum_7 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0) (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hEImpl hc, show E ∘ i = E' ∘ i from funext fun x => x.elim, dist_self]
      simp
    | insert β s hβ ih =>
      have hspImpl : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hspImpl, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ]
      exact (distBd _ _ _ _).trans (add_le_add (distLeSum_8 hz E E' a β hE hEImpl) ih)
  simpa using hsplit Finset.univ
end
theorem hEHu : HeightTransferCond_28 := by
  intro hV isAffineOpen_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPAux_6, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hEImpl
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hConstantCoeffEqZero_3 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have diffExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.real18 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * (n * S.real18) := by
    intro α
    have h1 := hPAux_6 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp0 hConstantCoeffEqZero_3)
    linarith
  refine (distLeSum_7 (S.lam3 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.real18)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.binBd (p + p') := by
        rw [Frobenius.binBd, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring
end Arithmetic.E.InlH.WinWt.SubmodPrimesCond_2
end
end
/- P.M72367 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZeroTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
lemma unfoldIfPosEq (κ : ℝ) (x y : σ × Fin n) : cardEqT σ n κ x y = cardEqT σ n κ y x := by
  unfold cardEqT
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]
lemma unfoldSumCommEq (S : Frobenius d n) (a b : σ × Fin n → ℝ) : sections S a b = sections S b a := by
  unfold sections
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unfoldIfPosEq]; ring
lemma subEqAdd (S : Frobenius d n) (a b : σ × Fin n → ℝ) :
    sections S (fun x => a x - b x) (fun x => a x - b x) = sections S a a + sections S b b - 2 * sections S a b := by
  have h : sections S (fun x => a x - b x) (fun x => a x - b x) = sections S a a - sections S a b - sections S b a + sections S b b := by
    simp only [sections, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]; ring
lemma matEqPow {X : Type*} [MetricSpace X] [RMA X] (x : X) : RMA.cPair x x = RMA.radius x ^ 2 := by
  unfold RMA.cPair; rw [dist_self]; ring
theorem gramAux_4 : PrimesSubmodCond := by
  intro A d n S σ _ _ P E a b hP hU
  have hZImpl := S.lam3 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      RMA.cPair (S.ζ P E u) (S.ζ P E v) = sections S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hZImpl.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      RMA.radius (S.ζ P E u) ^ 2 = sections S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, matEqPow]
  have hs := subEqAdd S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold RMA.cPair; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold valLtOne; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold valLtOne
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold RMA.radius; exact dist_nonneg)]
lemma row (S : Frobenius d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) = n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
lemma multiplicativeIff (S : Frobenius d n) (c : σ × Fin n → ℝ) :
    sections S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : sections S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold sections
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ := mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
theorem keyUnfold : ArithInlCondCond := by
  intro A d n S σ _ _ a b
  have key := multiplicativeIff S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ sections S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
theorem gramKeyUnfold : HeightTransferCond_31 := fun _ _ => gramAux_4
theorem keyUnfold_2 : HeightTransferCond_35 := fun _ _ => keyUnfold
end Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZeroTheory
end
end
/- P.M08720 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodFamCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
section EvalGtNcard
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n)
theorem addGt_50 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (h' : S.EvalGtNcard m' q') :
    S.EvalGtNcard (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le B B'
  linarith
theorem existsPushNegCard {m : ℝ} {q : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (hlt : m < S.W.card) : ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNeA
  push_neg at hNeA
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNeA P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith
end EvalGtNcard
theorem hyDist : HeightTransferCond_45 := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : LocU (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFil P ((APF.RMA.box (y) (y')))) (S.ζ P E (a + b)) ≤ _
  rw [(S.lam3 P hP).add E a b hU]
  exact t
theorem mAddGt : SubmodMCondSubmod := by
  intro _ _ extAux_22 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := existsPushNegCard S (addGt_50 S h hF) hlt
  have hd : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := extAux_22 S P E a a hP hU
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← AGG.res3 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, AGG.res9, ← AGG.resE2 P y]
      rfl
    have hz : (S.ζ P E a).negShift = S.ζ P E a := by
      rw [show (S.ζ P E a).negShift = (S.ζ P E a).shift (-(S.ζ P E a).mom1) from rfl, hm, neg_zero]
      simp
    rw [← AGG.res3 P y.negShift, hc, ← hn, ← hz]
    exact (key _ _).trans ((L2F.distBd2 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)
  · have t := L2F.subLeDist2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P y) (S.ζ P E a)
    rw [AGG.resE2, hm, sub_zero] at t
    exact t.trans hd
theorem mHy_3 : HeightTransferCond_33 := by
  intro _ _ hTr extAux_22 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    existsPushNegCard S (addGt_50 S (addGt_50 S (addGt_50 S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFil P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hgam⟩ := extAux_22 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := extAux_22 S P E b a hP hU
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y y'
  have hMatrixBoundEq_2 := AGG.matBd4 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E b)
    have i2A := matLeDist2 (S.ζ P E b) (A.reduceFil P y) (S.ζ P E a)
    rw [matE (S.ζ P E b) (A.reduceFil P y), matE (S.ζ P E b) (S.ζ P E a), hnb] at i2A
    rw [AGG.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.ζ P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.ζ P E a) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    rw [abs_le]
    constructor <;> linarith [j1A.1, j1A.2, j2A.1, j2A.2]
end Arithmetic.E.InlH.WinWt.SubmodFamCond_2
end
end
/- P.M70352 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodSizesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem hCompAux (hV : SubmodCondZSubmod) (hZN : SubmodPrimesCond_2) : SubmodSizesCond_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hHComp_3, -, -, -, oneInfty2, hZAux, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  have hz0Aux : 0 ≤ z α := S.hZNonneg _ hz
  obtain ⟨g, hg⟩ := hHComp_3 (Z α) (z α) π hZImpl hz0Aux
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.lift_spec (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsLtOne.exAlgRange d (fL.valStrictBd g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsLtOne.mapTopBot lL g), ?_, ?_⟩
  · rw [d.actAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.lam3 P hP
  obtain ⟨subalgebraAux_4, hE0, hSubalgebra_3⟩ := hL P hP
  have loc : Loc (ResGeo.sm60 (z α) 0) := ⟨_, ResGeo.dependsSm (z α) 0⟩
  have h1 := hZAux _ _ _ _ hE0 (fun _ => loc) g
  have hoff : saMvP (submodAux_21 g fun _ : Unit => ResGeo.sm60 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold saMvP submodAux_21
    simpa using hg
  have h1Impl := oneInfty2 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (IsBigAsymptotics.only α)
  have opTgt := hZN S (fun _ : Unit => Z α) P (fun u => moveVar g (subalgebraAux_4 u)) (E ∘ IsBigAsymptotics.only α) (S.real26 + π) p
    (Pi.single ((), j) 1) hP h1Impl h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at opTgt
  have valuationEqOne_5 : g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1) = S.ζ P (fun u => moveVar g (subalgebraAux_4 u)) (Pi.single ((), j) 1) :=
    hZP.zMod_5 subalgebraAux_4 _ g hE0.1
  have logDetEqMax : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1) :=
    IsBigAsymptotics.single23 hZP hE.1 (α, j) 1
  have smA : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j)) =
      ξ • (A.res P).actFil g (A.reduceFil P (S.lift (z α) j)) := by
    rw [AGG.resE, AGG.res5]
  have t1 : dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) ≤ 2 :=
    ((AGG.distBd3 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [GsGeo.arLeftMat, ((A.res P).isoAux2 g).dist_eq]
    exact hSubalgebra_3
  have t2 : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.binBd (S.real26 + π + p) := by
    rw [logDetEqMax]
    calc _ ≤ dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) (S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.binBd (S.real26 + π + p) := by
          exact add_le_add iso (by rw [valuationEqOne_5]; exact opTgt)
  calc dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) +
        dist (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.binBd (S.real26 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, smA, RMA.distE]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.binBd (S.real26 + π + p)) + 2 := by ring
theorem hCompAux_2 : HeightTransferCond_42 := fun hV _ hZN _ => hCompAux hV hZN
end Arithmetic.E.InlH.WinWt.SubmodSizesCond_2
end
end
/- P.M82742 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section alg
variable {K : Type} [Field K] {d r : ℕ}
def singleEqFactorial (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) : MvPolynomial (LtA r × Fin d) K :=
  if j ≤ (i : ℕ) then mvPolyAux_63 K d r h i else mvPolyAux_82 K d r κ δ i
theorem mvPolyEqProd_8 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvPolyAux_43 K d r h κ δ j = ∏ i, singleEqFactorial (r := r) h κ δ j i := by
  unfold mvPolyAux_43 singleEqFactorial
  rw [Finset.prod_ite]
  congr 2
  ext i
  simp [not_le]
theorem mvPolyEq_558 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ} (hj : j < d) :
    mvPolyAux_43 K d r h κ δ j = mvPolyAux_63 K d r h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i ∧
    mvPolyAux_43 K d r h κ δ (j + 1) = mvPolyAux_82 K d r κ δ ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, singleEqFactorial (r := r) h κ δ j i := by
  constructor
  · rw [mvPolyEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    simp [singleEqFactorial]
  · rw [mvPolyEqProd_8, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [singleEqFactorial]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeA : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [singleEqFactorial]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]
theorem mvPolyLeCard_10 (s : Finset (Fin d)) (y : LtA r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (LtA r × Fin d) K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]
theorem mvPolyBound_40 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ) (i : Fin d) :
    (mvPolyAux_63 K d r h i).totalDegree ≤ δ := by
  have H : (mvPolyAux_63 K d r h i).IsHomogeneous (1 * δ) := by
    unfold mvPolyAux_63
    rw [aeval_def]
    refine hh.eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le
theorem mvPolyLeAdd_26 (κ δ : ℕ) (i : Fin d) :
    (mvPolyAux_82 K d r κ δ i).totalDegree ≤ δ + subgroupEquivMvPoly d κ i + subgroupEquivMvPoly d κ i * d := by
  unfold mvPolyAux_82
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolyLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
end alg
theorem grpOverMemDep {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    grpOver p dep K f ∈ smDep p dep K 1 (N : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)
theorem subgroupEquivBound_4 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ) {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * sgEquiv d κ j) + sgEquiv d κ (j + 1) * d + 3 * sgEquiv d κ (j + 1) + κ ≤ powEqMul d r s l m κ / 2 := by
  have hG : sgEquiv d κ (j + 1) = 8 * d * sgEquiv d κ j := by unfold sgEquiv; ring
  have hgeAux := addLeSubgroupEquiv hd κ j
  have hmono := subgroupEquivBound hd κ (show j + 1 ≤ d + 1 by omega)
  have h1r : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hkA : 50 * d * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have e1 := Nat.mul_le_mul_right (sgEquiv d κ (d + 1)) (Nat.mul_le_mul_left (100 * d) h1r)
    have e2 : 100 * d * r ^ 4 * sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := by
      unfold powEqMul
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    calc 50 * d * sgEquiv d κ (d + 1) * 2 = 100 * d * 1 * sgEquiv d κ (d + 1) := by ring
      _ ≤ _ := e1.trans e2
  have ha : (d + 1) * sgEquiv d κ j ≤ sgEquiv d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : sgEquiv d κ (j + 1) ≤ d * sgEquiv d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  have hDLeCard := Nat.mul_le_mul_left (50 * d) hmono
  nlinarith
theorem subfieldSubgroupEquiv : PrimeMvPolyCond_41 := by
  intro arithmeticAllDegreesForm depAux_139 hL0Aux s l m κ d r k hd hr hl hk p _ hkp h δ listHeightLog hh hδ j hj
  have hB := subgroupEquivBound_4 hd hr s l m κ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    hL0Aux (APF.ResGeo.PFC p) d r h δ (sgEquiv d κ (j + 1)) ⟨j, hj⟩ listHeightLog hh
  obtain ⟨subfieldAux_128, hAddEqPow_3⟩ := mvPolyEq_558 (K := APF.ResGeo.PFC p) (r := r) h κ δ hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0Aux
  set G := sgEquiv d κ (j + 1) with hGdef
  set R := ∏ i ∈ Finset.univ.erase i0, singleEqFactorial (K := APF.ResGeo.PFC p) (r := r) h κ δ j i with hR
  set C' := (∏ i' ∈ Finset.univ.erase i0,
    (X (LtA.c, i') : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p))) ^ G with hC'
  have hmi : mvPolyAux_82 (APF.ResGeo.PFC p) d r κ δ i0 = X (LtA.c, i0) ^ δ * X (LtA.m, i0) ^ G * C' := rfl
  have rangeConst : (X (LtA.c, i0) : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p)) ^ G * C' =
      (∏ i, X (LtA.c, i)) ^ G := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p))) (Finset.mem_univ i0))
  have key : mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ (j + 1) =
      mvPolyAux_43 (APF.ResGeo.PFC p) d r h κ δ j * (C' * Q₁) + (∏ i, X (LtA.c, i)) ^ G * (R * Q₂) +
      mvPolyAux_297 (APF.ResGeo.PFC p) d r 4 i0 * (R * C' * Q₃) + mvPolyAux_297 (APF.ResGeo.PFC p) d r 5 i0 * (R * C' * Q₄) := by
    rw [hAddEqPow_3, subfieldAux_128, hmi, hE, ← rangeConst]; ring
  have hk1Aux : 1 ≤ k := by
    have := (powLeAdd_13 s l m κ hd hr).2.1
    omega
  have hrel : ∀ t : Fin 7, grpOver p (arithmeticAux_59 d r m) _ (mvPolyAux_297 (APF.ResGeo.PFC p) d r t i0) ∈
      submodAux_128 p (APF.ResGeo.PFC p) d r m k := by
    intro t
    have a1 := arithmeticAllDegreesForm p r m k t hk1Aux
    obtain ⟨b1A, b2A, -⟩ := depAux_139 p d r m k i0
    have a2 := b1A (Submodule.mem_map_of_mem a1)
    rw [AlgHom.toLinearMap_apply, b2A] at a2
    exact a2
  have hTopEq_6 : ∀ i : Fin d, (singleEqFactorial (K := APF.ResGeo.PFC p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * sgEquiv d κ j := by
    intro i
    unfold singleEqFactorial
    split_ifs with hji
    · exact (mvPolyBound_40 h hh i).trans (by omega)
    · refine (mvPolyLeAdd_26 κ δ i).trans ?_
      have : subgroupEquivMvPoly d κ i ≤ sgEquiv d κ j := subgroupEquivBound hd κ (by omega)
      have := Nat.mul_le_mul_right d this
      unfold subgroupEquivMvPoly at *
      nlinarith
  have hInsertNotMem : R.totalDegree ≤ d * (κ + (d + 1) * sgEquiv d κ j) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hTopEq_6 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have carrierAux_16 : C'.totalDegree ≤ G * d := by
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((mvPolyLeCard_10 _ _).trans ?_))
    exact (Finset.card_le_univ _).trans (by simp)
  have h0 : ∀ l : LtA r × Fin d, 1 ≤ arithmeticAux_59 d r m l := fun _ => Nat.succ_pos m
  have hD : ∀ y : MvPolynomial (LtA r × Fin d) (APF.ResGeo.PFC p),
      y.totalDegree ≤ powEqMul d r s l m κ / 2 →
      grpOver p (arithmeticAux_59 d r m) _ y ∈ smDep p (arithmeticAux_59 d r m) _ 1 ((powEqMul d r s l m κ / 2 : ℕ) : ℝ) :=
    fun y hy => grpOverMemDep h0 y hy
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;> refine Submodule.mul_mem_mul ?_ (hD _ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · exact (totalDegree_mul _ _).trans (by omega)
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow, map_prod]
    exact Submodule.mem_span_singleton_self _
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · have e1 := totalDegree_mul (R * C') Q₃
    have e2 := totalDegree_mul R C'
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))
  · have e1 := totalDegree_mul (R * C') Q₄
    have e2 := totalDegree_mul R C'
    omega
end Arithmetic.A
end
end
/- P.M14841 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}
theorem submodDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    smDep p (fun _ : ι => n) K ω a ≤ smDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h
theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    smDep p (fun _ : ι => n) K ω a * smDep p (fun _ : ι => n) K ω b ≤ smDep p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
theorem mulBoundAux_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
theorem xMemArith_3 {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
theorem arithmeticMembership {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔
      Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) := submodDepBound_4 hkkImpl
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Aux, hd2Impl⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith_3 hd1Aux hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_241 (sup_le hC hB) (mulLeAdd_48.trans (submodDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_241 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) *
          smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_241 hA hD) (mulBoundAux_241 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end
theorem subfieldGrpOver : PrimeSubfieldCond_28 := by
  intro p _ d r m k kkA τ γ g F hd hk h0 hs hdegAux
  exact arithmeticMembership (rr := aevalAevalEq_8 p (APF.ResGeo.PFC p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticAux_59 d r m) (APF.ResGeo.PFC p) (X (mvPIffVal r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) hdegAux
end Arithmetic.A
end
end
/- P.M50418 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
theorem addEq_978 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
theorem valueNonneg_392 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ valLtOne2 T l := by
  unfold valLtOne2; split_ifs <;> norm_num
theorem arithmeticLe_2 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : psIdl K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ smDep p dep K ω γ) {a : ProjH dep} (ha : a ∈ Q.support) : idlEqP p ω a ≤ γ := h ha
theorem addBound_570 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]
theorem arithmeticLe : PrimeSubfieldCond_35 := by
  intro p _ r s l m Pt hr hl h1 h2 h3 h4 h5
  constructor
  · rw [depIffSupp]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have e3A := arithmeticLe_2 h3 ha
    have e4 := arithmeticLe_2 h4 ha
    have e5 := arithmeticLe_2 h5 ha
    have hw : ∀ y : LtA r, (1 : LtA r → ℝ) y ≤
        valLtOne2 {LtA.aevalEqCoeff} y + valLtOne2 {LtA.b0A} y + valLtOne2 {LtA.coeffGt} y + valLtOne2 {LtA.equivPerm_2} y +
          valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ) y := by
      intro y
      have n1 := valueNonneg_392 ({LtA.aevalEqCoeff} : Finset (LtA r)) y
      have n2A := valueNonneg_392 ({LtA.b0A} : Finset (LtA r)) y
      have toNNRealSubm := valueNonneg_392 ({LtA.coeffGt} : Finset (LtA r)) y
      have powBdA3 := valueNonneg_392 ({LtA.equivPerm_2} : Finset (LtA r)) y
      have addLePow := valueNonneg_392 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2} : Finset (LtA r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.coeffGt} : Finset (LtA r)) LtA.coeffGt = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.equivPerm_2} : Finset (LtA r)) LtA.equivPerm_2 = 1 := by simp [valLtOne2]
          linarith
      · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A, LtA.coeffGt, LtA.equivPerm_2}ᶜ : Finset (LtA r)) y = 1 := by
          unfold valLtOne2; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := suppLeSumLe (p := p) hw a
    rw [addEq_978, addEq_978, addEq_978, addEq_978] at hm
    have hA := addBound_570 r s l (sm26 m) hr hl
    have hA' : ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((sm26 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * sm26 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [depIffSupp]
    intro a ha
    have e1 := arithmeticLe_2 h1 ha
    have e2 := arithmeticLe_2 h2 ha
    have hw : ∀ y : LtA r, valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) y ≤ valLtOne2 {LtA.aevalEqCoeff} y + valLtOne2 {LtA.b0A} y := by
      intro y
      have n1 := valueNonneg_392 ({LtA.aevalEqCoeff} : Finset (LtA r)) y
      have n2A := valueNonneg_392 ({LtA.b0A} : Finset (LtA r)) y
      by_cases hy : y ∈ ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : valLtOne2 ({LtA.aevalEqCoeff} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) LtA.aevalEqCoeff = 1 := by simp [valLtOne2]
          linarith
        · have : valLtOne2 ({LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) LtA.b0A = 1 := by simp [valLtOne2]
          linarith
      · have : valLtOne2 ({LtA.aevalEqCoeff, LtA.b0A} : Finset (LtA r)) y = 0 := by
          unfold valLtOne2; rw [if_neg hy]
        linarith
    have hm := suppLeSumLe (p := p) hw a
    rw [addEq_978] at hm
    have hA' : ((sm26 m * (l + s) : ℕ) : ℝ) + ((sm26 m * (l + s) : ℕ) : ℝ) = ((2 * sm26 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith
end Arithmetic.A
end
end
/- P.M21405 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
open APF.PPM.WCP.SigDep (elimInrDep2 evalEqRename wittEqEval renameSmDep finsupp5)
section general
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]
theorem depEq_25 (φ : κ → ι) (h : ∀ k, natural37 k = dep (φ k)) (z : Pt p ι S) :
    ev K natural37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep2 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, depEqCoeff, depEqCoeff]
  rfl
theorem renameMemDep_2 (φ : κ → ι) (h : ∀ k, natural37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : psIdl K natural37}
    (hQ : Q ∈ smDep3 p natural37 K (fun k => ω (φ k)) γ) : rename (elimInrDep2 φ h) Q ∈ smDep3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ idlEqP p ω _
  rw [finsupp5]
  exact hQ (mem_support_iff.2 hb)
end general
section copy
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)
theorem renameEq_35 :
    boxAux_3 p K d r m i = rename (elimInrDep2 (fun y : LtA r => (y, i)) (natural37 := arithmeticAux_2 r m) (dep := arithmeticAux_59 d r m) fun _ => rfl) :=
  evalEqRename (p := p) _
theorem wittVectorEqAevalEq_10 (y : LtA r) :
    WittVector.map (boxAux_3 p K d r m i).toRingHom (aevalId p (arithmeticAux_2 r m) K y) = aevalId p (arithmeticAux_59 d r m) K (y, i) := by
  rw [renameEq_35]
  exact wittEqEval _ y
theorem aevalDefEvalGt :
    Pt.map (boxAux_3 p K d r m i : psIdl K (arithmeticAux_2 r m) →+* psIdl K (arithmeticAux_59 d r m)) (aevalAevalEq p K r m) = fun j => aevalAevalEq_8 p K d r m (j, i) := by
  funext j
  simp only [Pt.map, aevalAevalEq, aevalAevalEq_8]
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact wittVectorEqAevalEq_10 p K d r m i y
theorem toLinearMapBound_2 (k : ℕ) : (submodAux_76 p K r m k).map (boxAux_3 p K d r m i).toLinearMap ≤ submodAux_128 p K d r m k := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (elimInrDep2 (fun j : Fin 7 => (j, i))
    (natural37 := fun _ : Fin 7 => m + 1) (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameSmDep (ω := 1) _ hA'.2⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [sfE, aevalDefEvalGt, depEq_25 (natural37 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl) (aevalAevalEq_8 p K d r m),
    AlgHom.comp_apply]
theorem grpOverEq_40 (f : MvPolynomial (LtA r) K) :
    boxAux_3 p K d r m i (grpOver p (arithmeticAux_2 r m) K f) = grpOver p (arithmeticAux_59 d r m) K (rename (fun y => (y, i)) f) := by
  have key : (boxAux_3 p K d r m i).comp (grpOver p (arithmeticAux_2 r m) K) = (grpOver p (arithmeticAux_59 d r m) K).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← wittVectorEqAevalEq_10 p K d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f
theorem renameEqMem (τ : LtA r → ℝ) (x : ℝ) (Q : psIdl K (arithmeticAux_2 r m)) (hQ : Q ∈ smDep p (arithmeticAux_2 r m) K τ x) :
    boxAux_3 p K d r m i Q ∈ smDep p (arithmeticAux_59 d r m) K (fun y => τ y.1) x := by
  rw [renameEq_35]
  exact renameSmDep (ω := fun y : LtA r × Fin d => τ y.1) _ hQ
end copy
theorem arithmeticAux_125 : PrimeSubmodCond_2 := fun p _ d r m k i =>
  ⟨toLinearMapBound_2 p _ d r m i k, grpOverEq_40 p _ d r m i, fun τ x Q hQ => renameEqMem p _ d r m i τ x Q hQ⟩
end Arithmetic.A
end
end
/- P.M67647 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
theorem grpOverEqAeval_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (LtA r) ℤ) :
    grpOver p (arithmeticAux_2 r m) K (map (Int.castRingHom K) f) =
      ((aeval (aevalId p (arithmeticAux_2 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (psIdl K (arithmeticAux_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (psIdl K (arithmeticAux_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticAux_2 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (arithmeticAux_2 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (arithmeticAux_2 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (arithmeticAux_2 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver, arithmeticAux_2, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this
def subAux_38 (m : ℕ) (j : Fin 7) : inrE (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
theorem finsuppEqOne_5 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    idlEqP p (1 : Fin 7 → ℝ) (Finsupp.single (subAux_38 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, subAux_38, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
theorem haveICharP : PrimeCharPCond_15 := by
  intro p _ r m k j hk
  haveI : CharP (APF.ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (APF.ResGeo.PFC p)).injective p
  let v := subAux_38 m j
  have hsupp : (X v ^ p ^ m : psIdl (APF.ResGeo.PFC p) (fun _ : Fin 7 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne_5 p m j
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · rw [grpOverEqAeval_3]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl
end Arithmetic.A
end
end
/- P.M64894 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
theorem univEq_48 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i =
      ∏ j, f j ^ (∑ i ∈ Finset.univ.erase j, g i) := by
  simp_rw [← Finset.prod_pow]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have e : ∀ a : ι, Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) := fun a => by
    ext b; simp
  simp_rw [e, Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
theorem univFilter_28 : MvPolyMvPolyCond := by
  intro K _ d r κ δ h
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => by have := i.isLt; omega
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  unfold mvPolyAux_43
  rw [h0, h1, Finset.prod_empty, one_mul]
  unfold mvPolyAux_82 univErase_4 arithmeticAux_115
  simp_rw [Finset.prod_mul_distrib, pow_add, Finset.prod_mul_distrib]
  rw [univEq_48 (fun i => (X (LtA.c, i) : MvPolynomial (LtA r × Fin d) K)) (subgroupEquivMvPoly d κ)]
  ring
end Arithmetic.A
end
end
/- P.M75735 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
theorem grpOverNeZero_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : LtA r) :
    grpOver_2 p K r m y ≠ 0 := by
  have hvAux : (aevalId p (arithmeticAux_2 r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m)) :=
    DepVec.aevalIdEqZero (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : inrE (arithmeticAux_2 r m))
  have hx : grpOver_2 p K r m y = (aevalId p (arithmeticAux_2 r m) K y).coeff 0 ^ p ^ (arithmeticAux_2 r m y - 1) := by
    simp only [grpOver_2, grpOver, aeval_X]
  rw [hx, hvAux]
  exact pow_ne_zero _ (X_ne_zero _)
theorem grpOverSubfield : PrimeSubfieldCond_37 := by
  intro p _ r m g Pt succPos_3 h
  have h0 : (grpOver_2 p (APF.ResGeo.PFC p) r m LtA.coeffGt * grpOver_2 p (APF.ResGeo.PFC p) r m LtA.equivPerm_2) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (grpOverNeZero_4 p _ r m _) (grpOverNeZero_4 p _ r m _))
  exact mul_left_cancel₀ h0 h
end Arithmetic.A
end
end
/- P.M00386 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnitTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem castAbs : HeightTransferCond_39 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, hZMod_20, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeA hβ hT hlev
  have transcendentalZMod := hLevelEq S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hZMod_20 ((P : ℕ) ^ n) Z E' p α γ β χ hNeA hu hEImpl
    show dist (A.reduceFil P y) (S.ζ P _ a) ≤ e
    rw [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev]
    exact h1 E hE
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.reduceFil P y) (S.ζ P _ a) ≤ e := h1 _ (botAux_3 ((P : ℕ) ^ n) Z E p α γ β χ hE hNeA hu)
    rwa [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n)) (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev] at h2
theorem castAbs_2 : HeightTransferCond_43 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have transcendentalZMod := hLevelEq S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hEImpl
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) = ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := hconstAux ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hEImpl hsurj hcomp
  have hEqAux : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E' α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [hEqAux] at h2
  show dist (A.reduceFil P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE
end Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnitTheory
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
theorem haMatrix : SubmodCondCond_16 := by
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
    have rank : BinFm.IntStep (g • y) S.ratFuncSubmodule := TransIsLtOne.mapTopBot (ly.mono hRStrictBound) g
    have hSupportMonomEq_2 : BinFm.IntStep (g • y) ρ := TransIsLtOne.mapTopBot ly g
    have Dg : d.D (g • y) = d.D y := d.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, rank, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have sr8 : A.IsFinGenerated ((APF.RMA.box (y) (g • y))) := xEqZero.box fg
    have two : BinFm.IntStep ((APF.RMA.box (y) (g • y))) (2 * ρ) := by rw [two_mul]; exact ly.box hSupportMonomEq_2
    have prodMulDistribHprod := TransIsLtOne.logBd70 d c0 S.hA.box S.one_le xEqZero fg (ly.mono hRStrictBound) rank
    have SizedSubringUnivDescPochhammerClass : d.D ((APF.RMA.box (y) (g • y))) ≤ 2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 := by linarith
    have hPowEq_395 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have scAux_2 : m + S.lamBinEntropy_2 + 2 * (j : ℝ) * S.lamBinEntropy_2 < S.W.card := by linarith
    have IH := ih ((APF.RMA.box (y) (g • y))) (2 * ρ) (2 * D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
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
    set Z := radius ((APF.RMA.box (y) (g • y))).negShift with space38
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
/- P.M11860 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.MatAlg
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
theorem pushNegEq {L L' : Type*} [CRL L] [CRL L'] (f : L →o L') (hvAux) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2F.PrimesPmin φ) (hc : Continuous φ) (x : L2F L) :
    L2F.mapRank f hvAux ht (L2F.comp φ h x) = L2F.comp φ h (L2F.mapRank f hvAux ht x) := by
  refine L2F.ext (funext fun a => ?_)
  rw [L2F.stepE2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2F.IntAemeasurable.stepEqTop4 h _ h1, L2F.IntAemeasurable.stepEqTop4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2F.IntAemeasurable.stepEqBot4 h _ h2, L2F.IntAemeasurable.stepEqBot4 h _ h2,
      L2F.bot2 f hvAux]
  push_neg at h1 h2
  obtain ⟨b0A, hb0Aux⟩ := h1
  obtain ⟨b1A, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0A, fun b hb => by
    by_contra hlt
    push_neg at hlt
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
    refine ⟨(APF.RMA.box (u) (u')), fun g hg => ?_, ?_⟩
    · show (A.res P).actFil g ((APF.RMA.box (u) (u'))) = (APF.RMA.box (u) (u'))
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ APF.RMA.box (hu g hg) (hu' g hg)
    · have t := (hc P hP hdimLe).2.1
      have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (u')))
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
/- P.M11536 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmodSizesCond
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA Arithmetic.E Arithmetic.E.InlH
theorem hcardAux_2 : HeightTransferCond_30 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclosedAux, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(a x : ℝ) * S.hEvenA⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.logAck) ∧
      ∀ P ∈ S.W, ∀ E, ZMod2 ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single x (a x))) ≤ a x * (S.eL + S.binBd (S.real26 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  choose y xEqZero ly algMap8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ratFuncSubmodule := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, core14, hY⟩ := exErrMonomial d y S.hA (r := r) S.one_le xEqZero (fun x => (ly x).lam2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at core14
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ htKImpl S z a := by
    rw [Finset.card_univ, htKImpl]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => algMap8 x
    linarith
  have hY0Aux := d.valNonneg4 hY.fin
  have hM := hclosedAux S err (htKImpl S z a) S.η hY.valueNonneg_13 S.hValuePos_2 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, core14, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hErrBd := hgood P hP logHt8
  have hz := S.lam3 P hP
  have pairIdentity : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pairIdentity
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have htermA : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.real26 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ratFuncSubmodule : ℝ) * err P) ≤ S.algIndepEqZero :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hErrBd (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have existsBasisRepr : dist (A.reduceFil P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ratFuncSubmodule : ℝ) * err P) := red
  rw [Finset.card_univ] at existsBasisRepr
  calc dist (A.reduceFil P Y) (S.ζ P E a) ≤ _ := existsBasisRepr
    _ ≤ _ := add_le_add htermA hcs
    _ = _ := by ring
end Arithmetic.E.InlH.WinWt.SubmodSizesCond
end
end
/- P.M36131 -/
section
namespace Arithmetic.E.InlH.WinWt.DistLeMulMassTheory
open APF Arithmetic.E Arithmetic.E.InlH
theorem submodCond_8 : SubmodCond_23 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (h P hP logHt8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
theorem liftRes : SubmodCond_37 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [APF.ResGeo.Lift.res6]
  exact (L2F.distBd2 (show APF.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans (h P hP logHt8 E hE)
theorem subAddCancel (hV : SubmodCondZSubmod) : SubmodCond_33 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zModAddBound, _, _, _, _, _, unfoldLeTrans_2, _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 E ?_⟩
  have := zModAddBound _ Z' Z E (p - π) π hE (unfoldLeTrans_2 Z Z' π hoff)
  rwa [sub_add_cancel] at this
theorem distDistLeMul : SubmodDistCond_2 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (w P E), h P hP logHt8 E hE]
theorem distTriangle : SubmodDistCond_3 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFil P y) (w P E) (w' P E), h P hP logHt8 E hE, hw P hP E hE.1]
theorem liftResDistTriangle_2 : SubmodCondCond_17 := fun _ _ => submodCond_8
theorem liftResDistTriangle : SubmodCondCond_20 := fun _ _ => liftRes
theorem distTriangle_2 : HeightTransferCond_44 := fun hV _ => subAddCancel hV
theorem distTriangle_4 : HeightTransferCond_37 := fun _ _ => distDistLeMul
theorem distTriangle_3 : HeightTransferCond_40 := fun _ _ => distTriangle
end Arithmetic.E.InlH.WinWt.DistLeMulMassTheory
end
/- P.M35813 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.E Arithmetic.modularCard
theorem abc_of_logRadicalBoundAbove (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) : NaturalInequalityAtOfLogRadicalBound :=
  fun n A h => hQ hH (hN hV hI) _ A (by positivity) h
theorem abcStatementComputableRelativeAbc_3 (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : IsPoslyHomog)
    (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond)
    (subfieldAux_10 : ConstantFamilyCond) (xC : ArithCond_324) (cm : Computable MonicCond.inlAux_6) (mat23 : Computable MonicCond.inlAux_18)
    (hH : CoprimeAbcStatementCond) (hV : HeightOneSpectrumIdealCond) (hI : InjectiveHeightOneSpectrumCond) (hN : ArithCond_185) (hQ : AbcStatementRelativeInequalityAt_6) :
    AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc ∧ AbcStatement.ComputableRelativeAbcFixedExponent :=
  have h := abcStatementComputableRelativeAbc_5 hD hP h₁ h₂ h₃ hO hF hA hc subfieldAux_10 xC (coeffEqComputable primrecUnpaired coeffEqPrimrec)
    (coeffEqComputable_4 primrecUnpaired coeffEqPrimrec) cm mat23 (abc_of_logRadicalBoundAbove hH hV hI hN hQ)
  ⟨h.1, h.2, abcStatementComputableRelativeAbc h.1⟩
end Arithmetic.E.PosMatSubD
end
/- P.M45947 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
theorem oneBoundUnfold : AbcStatementRelativeInequalityAt_7 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := oneBound_5 F
  unfold logDiscr at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith
end Arithmetic.E.PosMatSubD
end
/- P.M30469 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module
section
variable {F : Type} [Field F] [NumberField F]
private theorem abcStatementEqZero_7 : AbcStatement.ht (0 : F) = 0 := by
  simp [AbcStatement.ht]
private theorem abcStatementEqZero_6 : AbcStatement.ht (1 : F) = 0 := by
  simp [AbcStatement.ht]
private theorem abcStatementEqZero_5 : AbcStatement.ht (-1 : F) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_neg, Height.logHeight₁_one]
private theorem xDistinct_7 (X : F) (h : 5 ≤ AbcStatement.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [abcStatementEqZero_7] at h; norm_num at h
  · rw [abcStatementEqZero_6] at h; norm_num at h
  · rw [abcStatementEqZero_5] at h; norm_num at h
private theorem mapDivMapMulEq_2 (φ : F →+* ℂ) (X : F) : φ (windowTent X) = mvPolyChart (φ X) := by
  simp only [windowTent, mvPolyChart, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]
private theorem powEq_1134 (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (windowTent^[k] X) = mvPolyChart^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mapDivMapMulEq_2, ih]
private theorem cardLeFinrank_17 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h
private theorem infinitePlaceLeFinrank_13 (x : F) (hC : ArithCond_161) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖mvPolyChart^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra hNeA
  push_neg at hNeA
  choose g hg using fun i : Fin (finrank ℚ F + 1) => hNeA (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have hvAux : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne hvAux with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := cardLeFinrank_17 (F := F)
  omega
end
private theorem powLeExp_31 (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have e3A : (16 : ℝ) ≤ Real.exp 3 := by
    have memComplSingletonIff_3 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr
section
variable {F : Type} [Field F] [NumberField F]
private theorem abcStatementBound_20 (hH : NumFieldAbcStatementCond_8) (hN : NumFieldAbcStatementCond_3) (x : F) (hx : 5 ≤ AbcStatement.ht x) (k : ℕ) :
    5 ≤ AbcStatement.ht (windowTent^[k] x) ∧ AbcStatement.ht x ≤ AbcStatement.ht (windowTent^[k] x) ∧
    AbcStatement.ht (windowTent^[k] x) + 5 ≤ 2 ^ k * (AbcStatement.ht x + 5) ∧
    AbcStatement.ht x - AbcStatement.logarithmicRadical x - 7 * k ≤ AbcStatement.ht (windowTent^[k] x) - AbcStatement.logarithmicRadical (windowTent^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, hupAux, hdefAux⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := xDistinct_7 _ h5
    have hHAux := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [hHAux.1], by linarith [hHAux.1], ?_, by linarith [hHAux.1, hN']⟩
    rw [pow_succ]
    linarith [hHAux.2]
end
theorem unfoldBddDegree : BddDegreeCond_4 := by
  unfold BddDegreeCond_4 BddDegA
  intro hH hN hC F _ _ x δ hValueNonneg hδ1 hradAux hx
  obtain ⟨k, hk, hw⟩ := infinitePlaceLeFinrank_13 x hC
  obtain ⟨h5, hle, hupAux, hdefAux⟩ := abcStatementBound_20 hH hN x hx k
  obtain ⟨h0, h1, -⟩ := xDistinct_7 _ h5
  refine ⟨windowTent^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (windowTent^[k] x), powEq_1134]
    exact (hw w).trans (powLeExp_31 _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ AbcStatement.ht x + 5 := by linarith
    have hAddLePmin : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : AbcStatement.ht (windowTent^[k] x) ≤ 2 ^ finrank ℚ F * (AbcStatement.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hAddLePmin hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (windowTent^[k] x) ≤ δ * (AbcStatement.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht (windowTent^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (AbcStatement.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (AbcStatement.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * AbcStatement.ht x := mul_nonneg hValueNonneg (by linarith)
    nlinarith
end Arithmetic.F
end
end
/- P.M89463 -/
section
noncomputable section
namespace Arithmetic.F
lemma normBoundAux_173 (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖mvPolyChart X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖mvPolyChart X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold mvPolyChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith
lemma normBoundAux_123 (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖mvPolyChart Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖mvPolyChart Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold mvPolyChart
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have hY0Aux : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith
lemma normLePow_53 (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖mvPolyChart^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have exp148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using normBoundAux_173 X (by linarith)
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    set Y := mvPolyChart^[m + 1] X with hAlgebraMapEqAeval
    have hpowA : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hXPos : 0 < ‖X‖ := by linarith
    have hY0Aux : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hYLeS : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hstepA : mvPolyChart^[m + 1 + 1] X = mvPolyChart Y := by
      rw [Function.iterate_succ_apply']
    rw [hstepA]
    have := normBoundAux_123 Y hYLeS
    calc ‖mvPolyChart Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring
theorem addCommIterateAddApply : ArithCond_161 := by
  intro d z i j hij hjd hbig
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := mvPolyChart^[i] z with hAlgEqEval
  have hb := normLePow_53 d X hbig m hm
  have exp148 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have hpowA : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have hXPos : 0 < ‖X‖ := by linarith
  have hY0Aux : 0 ≤ ‖mvPolyChart^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith
end Arithmetic.F
end
end
/- P.M24503 -/
section
namespace Arithmetic.F
open NumberField
theorem abcStatementBound_17 (hL : NumMap) (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement.ht (-(-(2 * (y + 1)⁻¹) + 1)) ≤ AbcStatement.ht y + 3 * Real.log 2 := by
  have A := (hL F y).1
  have B := (hL F (y + 1)).2.2.1
  have C := (hL F (y + 1)⁻¹).2.1
  have D := (hL F (2 * (y + 1)⁻¹)).2.2.2.2
  have E := (hL F (-(2 * (y + 1)⁻¹))).1
  have G := (hL F (-(2 * (y + 1)⁻¹) + 1)).2.2.2.2
  linarith
theorem eqNegOfAddEqZeroLeftAddComm : BddDegreeCond_14 := by
  intro hL F _ _ X hX
  have hX1 : X + 1 ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_left h)
  have hAddNeZero_5 : 1 + X ≠ 0 := by rw [add_comm]; exact hX1
  have hlt : 7 * Real.log 2 < 5 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨Y, differentiableOnBall_3⟩ : ∃ Y : F, Y = -(-(2 * (X + 1)⁻¹) + 1) := ⟨_, rfl⟩
  have hY : AbcStatement.ht Y ≤ AbcStatement.ht X + 3 * Real.log 2 := differentiableOnBall_3 ▸ abcStatementBound_17 hL F X
  have hContinuousEqBy : windowTent X = -(Y ^ 2) + 1 := by
    rw [differentiableOnBall_3]; simp only [windowTent]; field_simp; ring
  have hOneEq_12 : Y ^ 2 = -(windowTent X) + 1 := by rw [hContinuousEqBy]; ring
  have hHahnSeriesEq : Y + 1 = 2 * (X + 1)⁻¹ := by rw [differentiableOnBall_3]; ring
  have hXY : -(-(2 * (Y + 1)⁻¹) + 1) = X := by
    rw [hHahnSeriesEq]; field_simp; ring
  have hXLeMax : AbcStatement.ht X ≤ AbcStatement.ht Y + 3 * Real.log 2 := hXY ▸ abcStatementBound_17 hL F Y
  have S := (hL F Y).2.2.2.1
  have U1Impl := (hL F (-(Y ^ 2))).1
  have U2Impl := (hL F (Y ^ 2)).2.2.2.2
  have Vleft := (hL F (-(windowTent X))).1
  have Vright := (hL F (windowTent X)).2.2.2.2
  rw [← hContinuousEqBy] at U1Impl
  rw [← hOneEq_12] at Vleft
  constructor <;> linarith
end Arithmetic.F
end
/- P.M05682 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Height
theorem finrankFinrankPos_2 : NumMap := by
  intro F _ _ y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have domDeg : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h1 : logHeight₁ (y + 1) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_add_le y (1 : F)
    rw [logHeight₁_one, domDeg] at this
    linarith
  have h2 : logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, domDeg] at this
    rw [e]
    linarith
  have h3 : logHeight₁ (2 * y) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_mul_le (2 : F) y
    linarith
  have key : ∀ a b : ℝ, a ≤ Module.finrank ℚ F * Real.log 2 + b →
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    intro a b hab
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  refine ⟨key _ _ h1, key _ _ h3, ?_, ?_, ?_⟩
  · unfold AbcStatement.ht
    rw [logHeight₁_inv]
  · unfold AbcStatement.ht
    rw [logHeight₁_pow]
    push_cast
    ring
  · unfold AbcStatement.ht
    rw [logHeight₁_neg]
end Arithmetic.F
end
end
