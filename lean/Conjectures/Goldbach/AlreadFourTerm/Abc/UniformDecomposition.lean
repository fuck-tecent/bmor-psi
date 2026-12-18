import Conjectures.Goldbach.AlreadFourTerm.Abc.VanishingRules
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M69479 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA in
theorem Arithmetic.AbsCast.filterUpwardsIsRat (a : ℕ) : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ 0 a 0 := by
  filter_upwards [Arithmetic.AbsCast.subIff6] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith [hs.t]) (by simp), EvalGtNcard.filterH (hs.valPos4 a).le fun p E hE => ?_⟩
  have red : A.reduceFil p.1 0 = 0 := iffEqZeroDist.1 ((resE2 p.1 0).2.trans valEqZero8)
  beta_reduce
  rw [red, (𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31, dist_self]
  exact (hs.valPos4 a).le
include h₀
theorem Arithmetic.AbsCast.famZMod_3 {j a c : ℕ} (h : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ 𝒮 : FamA A n C₀ s,
    ∃ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic.AbsCast.coordBound n h₀] with s h elimSym_2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (elimSym_2 (ex n j) 0 (oneBound_19 n j)) (qBd _)
  obtain ⟨I, hI⟩ := existsImpSubsetRfl hG.fin
  obtain ⟨l, hl⟩ := iNotMem (s.logLeRk2 n C₀ (ex n j + 1)) (insert (coordIdx (s.logLeRk2 n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem Arithmetic.AbsCast.subIffFam
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) → radius G ≤ 2 := by
  filter_upwards [Arithmetic.AbsCast.arithmeticSubIff_4 n h₀,
    Arithmetic.AbsCast.oneBd15 n,
    Arithmetic.AbsCast.valPos13 h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := distBd15 (A.reduceFil p.1 G) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
  rw [(resE2 p.1 G).2, (DenseD.coneIdMatIdEq _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem Arithmetic.AbsCast.submodMatrixLeLam_2 (k c : ℕ) (hk : 2 ≤ k)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 36 * k + 183 ≤ Arithmetic.AbsCast.srA.be) (hAddLeArith_3 : c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → MatDer s q → MatDer s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA 2 ∧
      radius w ≤ 3 * radius z + s.lam * s.t / 5 + 20 ∧ EvalGtNcard (s.tiA 1) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e) := by
  obtain ⟨C₁, hAr2, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam (n := n) hA h₀ k (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    hQ,
    Arithmetic.AbsCast.lamBd 1 c (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs hQ hJA 𝒮 q q' B z R valueNonpos hq hq' sq sq' hz hR fix
  clear hAddLeAr hAddLeArith_3 hAr2
  unfold MatDer at sq sq'
  have ht := hs.valPos5
  obtain ⟨w, hw, opTgt, sqrtLog_7, red⟩ := hQ 𝒮 B z R _ valueNonpos hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.oneLeLam k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, opTgt.trans (hs.powLeLeOneInvPosLe2 hk), sqrtLog_7.trans ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun _ h => h⟩
  · linarith [hs.lamBd10, hs.derivle hk, hs.oneLeLam k]
  · linarith [hs.lamBd7 (show c < c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lamStrictBd]
theorem Arithmetic.AbsCast.ackMem (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 3 * a' + 9 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.erA a') ∧ radius y ≤ s.t * s.lam)) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.AbsCast.distLePolyIff n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.dLeIsRat hA h₀ 2 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam_2 (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    hloc,
    prodMulDistribHprod,
    hQ,
    Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.arithmeticSubIff_4 n h₀,
    Arithmetic.AbsCast.subIffFam (A := A) (n := n) h₀,
    Arithmetic.AbsCast.lamBd 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 1 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs hloc prodMulDistribHprod hQ small hat sqrtLog_7 hJA one tiA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  set ε := s.erA (a₁ + a' + 2)
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.mulLePow10]
  have hl1Aux : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.leLeftLamLe n C₀ (ex n j + 1)
  have hPowLeG_3 := hG.rat.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  obtain ⟨z, hz, hCoordSmall, hRedEqVerts⟩ := prodMulDistribHprod B.X _ _ _ (coord3 hq _) (small _ (sumLeCard n j)) hPowLeG_3
    (by linarith [hs.lamBd10]) (by linarith)
  have hOneBoundEq_2 := sqrtLog_7 𝒮 j hj.le _ _ _ G (oneBound_19 n j) (by linarith [hs.mulLeOne2 (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [val3, hs.lamE] at hCoordSmall
  choose valueNonpos fix opTgt sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDistBound_3, hCardEq_43, hValueNonposSmall⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n j))
    (small _ ((Nat.le_succ _).trans (sumLeCard n j)))
    (hz.mono le_rfl (hs.lamBd8 (by omega) (by omega)))
    (by linarith [hs.lamBd10, hs.facBd]) fix
  refine ⟨y, ⟨hy, hDistBound_3, ((hRedEqVerts.depGt hG.lift).depGt hValueNonposSmall).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.facBd]⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := opTgt p E hE
    rw [← (𝒮 p).dist8, boxMidEqL, DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq,
      DenseD.rangeStepEq _ (coord3 hq _).1, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E))
      (s.lamE • entF (A.res p.1) B.X)
    rw [dist_self, AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFil p.1 z) ((APF.RMA.box (A.reduceFil p.1 (s.lamE • G)) (s.lamE • entF (A.res p.1) B.X)))
      ((APF.RMA.box (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E)) (s.lamE • entF (A.res p.1) B.X))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have range : StepH y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, valuationAlgebraMap_5⟩ := resLam (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end
end
end
/- P.M50001 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.eval8 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 7 * a' + 17 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 192 ∧ (Arithmetic.AbsCast.KeepKeep d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_2 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, hAr2, hArBd, hloc⟩ := Arithmetic.AbsCast.existsSubIffIsDense n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArMvP, range117⟩ := Arithmetic.AbsCast.isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    h,
    hloc,
    range117,
    Arithmetic.AbsCast.isRelBind (n := n) hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticSubIff_13 n h₀,
    Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.lamBd 1 C' (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 3 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) ne
  have hXY := B.valE2 (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _)
  obtain ⟨hX, hY, ind⟩ := indepIff.1 hXY
  have hW : LocU (mvPPoly2 B.X (lieLeNorm B.Y)) :=
    indepEquiv hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (sumLeCard n j)) hy
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y ((APF.RMA.box (s.matZMod r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y)))))) hw le_rfl
    (by linarith [hs.powBoundAux_72])
  refine ⟨B.natural2, w, hw, ((shadow.depGt hSmall_7).depGt isRelBind).mono ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, mapsToE, opTgt⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p B.X)) ≤ s.erA (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow20 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left opTgt (pow_pos hs.valPos5 r).le
  have hMulLeMulOfNonnegRightEq_21 := mul_le_mul_of_nonneg_right (hs.powLeLeOneInvPosLe (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh mapsToE).mono (by linarith)) hXY (by linarith [hs.oneBd14 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.erA (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [DenseD.dist8]
  exact hyh E hE
theorem Arithmetic.AbsCast.castEqV {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 5 * a' + 17 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 380 ∧ (Arithmetic.AbsCast.SubIffFamCond_2 d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c → Arithmetic.AbsCast.SubIffFam d n C₀ j a' C')) := by
  obtain ⟨a₁, hAr2, hloc⟩ := Arithmetic.AbsCast.polynomialIffLeLam n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArMvP, hQ⟩ := Arithmetic.AbsCast.submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    h,
    h',
    hloc,
    prodMulDistribHprod,
    hQ,
    Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.coordBound n h₀,
    Arithmetic.AbsCast.arithmeticSubIff_4 n h₀,
    Arithmetic.AbsCast.oneBd31 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.lamBd 1 (c + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.oneLeLam_2 (a₁ + a' + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 1 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP
  set δ := s.erA (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := existsEpsilonMono shadow
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := mDistinct (s.logLeRk2 n C₀ 1) (coordIdx (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := jBd hq (s.leLeftLamLe n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (lieLeNorm B.Y) (mulEqCard 1 B.natural2 le_rfl)
    fun ω => (qBd _ ω).trans (by exact_mod_cast prodLeDeg base (oneBound_19 n j))
  have hPowLeG_3 := hG.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hPowLeG_3
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.mulLePow10, hs.t]
    linarith [hs.lamBd10, hs.derivle (show 2 ≤ 4 by omega), hs.oneLeLam 2]
  have hc := hs.derivle (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, hRedEqVerts⟩ := prodMulDistribHprod y _ _ _ _ _ hy hPowLeG_3 le_rfl (by linarith [hs.oneLeLam 4])
    (by linarith [hs.powBd52]) (by linarith [hs.powBd52])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.lamBd7 (show c + 1 < c + C₁ + 2 by omega), hs.lamBd7 (show C₁ < c + C₁ + 2 by omega),
      hs.oneLeLam (c + C₁ + 2)]
  have hValueNonposSubmodMatrix : ∀ p, ∃ valueNonpos : (𝒮 p).W.M.F, StabFix (pairV B.X B.Y) valueNonpos ∧ (SubmodSubmodCondCond (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
        dist valueNonpos ((APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂))) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a₁ * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ≤ s.erA a₁ * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos))) ≤ s.erA a₁ * s.lam → ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B valueNonpos)) ((𝒮 p).T.q j E) ≤ s.erA (a' + 1) * s.lam)) := fun p => by
    by_cases mid : SubmodSubmodCondCond (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, submodMatrix_12 _, fun h => absurd h mid⟩
  choose valueNonpos fix hzo using hValueNonposSubmodMatrix
  obtain ⟨w, hw, -, -, hSmall_7⟩ := hQ 𝒮 B z _ valueNonpos hq (s.leLeftLamLe n C₀ _) (small _ (sumLeCard n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.lamBd7 (show 4 < 5 by omega), hs.oneLeLam 4]) fix
  refine ⟨B.natural3, w, hw, EvalGtNcard.mono (((shadow.depGt lift).depGt hRedEqVerts).depGt hSmall_7) ?_ ?_⟩
  · linarith [hs.addBd26 a', hs.powLeLeOneInvPosLe (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.valPos4 (a' + 1),
      hs.powLeLeOneInvPosLe2 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, opTgt⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hCoeffMemBd⟩ := hat _ B.natural3 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, monic35⟩ := hat 1 B.natural2 le_rfl p
  have hz₀ : dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hCoeffMemBd monic35
    rw [← (𝒮 p).dist8, DenseD.coneMatEq, DenseD.isoEqEq, dist_comm] at h₁
    have h₂ := distBd (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)) ((𝒮 p).evalEqZero2 (yh p E₁))
      (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))
    rw [AGG.resE, RMA.distE, hs.lamE, ← AGG.resE] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ monic35) hl.le
    linarith [opTgt E₁ hCoeffMemBd, hs.oneBd14 4, dist_triangle4 (A.reduceFil p.1 z) ((APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G))))
      ((APF.RMA.box ((𝒮 p).evalEqZero2 (yh p E₁)) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂)))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locA (locAux_13 (coord3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLt2 j hj).eqv _ _ hE.1, ← (𝒮 p).dist8, DenseD.appTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem Arithmetic.AbsCast.maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 2 * a' + 5 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 258 ∧ (Arithmetic.AbsCast.SubIffFam d n C₀ j a c → Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, hAr2, hloc⟩ := Arithmetic.AbsCast.distLeLam_4 n h₀ (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, range117⟩ := Arithmetic.AbsCast.isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    h,
    hloc,
    range117,
    Arithmetic.AbsCast.arSubIff3 (n := n) hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticBound_2 n h₀,
    Arithmetic.AbsCast.oneBd15 n,
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulBd7 2 (a' + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lamStrictBd
  have hq := s.leLeftLamLe n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := mulEqCard.1
  obtain ⟨g, l', indepFunGt, move⟩ := locEqCoord (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.hLt2 j hj).eqv) (locAux_13 (coord3 hq l).1) g
  rw [show moveVar g (lieLeNorm (coordVar _ l)) = lieLeNorm (coordVar _ l') from congrArg lieLeNorm move] at lift'
  have hX := coord3 hq l'
  have ind := indepA (dependsCoord _ l') hI (Finset.disjoint_singleton_left.2 indepFunGt)
  choose E₀ dist12 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind mulEqCard hV
  obtain ⟨w, hw, hSmall_7⟩ := range117 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) mulEqCard.1 (indepEquiv hX ind) (small _ (sumLeCard n _))
    (hy.g hA g)
  have hGLeLam : s.lamE ≠ 0 := fun e => hl.ne' (by rw [← hs.lamE, e, NNReal.coe_zero])
  have leRfl_3 : RedFun 𝒮 (2 * s.erA (a' + 1)) (5 * s.erA (a' + 1)) (s.lamE⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine EvalGtNcard.mono (EvalGtNcard.depGt lift' hSmall_7) (by linarith [hs.powLeLeOneInvPosLe (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFil p.1 (g • y)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.q j (E₀ p))) ≤ s.erA (a' + 1) * s.lam := by
      rw [← hs.pow20 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (dist12 p)) (pow_pos hs.valPos5 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).dist8, DenseD.isoEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := RMA.distE s.lamE (A.reduceFil p.1 (s.lamE⁻¹ • w)) ((𝒮 p).evalEqZero2 ((𝒮 p).T.G (j + 1) E))
    rw [AGG.resE, smul_smul, mul_inv_cancel₀ hGLeLam, one_smul, hs.lamE, ← AGG.resE] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have subfieldEq_2 := hs.mulLeOne2 a'.succ_pos
  obtain ⟨G, hShadow, submodExpEq_7⟩ := hSupE 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.eqvReflMat _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith)
    (hw.smul hA s.lamE⁻¹) leRfl_3
  refine ⟨G, hShadow.mono le_rfl ?_, submodExpEq_7.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lamE]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.logBd2)
  all_goals linarith [hs.addBd26 a', hs.valPos4 (a' + 1), hs.valuePos_21 1]
end
end
end
/- P.M09165 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
theorem Arithmetic.AbsCast.mapsToE
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [Arithmetic.AbsCast.subIff6,
    Arithmetic.AbsCast.arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
theorem Arithmetic.AbsCast.iterate (b : ℕ) (hb : 0 < b)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 9 * b + 18 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erA b) ∧ MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1))) := by
  obtain ⟨a₁, hAr2, honeA⟩ := Arithmetic.AbsCast.ackMem (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨a₂, hArBd, hstepA⟩ := Arithmetic.AbsCast.lamBound_26 (n := n) hA h₀ (b + (2 * b + 3)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C₁, hArMvP, honeA⟩ := honeA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hHstepArith, hstepA⟩ := hstepA c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    honeA,
    hstepA,
    Arithmetic.AbsCast.evalE9 1 (2 * b + 3) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (C₁ + C₂ + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd hArMvP hHstepArith
  set ε := s.erA (b + (2 * b + 3)) with hε
  have hl := hs.lamStrictBd
  have ht := hs.t
  have hε0 : 0 < ε := hs.valPos4 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpowA : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have hPowEqLtFloorAddOne : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have hCardLePow : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have normLeEval : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.erA b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) hCardLePow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow20 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lamBd7 (show 2 < 3 by omega), hs.oneLeLam 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.lamBd8 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.erA b ^ 2 = s.erA (2 * b) := by rw [Sc.erA, Sc.erA, ← pow_mul, mul_comm]
  refine (existsValCond (M := M) (N := fun y => radius y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.erA (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => MvPIsLeft d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (ValH := fun y => MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1))
    (by have := hs.valPos4 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, ratMono hs hy (normLeEval i hi).1 (normLeEval i hi).2.1 (normLeEval i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.erA (2 * b) = s.t ^ 2 := by
      have := hs.pow20 (2 * b) 0
      rw [zero_add, Sc.erA, Sc.erA, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.erA, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right hPowEqLtFloorAddOne (half_pos (mul_pos (hs.valPos4 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, sqrtLog_7⟩ := honeA 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (valNN _) sqrtLog_7 2⟩
  · intro i hi y hy sqrtLog_7
    obtain ⟨hR, hD, he⟩ := normLeEval i hi
    have hLamEqAbsLeOfSqLeSq : radius y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' sqrtLog_7 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', sFinA, move⟩ := hstepA 𝒮 j hj B G y _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega))) hy hR
      (by linarith) (by linarith [hs.mulLeOne2 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.erA b * s.lam) ^ 2) with small | largeAux
    · have : √Ψ ≤ s.erA b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.valPos4 b) hl).le, small⟩
      exact .inl (EvalGtNcard.mono move (hs.powLeLeOneInvPosLe (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', ratMono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at largeAux
      linarith [mul_le_mul_of_nonneg_right (hs.mulBd8 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem Arithmetic.AbsCast.starE {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : 9 * a' + 27 ≤ Arithmetic.AbsCast.srA.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j a c → Arithmetic.AbsCast.KeepKeep d n C₀ j a' C')) := by
  obtain ⟨a, hAr2, hitAux⟩ := Arithmetic.AbsCast.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨C', hArBd, hitAux⟩ := hitAux c (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    Arithmetic.AbsCast.famZMod_3 (n := n) h₀ h,
    hitAux,
    Arithmetic.AbsCast.mapsToE (d := d) (n := n) h₀,
    Arithmetic.AbsCast.oneLeLam_2 (a' + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs lamAux_116 hitAux hper one 𝒮
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end
end
end
/- P.M05601 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.TranscendentalEval
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.inj2
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [Arithmetic.AbsCast.arSubIff8 (A := A) (n := n) h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
theorem Arithmetic.AbsCast.lamBd28 (C₁ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 30 * C₁ + 79 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) →
    ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', hAr2, hproj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (C₁ + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hproj,
    Arithmetic.AbsCast.arSubIff3 (n := n) hA h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.inj2 (n := n) hA h₀,
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.powBdA19 n 0 1 (Arithmetic.AbsCast.xLeSr2 (n : ℝ)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s hproj hSupE htrAux mulEqCard ⟨_, erA, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
  clear hAddLeAr hAr2
  have tiA : s.tiA (C₁ + 1) ≤ s.tiA 1 := anti (by omega)
  have hw₀ : 0 ≤ winMass s.srMem := by linarith [hw.hLe_7, hw.pos]
  obtain ⟨w', hRatCard, -, hred⟩ := hproj 𝒮 L w _ D u hL.detLog logHeightLeNum (pow_le_pow_right₀ hl (by omega)) hD
  have lift : RedFun 𝒮 (ς + s.tiA 1) (e + 2 * s.tiA 1) w' (fun p => (𝒮 p).T.ValMvPH j α) L :=
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist8] at h₃
      linarith [dist_triangle (A.reduceFil p.1 w') ((𝒮 p).evalEqZero2 (stabProj L (u p))) ((𝒮 p).evalEqZero2 ((𝒮 p).T.ValMvPH j α E))]
  have unit : √(n * winMass s.srMem) ≤ 1 := by
    have h₁ : s.erA 1 ≤ 1 := by simpa [Sc.erA] using erA (Nat.zero_le 1)
    have h₂ : n * winMass s.srMem ≤ n * s.erA 2 := by gcongr; exact hw.expBd2
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := hSupE 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.toNNRealEqPow j hj α hα E hE).1,
    (mulBd12 _ hj hα hw₀ hE).trans unit, ((icc5 _ hj hα).isCentered E hE).eNNRealLeBall⟩) (mulEqCard z L hz hL) (by linarith)
    (by linarith [pos 1]) hRatCard lift
  exact htrAux 𝒮 _ y L z _ _ ε _ (fun p => ⟨(icc5 _ hj hα).eqv, loLe _ hj hα⟩) hz hL hy hlift renaming10 (by linarith)
theorem Arithmetic.AbsCast.adjoinEq_2 (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hAr2, hSLeUniv⟩ := Arithmetic.AbsCast.polynomialEqIdeal (n := n) hA h₀ C₁ κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨c₂, hArBd, hrem⟩ := Arithmetic.AbsCast.lamBd28 (n := n) hA h₀ 4 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hSLeUniv,
    hrem,
    Arithmetic.AbsCast.addNeLog n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.smBd5 n h₀ 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLeLam_3 (n := n) hn κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.arithmeticSubIff_5,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.lamNonneg,
    Arithmetic.AbsCast.mulBd7 16 (κ + 5) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalE9 2 κ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 2 c₁ (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd (2 * C₁) 1 (Arithmetic.AbsCast.mulLeSr2 C₁) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2,
    Arithmetic.AbsCast.evalEqDep 8 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
  clear hAddLeArith_2 hAr2 hArBd
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 8 ≤ s.J := ht.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have nonnegStarEq := sm83 (J := s.J) (z := z / 2 + s.logSubIff n C₀) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z - Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans (zeroLeCardDistinct.trans hκ))
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j (α - 1 / k)) ((𝒮 p).T.ValMvPH j (1 / k)) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (icc5 _ hj m₂) (loLe _ hj m₁) (loLe _ hj m₂) nonnegStarEq.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegStarEq
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, logHeightLeNum, hred⟩ := hSLeUniv 𝒮 j k (expSubIff z) α ε₁ ε₂ D₁ D₂ ⟨_, _, nonnegStarEq.detLog, sY.detLog, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩ hj hk zeroLeCardDistinct hQ (by linarith) hα hα' hε hPowBd73 hPowBd75
  have hw₁ : 0 ≤ 2 * s.srMem * √(winMass s.srMem) / k := by have := hw.pos; positivity
  refine ar23 (hrem 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : s.val5 * Real.log (expSubIff z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : s.t⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : s.erA (κ + 5) ≤ s.t⁻¹ := by simpa [Sc.erA] using erA (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg (powNonneg l₁ hnPAux) (powNonneg l₂ hnPAux))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, hMulMemAdjoin.trans inv, by linarith]
    linarith
end
end
end
/- P.M55865 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : κ + 6 ≤ Arithmetic.AbsCast.srA.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C')) := by
  obtain ⟨C', hAr2, h⟩ := Arithmetic.AbsCast.adjoinEq_2 (n := n) hA h₀ C₁ κ (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    Arithmetic.AbsCast.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
theorem Arithmetic.AbsCast.zLeLam {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hAddLeArith_2 : a + 2 ≤ Arithmetic.AbsCast.srA.al) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic.AbsCast.inj2 (n := n) hA h₀,
    Arithmetic.AbsCast.arSubIff7 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.powBdA19 2 0 a (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.mulBd7 1 (a + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
  clear hAddLeArith_2
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algMap n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJA])) (one_le_pow₀ hJA)) hbase
  have size : Real.exp z ≤ s.logLeRk2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (smLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem Arithmetic.AbsCast.fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] [Arithmetic.AbsCast.Bd (C₁ : ℝ)] [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : a' + 10 ≤ Arithmetic.AbsCast.srA.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic.AbsCast.srA.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic.AbsCast.SubIffFamCond_3 d n C₀ (j + 1) a c → Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ j a c → Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hAddLeAr => ?_⟩
  obtain ⟨c', hAr2, xRepAux_3⟩ := Arithmetic.AbsCast.subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨M, hArBd, hM⟩ := Arithmetic.AbsCast.rLeLam n h₀ C₁ c c' (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3,
    hM,
    hT,
    Arithmetic.AbsCast.zLeLam (n := n) h₀ hj hT0Aux hA (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.mulLePow_17 C₁,
    Arithmetic.AbsCast.powBoundAux_99 (κ := a' + 3) (by omega),
    Arithmetic.AbsCast.addLeMul (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    Arithmetic.AbsCast.rLeAdd a',
    Arithmetic.AbsCast.lamNonneg,
    Arithmetic.AbsCast.arSubIff2,
    Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.mulLePow2 n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
  clear hAddLeArith_2 hAddLeAr hAr2 hArBd
  change 0 ≤ s.val5 at σ
  change s.t ^ (a' + 3) ≤ s.kkA (a' + 3) at hk
  change (s.kkA (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kkA (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowA : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.val5 * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.erA (a' + 3 + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z (TranscendentalEval.oneA s (a' + 3) k r)
    (s.val5 * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalEval.add35]
    refine TranscendentalEval.ar23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.val5 * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowA c', mul_nonneg r.cast_nonneg (hpowA M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalEval.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBd75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine TranscendentalEval.ar23 (xRepAux_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepA k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowA c'])) (le_of_eq ?_) ?_
    · simp only [TranscendentalEval.oneA, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalEval.addBd51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalEval.mulBd20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCond_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(winMass s.srMem) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcard.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalEval.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
theorem Arithmetic.AbsCast.ar30 (C₁ : ℝ) (a : ℕ) : Arithmetic.AbsCast.SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic.AbsCast.antitoneBd,
    Arithmetic.AbsCast.evalEqDep 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end
end
end
/- P.M12275 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AbsCast
open APF APF.ResGeo APF.PPM RMA
section GoodTower
variable [K : srA] {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.erA a ≤ s.erA a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
def subringMvPowerSeries_2 : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * subringMvPowerSeries_2 j + 1729
omit K in
theorem addEqPow_13 (j : ℕ) : subringMvPowerSeries_2 j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [subringMvPowerSeries_2, pow_succ]; omega
variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]
theorem succPosLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → subringMvPowerSeries_2 j ≤ K.be → SubIffFamCond_3 d n C₀ j a (subringMvPowerSeries_2 j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => filterUpwardsIsRat hA a
  | succ j ih =>
    intro hj a₅ halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    rw [subringMvPowerSeries_2] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := maxIdealId2 hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := castEqV hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := eval8 hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := starE hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (subringMvPowerSeries_2 j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨diagonalAux_6, f₅, hCBd3⟩ := h₅ c₄ (by omega)
    exact (hCBd3 (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)
theorem monoZeroLeLe (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → subringMvPowerSeries_2 j + 225 ≤ K.be → SubIffFam4 d n C₀ C₁ j a (subringMvPowerSeries_2 j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (ar30 hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' halAux hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ halAux)
    have hS : subringMvPowerSeries_2 (j + 1) = 2 * subringMvPowerSeries_2 j + 1729 := rfl
    obtain ⟨a, singleIdentity, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a' (by omega)
    have h₁ := succPosLe hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans halAux) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ halAux)) (by omega)
    obtain ⟨c, polynomialEqMvPolynomial, hc⟩ := h (subringMvPowerSeries_2 (j + 1)) (by omega)
    exact polynomialEqMvPolynomial ▸ hc h₁ (h₂.mono (by omega))
theorem zLeValEq (hA : d.NumMap C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] (halAux : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erA 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := addEqPow_13 ((j : ℕ) + 1)
  exact (monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end GoodTower
open Classical in
def resLog {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5
theorem resLogGt {A : AGG} (d : ArakDeg A) {C : ℝ} (h : d.NumMap C) {n C₀ m b c : ℕ} {C₁ J : ℝ} (h₀ : 10 ≤ C₀)
    (aeval0 : n ≤ m) (hMBound_15 : C₀ ≤ m) (hMBound_14 : C₁ ≤ m) (max6 : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J) (finsuppSingle_53 : Real.log J ^ (b * c) ≤ J) :
    resLog d (fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : srA := ⟨m, b - 1, c, by omega, by omega⟩
  have : Bd (n : ℝ) := ⟨Nat.cast_le.2 aeval0⟩
  have : Bd (C₀ : ℝ) := ⟨Nat.cast_le.2 hMBound_15⟩
  have : Bd C₁ := ⟨hMBound_14⟩
  have : Bd C := ⟨max6⟩
  have all := iffIffSr.1 ((zLeValEq (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))))))
  have idealLeOne : (7 : ℝ) ≤ Real.log J := (xLeSr (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ Real.log J := by linarith
  have hJA : (7 : ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans finsuppSingle_53)
  have ok : ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA : Real.log J ^ (b - 1) ≤ l :=
      calc Real.log J ^ (b - 1) = Real.log J ^ (b - 1) * 2 / 2 := by ring
        _ ≤ Real.log J ^ (b - 1) * Real.log J / 2 := by gcongr; linarith
        _ = Real.log J ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_⟩
    calc l ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT finsuppSingle_53 idealLeOne
  intro Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have existsCongr : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    combEqAdd_3 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJA.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSubIff ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, suppLeLog, hUnivGtGood, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.val5, Sc.t, Sc.srMem]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDepPos_3 : DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I : Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDepPos_3).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.erA, Sc.t]; linarith)
end Arithmetic.AbsCast
end
end
/- P.M03349 -/
section
noncomputable section
namespace Arithmetic.E
open APF
theorem arithmeticAux_278 : LogResLogCond :=
  fun d _ h _ _ _ _ _ _ _ h₀ aeval0 hMBound_15 hMBound_14 max6 hb hc hT hs => Arithmetic.AbsCast.resLogGt d h h₀ aeval0 hMBound_15 hMBound_14 max6 hb hc hT hs
theorem arithmeticAux_368 : SubmodMaxCond :=
  maxLeTrans_2 PairUpper.logCastNonneg arithmeticAux_278 PairUpper.unfoldLtOfLtOfLe_2
theorem leTransArith_2 : AuxConstantPowerSeries :=
  leTransAux_6 arithmeticAux_368 PairUpper.unfoldSubmod_2
theorem arithmeticAux_83 : MaxCondCardCondCond :=
  analyticAtAux_42 PairUpper.maxCond_3 PairUpper.maxCond_6 PairUpper.maxCond PairUpper.absPowMulComm PairUpper.cardCond_27 PairUpper.cardCond_32 PairUpper.cardCond_30
    PairUpper.primesCond_2 PairUpper.hBHq PairUpper.primesCard PairUpper.cardTransLt PairUpper.arithmeticAux_110 PairUpper.filterLeDivIff PairUpper.filterPrimes_3
    PairUpper.logCastNonneg arithmeticAux_278 PairUpper.unfoldLtOfLtOfLe_2 PairUpper.castNonnegLog PairUpper.hzNonneg PairUpper.partsDep
    PairUpper.WinWt.leTransOneLePow PairUpper.logTpos PairUpper.WinWt.leTransLtOfLtOfLe PairUpper.hzErr PairUpper.logPowBd PairUpper.powLog PairUpper.powBoundCastNonneg
end Arithmetic.E
end
end
/- P.M46179 -/
section
namespace Arithmetic.E.InlH
theorem arithmeticFilter_2 : HeightTransferSubmodCond :=
  transferHeightTransfer_2 arithmeticElimInr arithmeticAux_83
    WinWt.FamA.unfoldFam_2
    WinWt.FamA.unfoldFam_3
    WinWt.FamA.unfoldFam
    WinWt.HtTransferA.transferAux_3
    WinWt.SubmodPrimesCond_2.hEHu
    WinWt.EqSelfIffTrueSqrtEqZeroTheory.gramKeyUnfold
    WinWt.EqSelfIffTrueSqrtEqZeroTheory.keyUnfold_2
    WinWt.ArithInlCondCond_3.arithmeticInlCond_5
    WinWt.SubmodSizesCond_2.hCompAux_2
    WinWt.SubmodSizesCond.hcardAux_2
    WinWt.DistLeMulMassTheory.liftResDistTriangle_2
    WinWt.DistLeMulMassTheory.liftResDistTriangle
    WinWt.SubmodSubgroupEquivCond_6.submodEEq
    WinWt.SubmodSubgroupEquivCond_6.arithmeticInlCond_6
    WinWt.DistLeMulMassTheory.distTriangle_2
    WinWt.DistLeMulMassTheory.distTriangle_4
    WinWt.DistLeMulMassTheory.distTriangle_3
    WinWt.SubmodPrimesCond_3.hBCard_2
    WinWt.SubmodCond_34.arithmeticInlCond_9
    WinWt.SubmodCond_34.mHy_4
    WinWt.HCompMeanTheory.lamMean
    WinWt.HCompMeanTheory.hCompHE
    WinWt.UnitSpecIsUnitOfDvdUnitTheory.castAbs
    WinWt.UnitSpecIsUnitOfDvdUnitTheory.castAbs_2
    WinWt.SubmodFamCond_2.hyDist
    WinWt.HCompMeanTheory.dsimpResEq
    WinWt.SubmodFamCond_2.mHy_3
    WinWt.SubmodFamCond_2.mAddGt
    WinWt.HCompMeanTheory.dsimpDist
    WinWt.SubmodPrimesCond_4.arithmeticInlCond_4
    WinWt.SubmodMCond.mHy_2
    WinWt.SmH.arithmeticInlCond_8
    WinWt.SmH.arithmeticInlCond_7
theorem arithmeticArithFilter : ArithInlCondCond_2 :=
  arithmeticInlCond arithmeticElimInr arithmeticAux_83 arithmeticFilter_2 WinWt.PowSqLe.hclosureHcard WinWt.PowSqLe.arithmeticInlCond_3
end Arithmetic.E.InlH
end
/- P.M07370 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.IndepH RLat
variable {R : UFTopUnif}
def onePosLeRfl_2 (S : IndepH R) (hn : 0 < R.n) : DistGtValSubringFilterDepth R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.leAddRightGood hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UFTopUnif.cGt _)
structure Data (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 R.n → smVarieties
  hElimGt : R.LocMeasureCond_2 Z (zMembership_2 R τ)
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E
namespace Data
variable {X : mat7} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)
abbrev T : IndepH R := d.S.toIndepH
def s : ℝ := √d.T.κ
def mvPEqEval (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : d.T.X := existsFiniteDimensionalFinrank (onePosLeRfl_2 d.T d.hn) d.Z y s t
def valA2 (y : Pt unifOnA) : d.T.X := d.mvPEqEval y (fun β => τ β.submatId) 0
def val (x : DepTight (Pt unifOnA) R.n) : d.T.SubGtCarrier := (d.T.supId (d.mvPEqEval x.y x.s x.t)).step (x.β * d.s)
def valPrimes (z : Pt unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)
theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
theorem depthAux_15 : IntLog R τ 0 := depthAux_9 fun l => (d.hτ l).1
variable {y z : Pt unifOnA} {u : ℕ → ℕ} {g : ℝ}
theorem top (hy : IntLog R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valuationSubringEqOne.1 valuationSubringEqOne.2
theorem depEqEq_2 (hy : IntLog R τ y) {s t : InrD R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : d.mvPEqEval y s t = d.mvPEqEval 0 s t :=
  depEq_20 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy h
theorem addEq_49 (hy : IntLog R τ y) (s s' t t' : InrD R.n → ℝ≥0) :
    d.mvPEqEval y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.mvPEqEval y s t) (d.mvPEqEval y s' t')) :=
  depEq_26 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s s' t t'
theorem depIdEq (hy : IntLog R τ y) (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : d.mvPEqEval y (ξ • s) (ξ • t) = ξ • d.mvPEqEval y s t :=
  depEq_24 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy ξ s t
theorem valuationEq_59 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : d.T.D (d.mvPEqEval y s t) = matA (d.mvPEqEval y s t) (d.valA2 y) :=
  depEq_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
theorem logE10 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : matA (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) = 0 :=
  depEqZero_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
theorem mvPEqLam (hy : IntLog R τ y) (t : InrD R.n → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.mvPEqEval y 0 t) :=
  depAux_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valuationSubringEqOne.1 (valuationSubringEqOne.2.symm ▸ one_pos) _ _ _ _
theorem finrankEqGt (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) :
    d.T.KillingSm (d.mvPEqEval y s t) fun p => d.T.ζ p (rkE (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (finrankEqDep_2 d.hElimGt hy).addGtLog α⟩) (finrankEqGt_2 d.hat) _
theorem mvPolyEqSubtype {x : DepTight (Pt unifOnA) R.n} (hy : IntLog R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.mvPEqEval x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (finrankEqGt_2 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu
theorem valuationPrimesMembership (x : DepTight (Pt unifOnA) R.n) (hy : IntLog R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.mvPEqEval x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.mvPEqEval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valuationSubringEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩
theorem valuationPrimesEq (y : Pt ℤ) : d.valPrimes (fun l => (y l : unifOnA)) = d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 fun l => (y l : unifOnA)) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    infEq_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.T.evalIff valuationSubringEqOne.1 valuationSubringEqOne.2 y
  simp only [valPrimes, valuationPrimesIff e]
theorem distBd6 (t : InrD R.n → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPEqEval 0 0 0 = 0 := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.depthAux_15).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β
theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]
theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith
theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le
theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
theorem intSubr (s : InrD R.n → ℝ≥0) (β : ℝ) (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntLog R τ z) (e : z 6 = coeffEqSupp u)
    (hs : ∀ b, s b = if InrD.submatId b = 6 then 1 else 0) : d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPEqEval z s 0) (x' := d.mvPEqEval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (finEq_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl
theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : IntLog R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatId, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPEqEval z 0 (fun β => ω β.submatId) = d.mvPEqEval 0 0 fun β => ω β.submatId := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.mvPEqEval 0 0 (fun β => ω β.submatId))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.mvPEqEval 0 0 fun β => ω β.submatId)) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω β.submatId).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ β.submatId) fun β => ω β.submatId
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith
theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']
theorem evalEq_145 {x : sm6 (DepTight (Pt unifOnA) R.n)} (hx : x.ForAllA fun a => IntLog R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩
theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes
theorem facBd : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'
theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1
theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.facBd.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩
def prod5 : PadicFrobenius X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  valuationPrimesEq := d.valuationPrimesEq
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ := d.intSubr
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  facBd := d.facBd
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'
end Data
theorem dataProdEq {X : mat7} (h : ∀ R : UFTopUnif, 0 < R.n → Nonempty (FSF X R)) : TightCond X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨Data.prod5 ⟨S, hn, hτ', Z, hZImpl, E, hE⟩⟩
end APF.PPM
end
end
/- P.M64616 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.WinWt.HtsPminTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperatorsTheory
theorem powEq_259 {J : ℝ} (hJA : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]; congr 1; ring
theorem unfoldMulLeMulOfNonnegRight {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (S : Frobenius d n)
    {Z : σ → sm16} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : SmBd S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : SmBd S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (hq P hP logHt8 E hE).trans he⟩
theorem sEval {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : PowSqLe S b J t) (hB : LogScale n b C S.c₀ J t) (hClBallMem : 0 ≤ X) (algebraicClosureAux_18 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0Aux : 0 < k) (real48 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htsAux : ht s ≤ J ^ (3 / 2 : ℝ))
    (hENNRealGt : eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k + √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k)) (p - π') (m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T)) :
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5) := by
  have hByEq_5 : (20 : ℝ) ≤ J := hB.hJBound
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have hLog12 : (20 : ℝ) ≤ t := by
    have h1 := hB.hPowBd14.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have ht0Aux : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with starProjectionAux
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0Aux _
  have hpowA : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => powEq_259 hJ0Aux j
  have formallyUnramifiedAux_5 : J = u ^ 20 := by rw [← hpowA 20]; norm_num
  have hLogEqLogLeSubOneOfPos : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpowA 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpowA 30]; norm_num
  have hPowEq_382 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpowA 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [formallyUnramifiedAux_5]; ring
  have isCM4 : J ^ 5 = u ^ 100 := by rw [formallyUnramifiedAux_5]; ring
  have hValueNeZero_34 : J ^ 10 = u ^ 200 := by rw [formallyUnramifiedAux_5]; ring
  have hbig : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← formallyUnramifiedAux_5]; exact hB.hPowLeJ_3
  have htbAux : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hbig
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hBBd2
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
        _ ≤ u ^ 20 := hbig
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have httAux : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1Aux hj).trans htu
  have hLeAddSelfEq : (20 : ℝ) ≤ u := by
    have := httAux 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hIdealGtElim : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hUnderEq : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hClBallMem algebraicClosureAux_18 j
  have hMatrixEq_3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have kAux : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := real48.trans ((hUnderEq 9).trans (httAux 9 (by norm_num)))
  have valuationAeval : (H : ℝ) ≤ u := hH.trans ((hUnderEq 10).trans (httAux 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hUnderEq 3).trans (httAux 3 (by norm_num)))
  have sqrt22 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (real48.trans (hUnderEq 9)) (hρ.trans (hUnderEq (b + 16))) kAux (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ u ^ 2 := htbAux
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hValueNonneg_53 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hValueNonneg_53)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤ u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact httAux 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hAddBound_22 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hLogEqLogLeSubOneOfPos.le) hMatrixEq_3
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hCardEq_17 : F.suppLeUniv S ≤ u ^ 30 := by
    unfold Datum.suppLeUniv
    have a1 := hIdealGtElim 26 29 (by norm_num)
    have a2 := hIdealGtElim 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have coeff52 : F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hCardEq_17
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htsAux
  have hSLeUniv : d.D (F.fiber s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 := mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hIdealGtElim 30 39 (by norm_num)
    have a2 := hIdealGtElim 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hMulEq_55 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hPowEq_382]; push_cast; exact sqrt22
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hLeAddSelfEq hu0
    have h2 := hIdealGtElim 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpmAux : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hValueNeZero_34]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨coeff52, hSLeUniv, hMulEq_55, unfoldMulLeMulOfNonnegRight S hR ?_ ?_⟩
  ·
    have hkAux : (0 : ℝ) < k := Nat.cast_pos.mpr hk0Aux
    have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0Aux
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hIdealGtElim 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkAux]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1Aux]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.zilberHeights
    obtain ⟨-, hcb⟩ := hN.srScale2 k (∑ x, (a x : ℝ)) (hku.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg) (hau.trans (by rw [formallyUnramifiedAux_5]; simpa using hIdealGtElim 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0Aux : (0 : ℝ) ≤ n := n.cast_nonneg
    have hltA : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0Aux hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hLog12]
    have hc2Aux : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0Aux
    have hμ : 2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hENNRealGt, hcb, hc1, hc2Aux, hltA]
    have hsq : √(2 * (eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j))
          + S.srScale2 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [isCM4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, formallyUnramifiedAux_5, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.suppLeUniv S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.suppLeUniv S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diffExp : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hIdealGtElim 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diffExp, valuationAeval]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hIdealGtElim 72 99 (by norm_num)
    have a2 := hIdealGtElim 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hLeAddSelfEq]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]
end Arithmetic.E.PminBigOperatorsTheory.WinWt.HtsPminTheory
end
end
/- P.M36197 -/
section
namespace Arithmetic.E.MonicCond
theorem arithmeticAux_153 : Arithmetic.E.MonicCondSubmodCond :=
  submodInl_2 WinWt.arithmeticBddDegree WinWt.outPrime_3 WinWt.mulLeMulRightMatrix WinWt.algebraicClosureCharP WinWt.submodDistinctSupportNonempty_2
theorem computableCond_97 : ComputableCond_25 :=
  computableCond_22 WinWt.arithmeticBddDegree WinWt.outPrime_3 WinWt.mulLeMulRightMatrix WinWt.algebraicClosureCharP WinWt.submodDistinctSupportNonempty_2
end Arithmetic.E.MonicCond
end
/- P.M92695 -/
section
namespace Arithmetic.E.ConstStmt
theorem evalNe2 : Arithmetic.E.IsPoslyHomog :=
  arithmeticAux_218 cardCond logNonneg_4 hVa leMulOfPosLeftLeSucc exa castPosOut leRflSupportIff hsuppWittVector_2 wittVectorSubfield_8 keyDep
    phiAux_3 haveICharP_2 transLeCeilLe haveICharP_3 valueNonnegMulNonneg powNeZeroCastNeZero_2 hzeroZMOD hzeroZMODHkill
end Arithmetic.E.ConstStmt
end
/- P.M50632 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
theorem logEq_17 (x : ℤ) : Arithmetic.intHt x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic.intHt]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic.intHt, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]
theorem sumEq_250 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumEq_250 F l]
    simp
theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)
theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le
theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le
theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith
theorem mulBoundAux_454 {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJA), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hJA.ne']
  ring
theorem sumBound_180 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ matrixMvPoly_41 E ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J)
    (h6Aux : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - matrixMvPoly_41 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hJA.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := h6Aux.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (matrixMvPoly_41 / (σ * J)) = matrixMvPoly_41 := mul_div_cancel₀ _ hc.ne'
  have eRImpl : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (matrixMvPoly_41 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [eRImpl, e₁, e₀, eL]
  linarith
theorem sumBound_187 {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ matrixMvPoly_41 E ε : ℝ} (hσ : 0 < σ)
    (hJA : 0 < J) (h6Aux : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - matrixMvPoly_41 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  rw [← sumEq_250, ← sumEq_250]
  exact sumBound_180 (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ hJA h6Aux hL hE
section NumHt
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n}
theorem sigLePow (h : K.LamLowDepData) : K.erA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBd
  have hQ := h.powBd2 2
  have e : K.erA 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDep.LamLowDepData.lamEq_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosAux hQ, e]
  linarith
theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powBd2 2
  have hJA : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.hJBound
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosAux h.valuePos_3) hQ]
  linarith
theorem powBoundAux_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6Aux : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [negYAux, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.erA 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundAux_719 h hQ
  have hσ := h.sigPosAux
  have hJA := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJA
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1A : K.erA 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2A : K.erA 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1A hJA.le
    have b3A : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have b1A : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2A : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith
end NumHt
section DyadSample
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
theorem DepPrimesMatrixDepData.DepSubMembershipFinDepData.finAux_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → ℤ)) : A.StepGen (V.val x) :=
  AGG.actApp _ ((V.fin _ _).2 _)
theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.StepGen (f i)) (x : sm6 α) : A.StepGen (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact AGG.smsSup ih ih'
  | inf x y ih ih' => exact AGG.smsInf ih ih'
end DyadSample
section FinRules
variable {A : AGG} {d : ArakDeg A} (T : FinRules) {K : RealDep d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
def depAux_103 (x : AtomRulesTh.RelativeAt T) : G.DepTight T.dep (T.ι → ℤ) :=
  G.DepTight.map (fun v : AtomRulesTh.Pt T => polynomialMvPoly_4 a.q a.PrimrecConstCond y e v.1) x
def elimAux_102 (o : Option T.V) : T.ι → ℤ := o.elim 0 (polynomialMvPoly_4 a.q a.PrimrecConstCond y e)
variable {T a y e}
theorem evalGtDep_2 (V : a.DepSubMembershipFinDepData) (x : sm6 (AtomRulesTh.RelativeAt T)) :
    A.StepGen (x.eval fun b => V.val (depAux_103 T a y e b)) :=
  evalLeLevel (fun _ => V.finAux_14 _) x
theorem depEq_88 (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0) (s t : InrD T.dep → ℝ≥0) (β : ℝ) :
    depAux_103 T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTight T.dep (T.ι → ℤ))) hz
theorem depEqSubmatrixEq (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0) (s : PPM.UFRep) (ϖ : T.ι) (g θ : ℝ) :
    depAux_103 T a y e (G.UFRep.opTgt T.dep s (0 : AtomRulesTh.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.sgEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.sgEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTight T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring
theorem elimAux_101 (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) : ∀ o, a.IntLog (elimAux_102 T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v
theorem depAux_124 {m : ℕ} (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) {b : AtomRulesTh.RelativeAt T}
    (hb : AtomRulesTh.RelativeAt.SrLam T m b) : a.SrLam (depAux_103 T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)
theorem depForAllData {m : ℕ} (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) {x : sm6 (AtomRulesTh.RelativeAt T)}
    (hx : x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m)) : (x.map (depAux_103 T a y e)).ForAllA a.SrLam :=
  sm6.ForAllA.accCard (q' := a.SrLam) (g := fun b => sm6.atom (depAux_103 T a y e b)) (fun _ hb => depAux_124 hadm hb) hx
theorem relativeInequalityAtEqElim {m : ℕ} (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0)
    (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) :
    ∀ (o : Option T.V) (b : AtomRulesTh.RelativeAt T), AtomRulesTh.RelativeAt.SrLam T m b → AtomRulesTh.RelativeAt.relativeAt2 T o b →
      (depAux_103 T a y e b).y = elimAux_102 T a y e o ∨
        ((depAux_103 T a y e b).y = 0 ∧ (depAux_103 T a y e b).s ≤ (depAux_103 T a y e b).t) ∨
        (elimAux_102 T a y e o = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond (depAux_103 T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ AtomRulesTh.RelativeAt.DistH T b) with h | ⟨h0, hst⟩
    · left
      show polynomialMvPoly_4 a.q a.PrimrecConstCond y e b.y.1 = polynomialMvPoly_4 a.q a.PrimrecConstCond y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show polynomialMvPoly_4 a.q a.PrimrecConstCond y e b.y.1 = 0
      rw [h0]
      exact hz
theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : sm6 (AtomRulesTh.RelativeAt T)} (hw : saMvP2 x ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_103 T a y e)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : sm6 (AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3) : saMvP2 (x.map (depAux_103 T a y e)) + saMvP2 (x'.map (depAux_103 T a y e)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
theorem valuePos_182 {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < polynomialMvPoly_4 a.q a.PrimrecConstCond y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)
theorem natAbsDivisibility_2 (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ polynomialMvPoly_4 a.q a.PrimrecConstCond y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _
end FinRules
section primeAlgNumbers
variable {A : AGG} {d : ArakDeg A} {T : FinRules} {K : RealDep d T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}
theorem sigNonneg {s : PPM.UFRep} {m : ℕ} (hT : AtomRulesTh.OrderHypotheses T s m) (hK : K.LamLowDepData)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.valPos7.le) hK.sigPosAux.le
theorem natAbsDivisibility_3 (hvAux : AdmRules T Q' K.J a.q y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((hvAux.mvPIffVal r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)
theorem pairwiseGtCoprime_2 (hvAux : AdmRules T Q' K.J a.q y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have hAevalEqPow := (hvAux.mvPIffVal r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h))
theorem valueEqZero_661 (hvAux : AdmRules T Q' K.J a.q y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → polynomialMvPoly_4 a.q a.PrimrecConstCond y e r.z l = 0 := by
  intro l hl
  rcases hvAux.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [polynomialMvPoly_4, h0, zero_mul]
end primeAlgNumbers
section Laws
variable {A : AGG} {d : ArakDeg A} {T : FinRules} {K : RealDep d T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}
theorem evalLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (hvAux : AdmRules T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω) (sigAux_8 : DepForAllDataCond_3 V) (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v))
    (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : sm6 (AtomRulesTh.RelativeAt T)) (hx : x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (AtomRulesTh.RelativeAt.SrLam T m))
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_103 T a y e b)) ≤
      V.val (depAux_103 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_103 T a y e b)) ⊔ (x'.eval fun b => V.val (depAux_103 T a y e b))) ⊓
      V.val (depAux_103 T a y e (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_103 T a y e b))) :
    boundCondPrimesLog A a.q (x.eval fun b => V.val (depAux_103 T a y e b)) (x'.eval fun b => V.val (depAux_103 T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * RLat.rel (x.eval fun b => V.val (depAux_103 T a y e b)) (x'.eval fun b => V.val (depAux_103 T a y e b)) -
        a.matDep2 (polynomialMvPoly_4 a.q a.PrimrecConstCond y e r.z) (x.eval fun b => V.val (depAux_103 T a y e b)) - a.matDep2 0 (x'.eval fun b => V.val (depAux_103 T a y e b)) + K.erA 2 * K.J := by
  have hβ' : ∀ β, (x.map (depAux_103 T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [sm6.eval17, ← depEq_88 hz]
    exact hβ β
  have hEval_5 : ((x.map (depAux_103 T a y e)).eval V.val ⊔ (x'.map (depAux_103 T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.InrD.submatId β), r.γ * s.N⟩ ≤ (x'.map (depAux_103 T a y e)).eval V.val := by
    rw [sm6.eval17, sm6.eval17, ← depEq_88 hz]
    exact hCutEqMin
  have hL := sigAux_8 (polynomialMvPoly_4 a.q a.PrimrecConstCond y e r.z) r.ω (r.γ * s.N) (x.map (depAux_103 T a y e))
    (x'.map (depAux_103 T a y e)) (hadm r.z) (hS r hr) hω (valueEqZero_661 hvAux hr) (depForAllData hadm hx)
    (depForAllData hadm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [sm6.eval17, sm6.eval17] at hL
  exact hL
theorem arithmeticLeEval (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (varArith : VarRepInlCondLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTh.OrderHypotheses T s m)
    (hvAux : AdmRules T Q' K.J a.q y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (x x' : sm6 (AtomRulesTh.RelativeAt T)) :
    ∑ i : Fin r.pl.length, (Arithmetic.intHt (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        RLat.rel (x.eval fun b => V.val (depAux_103 T a y e b)) (x'.eval fun b => V.val (depAux_103 T a y e b)) -
      BdH.logRel A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (depAux_103 T a y e b))
        (x'.eval fun b => V.val (depAux_103 T a y e b))) ≤
      boundCondPrimesLog A a.q (x.eval fun b => V.val (depAux_103 T a y e b)) (x'.eval fun b => V.val (depAux_103 T a y e b)) := by
  have h := (varArith.exact.powBd10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x)
    (evalGtDep_2 (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => sigNonneg hT hK hr (List.getElem_mem i.2)) (fun i => natAbsDivisibility_3 hvAux hr (List.getElem_mem i.2))
    (pairwiseGtCoprime_2 hvAux hr)
  simp only [← logEq_17] at h
  exact h
theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (varArith : VarRepInlCondLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTh.OrderHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hvAux : AdmRules T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω) (sigAux_8 : DepForAllDataCond_3 V)
    (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : sm6 (AtomRulesTh.RelativeAt T))
    (hx : x.ForAllA (AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (AtomRulesTh.RelativeAt.SrLam T m)) (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_103 T a y e b)) ≤
      V.val (depAux_103 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_103 T a y e b)) ⊔ (x'.eval fun b => V.val (depAux_103 T a y e b))) ⊓
      V.val (depAux_103 T a y e (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_103 T a y e b))) :
    ((r.pl.map fun f => Arithmetic.intHt (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RLat.rel (x.eval fun b => V.val (depAux_103 T a y e b)) (x'.eval fun b => V.val (depAux_103 T a y e b)) ≤
      (r.pl.map fun f => BdH.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (depAux_103 T a y e b))
        (x'.eval fun b => V.val (depAux_103 T a y e b)) / (K.sig * K.J)).sum -
        a.matDep2 (polynomialMvPoly_4 a.q a.PrimrecConstCond y e r.z) (x.eval fun b => V.val (depAux_103 T a y e b)) / (K.sig * K.J) -
        a.matDep2 0 (x'.eval fun b => V.val (depAux_103 T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := evalLeSig V s m hQ hvAux hS sigAux_8 hadm hz hr hω x x' hx hx' hw hβ hCutEqMin
  have h6Aux := arithmeticLeEval V s m varArith hK hT hvAux hr x x'
  have hErrBd : K.erA 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (mulLeSig hK hQ).1
    have h0 : 0 ≤ K.erA 2 * K.J := mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le
    linarith
  exact sumBound_187 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ))
    (fun f => BdH.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (depAux_103 T a y e b))
      (x'.eval fun b => V.val (depAux_103 T a y e b)))
    (fun f => f.g * s.N) hK.sigPosAux hK.valuePos_3 h6Aux hL hErrBd
def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (varArith : VarRepInlCondLiouvilleData) (hK : K.LamLowDepData) (hT : AtomRulesTh.OrderHypotheses T s m)
    (hQ : K.Q = 100 * m ^ 3) (hvAux : AdmRules T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω) (htop : DepForAllDataCond_4 V)
    (depCond_7 : DepCond_12 V) (hcon : DepSigCond V) (sigAux_8 : DepForAllDataCond_3 V) (hadm : ∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v))
    (hz : polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v))
    (hshapeImpl : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    AtomRulesTh.RelativeAr T s m (fun v l => Arithmetic.intHt (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depAux_103 T a y e b)
  Ψ o S := a.matDep2 (elimAux_102 T a y e o) S / (K.sig * K.J)
  io S S' := boundCondPrimesLog A a.q S S' / (K.sig * K.J)
  ixA r f S S' := BdH.logRel A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (varArith.exact.univPiFinset A d a.q a.Λ _ _ (evalGtDep_2 (y := y) (e := e) V x)
      (evalGtDep_2 (y := y) (e := e) V x')).1 (mul_pos hK.sigPosAux hK.valuePos_3).le
  finBd2 r hr f hf S S' := mulBoundAux_454 hK.sigPosAux hK.valuePos_3
      (varArith.steps.1 A (y r.z f.ϖ).natAbs _ S S' (sigNonneg hT hK hr hf)).2 (logEq_17 _)
  addBd25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosAux hK.valuePos_3)
      (varArith.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (sigNonneg hT hK hr hf))
  valLeAdd2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      ((varArith.exact.powBd10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x) (evalGtDep_2 (y := y) (e := e) V x')).2.1
        _ _ S (sigNonneg hT hK hr hf) (natAbsDivisibility_3 hvAux hr hf)).1
  valLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      ((varArith.exact.powBd10 A d a.q _ _ (evalGtDep_2 (y := y) (e := e) V x) (evalGtDep_2 (y := y) (e := e) V x')).2.1
        _ _ S (sigNonneg hT hK hr hf) (natAbsDivisibility_3 hvAux hr hf)).2
  top o x hx hw := by
    have h := htop (elimAux_102 T a y e o) (x.map (depAux_103 T a y e)) (elimAux_101 hadm o) (depForAllData hadm hx)
      (depBound_20 hQ hw)
    rw [sm6.eval17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosAux hK.valuePos_3) (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le) h
      (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosAux hK.valuePos_3)
      (varArith.exact.univPiFinset A d a.q (a.mv (elimAux_102 T a y e o) • a.Λ) _ _ (evalGtDep_2 (y := y) (e := e) V x)
        (evalGtDep_2 (y := y) (e := e) V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le)
      (depCond_7 (elimAux_102 T a y e o) (depAux_103 T a y e b) (elimAux_101 hadm o) (depAux_124 hadm hb)
        (relativeInequalityAtEqElim hz finsuppSingle_53 o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplAux⟩ := hshapeImpl r hr
    obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := hplAux f hf
    have h := hcon (polynomialMvPoly_4 a.q a.PrimrecConstCond y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.sgEval T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.InrD.submatId β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) hDepPos_3 (valuePos_182 ((hvAux.mvPIffVal r hr).1 f hf).1) (natAbsDivisibility_2 r.z f.ϖ) hg0 hgQImpl
      (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixEq hz s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosAux hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m varArith hK hT hQ hvAux hS sigAux_8 hadm hz hr (hshapeImpl r hr).1 x x' hx hx' hw hβ hCutEqMin
end Laws
theorem hshapeEquivFin : DepCondLiouvilleCond_8 := by
  intro varArith hshapeImpl hnum A d T K a V s m Q' y e hK hT hQ hQ' hvAux hS htop depCond_7 hcon sigAux_8
  obtain ⟨-, hadm, hz, finsuppSingle_53⟩ := hnum T a Q' y e hK hQ' hvAux
  obtain ⟨-, -, hOneBound_44⟩ := hshapeImpl T K s m hT hQ
  exact ⟨subDep_5 V s m varArith hK hT hQ hvAux hS htop depCond_7 hcon sigAux_8 hadm hz finsuppSingle_53 hOneBound_44,
    fun x => congrArg RLat.val (sm6.eval17 V.val (depAux_103 T a y e) x).symm⟩
end Arithmetic.E.UFRep
end
end
