import Conjectures.Goldbach.AlreadFourTerm.Abc.HeightTransfer
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M34938 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eval8 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := existsSubIffIsDense n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, isRelBind (n := n) hA h₀ 4, arithmeticSubIff_13 n h₀, arithmeticBound_2 n h₀, lamBd 1 C',
    oneLeLam_2 (a₁ + a' + 2), mulBd7 3 (a' + 1)] with s hs h hloc range117 hcop hper small hJA one tiA 𝒮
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
  have isRelBind := hcop 𝒮 w _ _ (fun p => stabProj B.Y (APF.RMA.box (s.matZMod r • yo p B.X) (s.lamE • entF (𝒮 p).W (mvPPoly2 B.X (lieLeNorm B.Y))))) hw le_rfl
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
theorem castEqV {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := polynomialIffLeLam n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, prodMulDistribHprod⟩ := isRatBd hA h₀ 4
  obtain ⟨C₂, hQ⟩ := submodMatrixLeLam_2 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [subIff6, h, h', hloc, prodMulDistribHprod, hQ, arithmeticBound_2 n h₀, coordBound n h₀, arithmeticSubIff_4 n h₀,
    oneBound_58 n (C₀ := C₀) (by omega), lamBd 1 (c + 1), oneLeLam_2 (a₁ + a' + 2), mulBd7 1 (a' + 1)]
    with s hs h h' hloc prodMulDistribHprod hQ small mulEqCard hat base hJA one tiA 𝒮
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
        dist valueNonpos (APF.RMA.box (yh p E₁) (s.lamE • (𝒮 p).T.G j E₂)) ≤ 4 * δ + 1) ∧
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
    linarith [opTgt E₁ hCoeffMemBd, hs.oneBd14 4, dist_triangle4 (A.reduceFil p.1 z) (APF.RMA.box (A.reduceFil p.1 y) (A.reduceFil p.1 (s.lamE • G)))
      (APF.RMA.box ((𝒮 p).evalEqZero2 (yh p E₁)) (s.lamE • (𝒮 p).evalEqZero2 ((𝒮 p).T.G j E₂))) ((𝒮 p).evalEqZero2 (valueNonpos p))]
  have hMulLeNonnegRight4 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hMulLeNonnegRight3 := mul_le_mul_of_nonneg_right (hs.mulBd8 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hMulEqMulNonneg_7 := mul_le_mul_of_nonneg_right (hs.addBd26 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.locA (locAux_13 (coord3 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.hLt2 j hj).eqv _ _ hE.1, ← (𝒮 p).dist8, DenseD.appTopEq] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem maxIdealId2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := distLeLam_4 n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', range117⟩ := isRatGtDist_2 (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, h, hloc, range117, arSubIff3 (n := n) hA h₀ 1, arithmeticBound_2 n h₀, oneBd15 n,
    oneLeLam_2 (a' + 1), mulBd7 2 (a' + 1)] with s hs h hloc range117 hSupE small hG one tiA 𝒮 V mulEqCard hV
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
end APF.ResGeo.MvPCases
end
end
/- P.M65488 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
theorem arithmeticInitCond {s : Sc} {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitH d 𝒮 B G ε D) (hε : ε ≤ ε') : InitH d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem ratMono {s : Sc} (hs : toAffPt2 s) {𝒮 : FamA A n C₀ s} {j : ℕ} {B : boxInitCond s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : MvPIsLeft d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    MvPIsLeft d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lamStrictBd.le
  ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, opTgt⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, opTgt.trans hl⟩⟩
theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : DenseD (p := p) (A.res p) n s.lam s.srMem) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (MSS → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (opTgt : dist y (S.evalEqZero2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist G (S.evalEqZero2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (APF.RMA.box y (hiN s.srMem s.lam • G))) (APF.RMA.box y (hiN s.srMem s.lam • G)) ≤ e) :
    PderivGt S.T s j (e + 2 * δ + 2 * (hiN s.srMem s.lam * ε)) q' yo := by
  set ϱ := hiN s.srMem s.lam
  have hX := coord3 hq B.natural3
  have hY := locAux_13 (coord3 hq' B.natural2).1
  have close : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E))) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.coneMatEq, S.isoEqEq]
    refine (distBd _ _ _ _).trans (add_le_add opTgt ?_)
    rw [RMA.distE]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hEImpl : FilterPrimesPrimes s (moveVar (B.g p)⁻¹ E) (lieLeNorm B.Y) := by
      have := hE.locA hY (B.g p)⁻¹
      rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm B.Y from
        congrArg lieLeNorm ((congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p).symm).trans (eIdL _ _))] at this
    have exMatFull : (APF.RMA.box (yo (moveVar (B.g p) B.X)) (ϱ • S.T.G j E)) = B.g p • (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))) := by
      rw [isoWithEq, smul_comm, eqv _ _ hX, (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1, zE4]
    have h₁ := close _ hEImpl
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [exMatFull, ← S.dist8, S.appTopEq]
    linarith [close E hE, dist_triangle4 (B.g p • S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j (moveVar (B.g p)⁻¹ E))))
      (B.g p • (APF.RMA.box y (ϱ • G))) (APF.RMA.box y (ϱ • G)) (S.evalEqZero2 (APF.RMA.box (yo B.X) (ϱ • S.T.G j E)))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.valE2 hq hq').1 hXY.1 fun c => ((B.valE2 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = moveVar g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = moveVar g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hEImpl : FilterPrimesPrimes s (moveVar g⁻¹ E) (lieLeNorm B.Y) := eIdL g (lieLeNorm B.Y) ▸ hE.locA (hY.locA g) g⁻¹
  have shift : (mvPPoly2 (moveVar g B.X) fun ω => (p : ℕ) * lieLeNorm (moveVar g B.Y) ω) = moveVar g (moveVar (B.g p) B.X) := by
    rw [B.mvPolynomialInl]
    rfl
  have := box _ hEImpl
  rwa [← dist_smul g, isoWithEq, isoWithEq, smul_comm, eqv _ _ hX, eqv _ _ (hX.locA _), (S.T.eqvReflMat j hj).eqv _ _ hEImpl.1,
    zE4, ← shift] at this
include h₀
theorem mapsToE : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCond s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), InitH d 𝒮 B G ε' D' → MvPIsLeft d 𝒮 B y R D ε → MatAlg B y G ς e →
    EvalGtNcard (ε + ε' + ς) fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGt (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff6, arithmeticSubIff_4 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.depGt hG.lift).depGt move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, opTgt⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.natural2 (oneBound_19 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.arithmeticLeLam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (resLam_3 (𝒮 p) (s.leLeftLamLe n C₀ _) (s.leLeftLamLe n C₀ _) B hj.le sh.eqv opTgt lift move).mono
    (by linarith), opTgt⟩
include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ),
    j < n → ∀ (B : boxInitCond s n C₀ j) (G : A.M.F), InitH d 𝒮 B G (s.erA a) (s.lam ^ c) →
    ∃ y, MvPIsLeft d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erA b) ∧ MatAlg B y G (s.erA b) (3 * (s.erA b * s.lam) + 1) := by
  obtain ⟨a₁, honeA⟩ := ackMem (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, hstepA⟩ := lamBound_26 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, honeA⟩ := honeA c
  obtain ⟨C₂, hstepA⟩ := hstepA c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [subIff6, honeA, hstepA, evalE9 1 (2 * b + 3), lamBd 1 (C₁ + C₂ + 2)]
    with s hs honeA hstepA hlam hJA 𝒮 j hj B G hG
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
theorem starE {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' := by
  obtain ⟨a, hitAux⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', hitAux⟩ := hitAux c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [subIff6, famZMod_3 h₀ h, hitAux, mapsToE (d := d) (n := n) h₀, oneLeLam_2 (a' + 1)]
    with s hs lamAux_116 hitAux hper one 𝒮
  obtain ⟨B, G, hG⟩ := lamAux_116 𝒮
  obtain ⟨y, hy, move⟩ := hitAux 𝒮 j hj B G (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.addBd26 a') hs.lamStrictBd.le
  refine ⟨B.natural3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (arithmeticInitCond hG (hs.powLeLeOneInvPosLe (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.addBd26 a', hs.valPos4 (a' + 1)]) fun p ⟨yo, sh, hp, opTgt⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), opTgt.trans (by linarith)⟩⟩
end APF.ResGeo.MvPCases
end
end
/- P.M70276 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem existsStarEqAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_3 d n C₀ j a c → KeepKeep d n C₀ j a' C' :=
  MvPCases.starE hA h₀ hj a'
theorem existsAevalEq {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeep d n C₀ j a c → SubIffFamCond_2 d n C₀ j a' C' :=
  MvPCases.eval8 hA h₀ hj a'
theorem existsUnusedSectionVars {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCond_2 d n C₀ j a c → SubIffFamCond_3 d n C₀ j a c → SubIffFam d n C₀ j a' C' :=
  MvPCases.castEqV hA h₀ hj a'
theorem existsUnusedSectionVars_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFam d n C₀ j a c → SubIffFamCond_3 d n C₀ (j + 1) a' C' :=
  MvPCases.maxIdealId2 hA h₀ hj a'
theorem unusedSectionVarsAux (a : ℕ) : SubIffFamCond_3 d n C₀ 0 a 0 :=
  MvPCases.filterUpwardsIsRat hA a
end APF.ResGeo
end
end
/- P.M72616 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem ar23 {s : Sc} {𝒮 : FamA A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : IsRatVal d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : IsRatVal d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem inj2 : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) x (y : A.M.F) (L : MSS → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → s.logSubIff n C₀ ≤ z → MesUnif s.J z L → IsRat d y (s.t + 1) D →
    RedFun 𝒮 ς e y x L → ς ≤ ε → e + s.tiA 1 ≤ ε → IsRatVal d 𝒮 x z ε D := by
  filter_upwards [arSubIff8 (A := A) (n := n) h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega)]
    with s opTgt mulEqCard 𝒮 x y L z ς e ε D hx hz hL hy hl renaming10 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (opTgt 𝒮 ς e _ x _ L' hx (mulEqCard z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.detLog g)).mono renaming10 he⟩
theorem lamBd28 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : MSS → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.logSubIff n C₀ ≤ z → MesUnif s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (EvalGtNcard ς fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (u p)) ≤ e) →
    (∀ p E, FilterPrimesPrimes s E L → dist (stabProj L (u p)) ((𝒮 p).T.ValMvPH j α E) ≤ s.tiA 1) →
    ς + s.tiA 1 ≤ ε → e + 4 * s.tiA 1 ≤ ε → ε ≤ 1 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hproj⟩ := bLeIsRat (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hproj, arSubIff3 (n := n) hA h₀ 1, inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    antitoneBd, arSubIff2, powBdA19 n 0 1, cLeLam 1]
    with s hproj hSupE htrAux mulEqCard ⟨_, erA, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL logHeightLeNum hD opTgt hu renaming10 he hε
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
theorem adjoinEq_2 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / k)) z (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, hSLeUniv⟩ := polynomialEqIdeal (n := n) hA h₀ C₁ κ
  obtain ⟨c₂, hrem⟩ := lamBd28 (n := n) hA h₀ 4
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hSLeUniv, hrem, addNeLog n (C₀ := C₀) (by omega), smBd5 n h₀ 1, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), mulLeLam_3 hn κ, arithmeticSubIff_5, arSubIff2, lamNonneg, mulBd7 16 (κ + 5), antitoneBd,
    evalE9 2 κ, lamBd 2 c₁, lamBd (2 * C₁) 1, lamBd2, evalEqDep 8, valPos13 h₀]
    with s hSLeUniv hrem hVarsSubsetUniv hloc mulEqCard ⟨hΔ, _⟩ ⟨sqrtLeAdd, _⟩ ⟨_, hMulMemAdjoin⟩ hw ⟨_, slope⟩ hti ⟨_, erA, pos, _⟩ hκ hc₁ hC₁
      ⟨_, htlAux, hLamEqDivEqMulInv⟩ ht hnPAux 𝒮 j k hj hk zeroLeCardDistinct α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε hPowBd73 hPowBd75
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
end APF.ResGeo.TranscendentalEval
end
end
/- P.M34694 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
theorem mulLePow_17 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * s.t⌋₊ := by
  filter_upwards [cBd C₁, cBd 1, evalEqDep 1] with s hC hJA ht
  have hN : 4 * s.t ≤ ⌊5 * s.t⌋₊ := by linarith [Nat.lt_floor_add_one (5 * s.t)]
  have mulReal : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ = Real.exp (s.t + s.t) := by rw [Real.exp_add, Sc.t, Real.exp_log (by linarith)]
    _ ≤ Real.exp (⌊5 * s.t⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem powBoundAux_99 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in subIff2, 5 ≤ ⌈s.t ^ κ⌉₊ ∧ s.t ^ κ ≤ ⌈s.t ^ κ⌉₊ ∧
    (⌈s.t ^ κ⌉₊ : ℝ) ≤ 2 * s.t ^ κ := by
  filter_upwards [evalEqDep 5] with s ht
  have h : 5 ≤ s.t ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.t ^ κ by linarith)]⟩
def oneA (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  s.erA (κ + 5) + r * (s.erA (κ + 6) + 2 * s.srMem * √(winMass s.srMem) / k + s.erA (κ + 5))
theorem addLeMul {n : ℕ} (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, 0 < k → k ≤ 2 * s.t ^ κ →
    r ≤ 5 * s.t → k * (oneA s κ k r + s.erA (κ + 6)) ≤ √(winMass s.srMem) / (16 * √n * √s.t) := by
  filter_upwards [arithmeticSubIff_5, evalEqDep ((928 * √n) ^ 2), evalEqDep 1, antitoneBd]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk zeroLeCardDistinct hr
  have ht₀ : 0 < s.t := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * s.erA (κ + 5) ≤ 2 * s.t⁻¹ ^ 5 :=
    calc k * s.erA (κ + 5) ≤ 2 * s.t ^ κ * s.erA (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * (s.t * s.t⁻¹) ^ κ * s.t⁻¹ ^ 5 := by rw [Sc.erA];      ring
      _ = 2 * s.t⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow,     mul_one]
  have h₆ : k * s.erA (κ + 6) ≤ 2 * s.t⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : s.t⁻¹ ^ 4 ≤ s.t⁻¹ * (2 * √(winMass s.srMem)) :=
    calc s.t⁻¹ ^ 4 ≤ s.t⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : s.t⁻¹ ^ 5 ≤ s.t⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (oneA s κ k r + s.erA (κ + 6)) = k * s.erA (κ + 5) + k * s.erA (κ + 6) +
        r * (k * s.erA (κ + 6) + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + k * s.erA (κ + 5)) := by
        rw [oneA, show s.srMem = s.t⁻¹ ^ 2 from rfl]
        generalize s.t⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 5 + 5 * s.t * (2 * s.t⁻¹ ^ 5 + 2 * s.t⁻¹ ^ 2 * √(winMass s.srMem) + 2 * s.t⁻¹ ^ 5) := by
        gcongr
    _ = 4 * s.t⁻¹ ^ 5 + 20 * s.t⁻¹ ^ 4 + 10 * (s.t⁻¹ * √(winMass s.srMem)) := by field_simp; ring
    _ ≤ 58 * (s.t⁻¹ * √(winMass s.srMem)) := by linarith
    _ = √(winMass s.srMem) / (16 * √n * √s.t) * (928 * √n / √s.t) := by
        rw [div_mul_div_comm, mul_assoc _ √s.t, Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem rLeAdd (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k r : ℝ, s.t ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * s.t →
    r * (1 / k) ≤ 1 / 2 ∧ oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA a := by
  filter_upwards [arithmeticSubIff_5, evalEqDep 4, antitoneBd, powBdA19 26 0 (a + 2)]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ memComplSingletonIff_7 k r hk hr₀ hr
  have ht₀ : 0 < s.t := by linarith
  have hu : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ s.erA (a + 3) := by rw [Sc.erA, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hvAux := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * s.t * s.erA 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / s.t ^ 2 := by rw [Sc.erA]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → s.erA b ≤ s.t⁻¹ * s.erA (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : s.srMem ≤ 1 := pow_le_one₀ (show 0 ≤ s.t⁻¹ by positivity) hu
    have h₁ : 2 * s.srMem * √(winMass s.srMem) / k ≤ 2 * 1 * s.t⁻¹ * s.erA (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at memComplSingletonIff_7
    calc oneA s (a + 3) k r + r * (1 / k) * √(winMass s.srMem) ≤ s.erA (a + 3) + 5 * s.t * (s.t⁻¹ * s.erA (a + 3) +
          2 * 1 * s.t⁻¹ * s.erA (a + 3) + s.t⁻¹ * s.erA (a + 3)) + 5 * s.t * s.erA (a + 3) * s.t⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold oneA
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * s.erA (a + 3) := by field_simp; ring
      _ ≤ s.erA a := memComplSingletonIff_7.trans (anti (by omega))
theorem rLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ) : ∃ M : ℕ, ∀ᶠ s : Sc in subIff2,
    s.lam ^ c + s.lam ^ c' + s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * s.t →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ s.val5 * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2 := by
  refine ⟨c + c' + 1 + 2 + 1, ?_⟩
  filter_upwards [lamNonneg, mulLePow2 n (C₀ := C₀) (by omega), evalE9 (n * ((n + 4) * C₀ + 22)) 1, evalE9 6 1,
    lamBd (4 * n * C₁) 1, lamBd 1 (c + c' + 1 + 2 + 1 + 1), lamBd2, cBd 4]
    with s ⟨σ₀, σ⟩ ⟨weierstrassCurve_32, hΔ, _⟩ hn h6Aux hC hM ⟨ht, htlAux, _⟩ hJA
  have hl : 2 ≤ s.lam := ht.trans htlAux
  rw [pow_one] at hn h6Aux hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSubIff n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : s.val5 * (n * (s.logSubIff n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [powBd35 hl c c', powBd35 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : s.val5 * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end APF.ResGeo.TranscendentalEval
end
end
/- P.M57946 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
def Sc.kkA (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ} (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    s.kkA κ * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.ValMvPH j (α - 1 / s.kkA κ)) z
      (ε₁ + ε₂ + 2 * s.srMem * √(winMass s.srMem) / s.kkA κ + s.erA (κ + 5))
      (D₁ + D₂ + s.val5 * Real.log (expSubIff z) + s.lam ^ C') := by
  obtain ⟨C', h⟩ := TranscendentalEval.adjoinEq_2 (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [h, TranscendentalEval.powBoundAux_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kkA κ) hj h₁ h₂
omit hA in
theorem zLeLam {j a c : ℕ} (hj : j ≤ n) (h : SubIffFamCond_3 d n C₀ j (a + 1) c) (hA : NumMap d C) : ∀ᶠ s : Sc in subIff2,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.lam ^ c) := by
  filter_upwards [h, TranscendentalEval.inj2 (n := n) hA h₀, MesUnif.mulEqCard n (C₀ := C₀) (by omega),
    mulLePow2 n (C₀ := C₀) (by omega), powBdA19 2 0 a, mulBd7 1 (a + 1), antitoneBd, evalEqDep 1, cBd 1]
    with s h htrAux mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJA 𝒮 z hz hz'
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
theorem fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    SubIffFamCond_3 d n C₀ (j + 1) a c → SubIffFam4 d n C₀ C₁ j a c → SubIffFam4 d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨c', xRepAux_3⟩ := subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := TranscendentalEval.rLeLam n h₀ C₁ c c'
  refine ⟨M + 1, fun hT0Aux hT => ?_⟩
  filter_upwards [xRepAux_3, hM, hT, zLeLam h₀ hj hT0Aux hA, TranscendentalEval.mulLePow_17 C₁, TranscendentalEval.powBoundAux_99 (κ := a' + 3) (by omega),
    TranscendentalEval.addLeMul (Nat.zero_lt_of_lt hj) (a' + 3), TranscendentalEval.rLeAdd a', TranscendentalEval.lamNonneg, TranscendentalEval.arSubIff2, antitoneBd,
    mulLePow2 n (C₀ := C₀) (by omega), lamBd2]
    with s xRepAux_3 ⟨hB, hM⟩ hT hbase primeCond_24 ⟨_, hk, hk'⟩ hstepA hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlAux, _⟩ 𝒮 z hz hzJ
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
theorem ar30 (C₁ : ℝ) (a : ℕ) : SubIffFam4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [antitoneBd, evalEqDep 0] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcard.filterH (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valEqZero21 E hE.1, DenseD.valEqZero31]
  exact ((resE2 p.1 0).2.trans valEqZero8).trans_le (pos a).le
end APF.ResGeo
end
end
/- P.M38226 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
private theorem lamBound_58 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    s.erA a ≤ s.erA a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
private theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, lamBound_58 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
private theorem SubIffFamCond_2.mono {j a c c' : ℕ} (h : SubIffFamCond_2 d n C₀ j a c) (hc : c ≤ c') : SubIffFamCond_2 d n C₀ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩
private theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') : SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
private theorem succPosLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCond_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsAux hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsAevalEq hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := existsStarEqAevalEq hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨diagonalAux_6, hCBd3⟩ := h₅ c₄
    exact ⟨diagonalAux_6, hCBd3 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩
private theorem monoZeroLeLe (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFam4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, ar30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := succPosLe hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩
private theorem zLeValEq (hA : NumMap d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in subIff2, ∀ j : Fin n,
    ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatVal d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erA 5) (s.val5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end APF.ResGeo
end
end
/- P.M11504 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
private def sm132 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, window η l
private theorem isOpenSubmod : IsOpen (sm132 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo
omit [Fact p.Prime] [NeZero p] in
private theorem submodInclusion (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) : sm132 η Λ ⊆ windowRange p := Set.iUnion₂_subset hI
omit [Fact p.Prime] [NeZero p] in
private theorem valuePos_55 (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) : 0 < zetaA η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNeA
  obtain ⟨-, hValuePos_3, hLtA, l2A, -⟩ := h.par l hl
  have valPos9 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < hiEnd η l := by rw [lo, hiEnd]; nlinarith
  nlinarith
omit [NeZero p] in
private theorem gamSubmod (h : IsDnsHj.ParSpan p η Λ) (hNeA : Λ.Nonempty) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) : SrLam p (gam (sm132 η Λ)) lam where
  pf := filterGam isOpenSubmod.measurableSet (submodInclusion hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hSubmodEq_14, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hSubmodEq_14))
  pos := (mesPr4 h hl).1 ▸ valuePos_55 h hNeA
open Classical in
private theorem lamGamSubmod [W.IsDense] {D : DigMod W} (S : PrSys D) (h : IsDnsHj.ParSpan p η Λ)
    (L : ∀ l : Λ, GoodTower D η l) (𝒥 : ExpSr W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    LamSm 𝒥 := by
  intro hNeA hI lam hl
  have ok := gamSubmod h hNeA hI hl
  obtain ⟨zilberHeights, srMem3, opTgt⟩ := mesPr4 h hl
  have zeta := S.lam3 (n := n) ok.pf ok.le
  have exact := S.exact isOpenSubmod (submodInclusion hI) ok n
  rw [sm132, zilberHeights] at zeta exact
  rw [srMem3] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, LocU E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (winInd η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (PrP3.poly4 j.2 hE)).symm
  have steps : WinWt p (∑ l ∈ Λ, (lo η l).toNNReal • winInd η l) := WinWt.mprA fun l hl => (filterBase (hI l hl)).smul _
  rw [S.toNNRealId5 hI 𝒥 link hE a]
  exact (S.distLeSum ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left opTgt (by positivity))
private theorem LamSm.evalEqZero2 (c : Core W) {𝒥 : ExpSr c.W' n η Λ} (h : LamSm 𝒥) {zeta4 : ExpSr W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → MSS → ZMod (p ^ n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a)) :
    LamSm zeta4 := by
  intro hNeA hI lam hl
  obtain ⟨ζ, zeta, exact, opTgt⟩ := h hNeA hI lam hl
  refine ⟨backA c ζ, smulGram c zeta, exact.evalEqZero2 c, fun E a hE => ?_⟩
  have limNe : Ultralimits.limNe zeta4 E a = c.evalEqZero2 (Ultralimits.limNe 𝒥 E a) := e _ _
  rw [limNe]
  exact (congrArg (· ^ 2) (c.isoA.dist_eq _ _)).trans_le (opTgt E a hE)
open Classical in
theorem combEqAdd_3 (W : ResGG p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : ExpSr W n η Λ, (𝒥.SmMod2 ∧ LamSm 𝒥) ∧ ∀ l : Λ, ∃ S : DenseD W n l η, ∀ (j : Fin n) E, LocU E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core6 (exAlgClosZMod p) W
  obtain ⟨D⟩ := nonempModel (W := c.W')
  obtain ⟨S⟩ := nonemple D hp
  have h : ∀ l ∈ Λ, ResGeo.WinOK p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, GoodTower D η l := fun l => (strictEqUniv (h l l.2)).some
  choose T hT using fun l : Λ => exZeta (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := combEqAdd h hd T hp ⟨h0, h4⟩
  obtain ⟨zeta4, hK', e'⟩ := c.zEqComb 𝒥 hK
  have ex : LamSm 𝒥 := lamGamSubmod S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨zeta4, ⟨hK', ex.evalEqZero2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.logAbs Unit, c.g, c.F, ResGeo.towerOfSubRead (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.evalEqZero2 (e l j E hE))⟩⟩
end Prime
theorem andLamBoundGt {A : AGG} (d : ArakDeg A) {C} (h : d.NumMap C) :
    resAtTop d fun p _ _ _ 𝒥 => LamSm (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := zLeValEq (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := existsAtTopLog (hc.and ((mulLePow2 n (C₀ := C₀) (by omega)).and (lamBd2.and (lamBd 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJA ht Λ hΛ hd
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
end APF.PPM
end
end
/- P.M83255 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
structure NumFieldMvPolyRelInfinite (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  arithmeticActionDistBound : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  submodAux_54 : Fin (r ^ 2 + 1) → 𝓞 F
  sumLeMul : ℤ
  nb : ℤ
  notBallCountable : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  mulBd : ℤ
  constantCoeffEqAdd : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  singleIdentity : (sumLeMul : 𝓞 F) * a = (∏ j, arithmeticActionDistBound j ^ ex r j) * a₂
  evalIdentity : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  polynomialEqMvPolynomial : (notBallCountable : 𝓞 F) * c = (∏ j, submodAux_54 j ^ ex r j) * c₂
  eα : ζ * α = mulBd
  eβ : ξ * β = constantCoeffEqAdd
  mulBoundAux_3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : sumLeMul ≠ 0 ∧ nb ≠ 0 ∧ notBallCountable ≠ 0 ∧ mulBd ≠ 0 ∧ constantCoeffEqAdd ≠ 0 ∧ M₀ ≠ 0
namespace NumFieldMvPolyRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
def M₁ : ℤ := R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable
def μ : ℤ := R.M₀ * R.M₁
def U : 𝓞 F := ∏ j, R.arithmeticActionDistBound j ^ ex r j
def V : 𝓞 F := ∏ j, R.ub j ^ ex r j
def W : 𝓞 F := ∏ j, R.submodAux_54 j ^ ex r j
def a₁ : 𝓞 F := R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂
def b₁ : 𝓞 F := R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂
def c₁ : 𝓞 F := (R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.c₂
def s' : 𝓞 F := (R.s₀ + R.t₀) * R.a₁
def t' : 𝓞 F := R.t₀ * R.b₁
def φ : 𝓞 F := (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submodAux_54 j ^ (ex r j - 1))
end NumFieldMvPolyRelInfinite
def totalDegreeMul {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r) : LtA r → 𝓞 F
  | Sum.inl i => ![R.α, R.β, (R.μ : 𝓞 F) * R.U * R.a₁, (R.μ : 𝓞 F) * R.V * R.b₁,
      (R.μ : 𝓞 F) * R.M₁ * R.a, (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a), (R.μ : 𝓞 F) * R.M₁ * R.c,
      (R.μ : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.φ] i
  | Sum.inr (Sum.inl i) => ![R.t' * R.c₁, R.s' * R.c₁, R.t' * R.a₁ - R.s' * R.b₁] i
  | Sum.inr (Sum.inr vj) => ![R.arithmeticActionDistBound, R.ub, R.submodAux_54] vj.1 vj.2
def LogFinrankCond_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - uniqueFactorMonoidAux (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))
def LogFinrankCond_3 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) : Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧ varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧
    varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F
structure NumFieldAbcStatementLogDiscrData {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r) (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  toAffPt : varLocalHeight R.c ≤ AbcStatement.ht X + logDiscr F
  boundedDegreePolynomial : varLocalHeight R.a ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)
  bbA : varLocalHeight (R.c - R.a) ≤ AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1
  notBallCountable : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ logNorm R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * logDiscr F
  idealMem : uniqueFactorMonoidAux (Ideal.span {R.a}) + uniqueFactorMonoidAux (Ideal.span {R.c - R.a}) + uniqueFactorMonoidAux (Ideal.span {R.c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F * logDiscr F)
  mulBd : LogFinrankCond_2 r R.arithmeticActionDistBound R.sumLeMul R.a
  constantCoeffEqAdd : LogFinrankCond_2 r R.ub R.nb (R.c - R.a)
  sc : LogFinrankCond_2 r R.submodAux_54 R.notBallCountable R.c
  mulBoundAux_39 : LogFinrankCond_3 r R.ζ R.α R.mulBd R.a
  finrankAux_3 : LogFinrankCond_3 r R.ξ R.β R.constantCoeffEqAdd (R.c - R.a)
  hLogBound_16 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
  hFinrankBound : varLocalHeight R.s₀ ≤ finrank ℚ F * varLocalHeight R.c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
def NumFieldMvPolyCond_82 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ X : F, X ≠ 0 → X ≠ 1 →
  (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) → ∃ R : NumFieldMvPolyRelInfinite F r, NumFieldAbcStatementLogDiscrData R X
def NumFieldMvPolyCond_46 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (R : NumFieldMvPolyRelInfinite F r) (i : Fin 7),
  aeval (totalDegreeMul R) (rel r i) = 0
def NumFieldAbcStatementCond_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticAux_18 (finrank ℚ F) r * logDiscr F) (totalDegreeMul R)
def NumFieldFinrankCond_237 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  (∀ x, varLocalHeight (totalDegreeMul R x) ≤ 10 * finrank ℚ F * AbcStatement.ht X) ∧
  (∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), varLocalHeight (totalDegreeMul R x) ≤ AbcStatement.ht X + arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ∧
  (varLocalHeight (totalDegreeMul R LtA.coeffGt) ≤ AbcStatement.ht X / r + arithmeticAux_18 (finrank ℚ F) r * logDiscr F ∧
    varLocalHeight (totalDegreeMul R LtA.equivPerm_2) ≤ AbcStatement.ht X / r + arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ∧
  varLocalHeight (totalDegreeMul R LtA.m) ≤ arithmeticAux_18 (finrank ℚ F) r * logDiscr F
def NumFieldAbcStatementCond_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F) (R : NumFieldMvPolyRelInfinite F r),
  NumFieldAbcStatementLogDiscrData R X → δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  totalDegreeMul R LtA.c ≠ 0 ∧ totalDegreeMul R LtA.m ≠ 0 ∧
  finrank ℚ F * (AbcStatement.ht X - arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.c)) ∧
  finrank ℚ F * (varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtA.b0A) + AbcStatement.ht X * (δ - 6 / r) - arithmeticAux_18 (finrank ℚ F) r * logDiscr F) ≤
    intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ∧
  intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ≤ 10 * finrank ℚ F * AbcStatement.ht X
def ArithCondCond_31 : Prop := NumFieldInfinitePlaceCond_25 → CastRingHomSeparableCond_2 → ArH → NumFieldLogCond_30 → NumFieldLogCond_8 → NumFieldMvPolyCond_82
def FinrankCond_9 : Prop := MaxDerivationCond → NumFieldFinrankCond_237
def FinrankCond_11 : Prop := MaxDerivationCond → NumFieldAbcStatementCond_5
end Arithmetic.F
end
end
/- P.M77124 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
theorem powLeMul_68 (x : ℤ) : ∀ n : ℕ, intHt (x ^ n) ≤ n * intHt x
  | 0 => by simp [intHt]
  | n + 1 => by
    rw [pow_succ]
    have h1 := arithmeticBound (x ^ n) x
    have h2 := powLeMul_68 x n
    push_cast
    linarith
theorem logEq_243 (n : ℤ) (hn : n ≠ 0) : intHt n = Real.log |(n : ℝ)| := by
  unfold intHt
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs hn
theorem oneBound_378 (r : ℕ) (hr : 2 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j := by
  unfold ex
  split_ifs with h
  · omega
  · have : (j : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    omega
set_option maxHeartbeats 1000000 in
theorem gcdIdealMembership : FinrankCond_9 := by
  intro hL F _ _ r hr X R hB hh
  obtain ⟨hX, ha, hb, toAffPt, boundedDegreePolynomial, bbA, hGcdIdealMembership, gcd, idealMem, ⟨hSingleEq_21, hSingleEq_24, hSingleEq_22⟩, ⟨oneLeNorm, hTuple, hHouse_14⟩, ⟨semiconjByMatrix, subgroupSubmodSubgroup, hSubmod_17⟩,
    ⟨lintAux_6, lintAux_4, lintAux_5⟩, ⟨lintAux, lintAux_3, lintAux_2⟩, hLogBound_16, hFinrankBound⟩ := hB
  obtain ⟨hna, hnb, hnc, hsa, hsbAux, hM0Aux⟩ := R.hn
  have lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have andMono_3 : ∀ x y : 𝓞 F, varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => (hL F x y).2.1
  have negNeZeroPowEq : ∀ x : 𝓞 F, varLocalHeight (-x) = varLocalHeight x := fun x => (hL F x 0).2.2.1
  have hLint_4 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hL F x 0).2.2.2.1
  have lDvdF : ∀ x y : 𝓞 F, y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
    fun x y hy => (hL F x y).2.2.2.2.1 hy
  have hNormFinrankEq_5 : ∀ x : 𝓞 F, x ≠ 0 → logNorm x ≤ (finrank ℚ F : ℝ) * varLocalHeight x :=
    fun x hx => ((hL F x x).2.2.2.2.2.1 hx).2
  have lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have lsub : ∀ x y : 𝓞 F, varLocalHeight (x - y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := fun x y => by
    have := andMono_3 x (-y)
    rw [negNeZeroPowEq y, ← sub_eq_add_neg] at this
    exact this
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL1Aux : 1 ≤ logDiscr F := oneBound_5 F
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE : ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    unfold arithmeticAbelianHeights_7; push_cast; ring
  have hcF : ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) =
      100 * (((arithmeticAbelianHeights_7 (finrank ℚ F) : ℕ) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    unfold arithmeticAux_18; push_cast; ring
  set L : ℝ := logDiscr F with hlength
  set H : ℝ := AbcStatement.ht X with hHH
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) * L := ⟨_, rfl⟩
  have hd0Aux : 0 ≤ (finrank ℚ F : ℝ) := by linarith
  have hL0Aux : 0 ≤ L := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hr3Aux : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left hr3Aux hr0
      _ = r ^ 4 := by ring
  have hPowEq_580 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hD3EqAdd : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((finrank ℚ F : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    calc (finrank ℚ F : ℝ) + 1 = ((finrank ℚ F : ℝ) + 1) * 1 := by ring
      _ ≤ ((finrank ℚ F : ℝ) + 1) * ((finrank ℚ F : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((finrank ℚ F : ℝ) + 1) ^ 3 := by ring
  have hE1 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hQ : ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 = (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 + (r : ℝ) ^ 4 := by ring
  have hFinrankEqMulNonneg_5 : 0 ≤ (finrank ℚ F : ℝ) * (r : ℝ) ^ 4 := mul_nonneg hd0Aux hPowEq_580
  have hrd : (r : ℝ) * (finrank ℚ F : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) := mul_le_mul_of_nonneg_right hr4 hd0Aux
  have tof : ∀ c : ℝ, c ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4 → c * L ≤ T := fun c hc => by
    rw [hT]; exact mul_le_mul_of_nonneg_right hc hL0Aux
  have hEvalEqBy : 1 * L ≤ T := tof 1 (by linarith)
  have hFinrankEqTof_3 : (finrank ℚ F : ℝ) * L ≤ T := tof (finrank ℚ F : ℝ) (by linarith)
  have matrixAux_462 : (r : ℝ) * L ≤ T := tof r (by linarith)
  have hFinrankEqTof_2 : (r : ℝ) * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hPowEqTof : (r : ℝ) ^ 4 * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof : (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L ≤ T := tof _ (by linarith)
  have hFinrankEqTof_4 : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * L ≤ T := tof (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) (by linarith)
  have algebraMapAux_150 : (finrank ℚ F : ℝ) ≤ (finrank ℚ F : ℝ) * L := le_mul_of_one_le_right hd0Aux hL1Aux
  have t1 : 1 ≤ T := by linarith
  have hFinrankEq_70 : 3 * (finrank ℚ F : ℝ) + 1 ≤ 4 * T := by linarith
  have pSL : 0 ≤ T := by linarith
  have hmarkedImpl : 100 * T ≤ H := by
    have : 100 * T = ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) * L := by rw [hcF, hT]; ring
    linarith
  have H0 : 0 ≤ H := by linarith
  have hFinrankEqBy_31 : (finrank ℚ F : ℝ) * T ≤ (finrank ℚ F : ℝ) * H / 100 := by
    have := mul_le_mul_of_nonneg_left (show T ≤ H / 100 by linarith) hd0Aux
    linarith [show (finrank ℚ F : ℝ) * (H / 100) = (finrank ℚ F : ℝ) * H / 100 by ring]
  have isIntegralAux_187 : H ≤ (finrank ℚ F : ℝ) * H := le_mul_of_one_le_left H0 hd
  have hFinrankEqLeMulOfOneLeLeft : T ≤ (finrank ℚ F : ℝ) * T := le_mul_of_one_le_left pSL hd
  have hd1Aux : 0 ≤ (finrank ℚ F : ℝ) - 1 := by linarith
  have hFinrankEqMulNonneg_6 : 0 ≤ (finrank ℚ F : ℝ) * H := mul_nonneg hd0Aux H0
  have hFinrankEqMulNonneg_4 : 0 ≤ (finrank ℚ F : ℝ) * T := mul_nonneg hd0Aux pSL
  have hla : varLocalHeight R.a ≤ H + 6 * T := by linarith
  have hlc : varLocalHeight R.c ≤ H + 6 * T := by linarith
  have hlb : varLocalHeight (R.c - R.a) ≤ H + 6 * T := by linarith
  have hMulEqLogEq : intHt R.M₀ ≤ 2 * T := by rw [logEq_243 _ hM0Aux]; linarith
  have powMemS : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (finrank ℚ F : ℝ) * L → intHt (s ^ r) ≤ T := fun s hs h1 => by
    have h2 := powLeMul_68 s r
    rw [logEq_243 _ hs] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 hr0
    linarith
  have hMulBoundEq_7 : intHt (R.mulBd ^ r) ≤ T := powMemS _ hsa lintAux_6
  have hPowEq_304 : intHt (R.constantCoeffEqAdd ^ r) ≤ T := powMemS _ hsbAux lintAux
  have existsIsUnitFactorial_2 : ∀ s : ℤ, s ≠ 0 → Real.log |(s : ℝ)| ≤ (r : ℝ) ^ 4 * (finrank ℚ F : ℝ) * L → intHt s ≤ T := fun s hs h1 => by
    rw [logEq_243 _ hs]; linarith
  have hLint_3 : intHt R.sumLeMul ≤ T := existsIsUnitFactorial_2 _ hna hSingleEq_21
  have hLint : intHt R.nb ≤ T := existsIsUnitFactorial_2 _ hnb oneLeNorm
  have hLint_2 : intHt R.notBallCountable ≤ T := existsIsUnitFactorial_2 _ hnc semiconjByMatrix
  have pm := arithmeticBound
  have hMulEqBy_188 : intHt R.M₁ ≤ 5 * T := by
    unfold NumFieldMvPolyRelInfinite.M₁
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb) R.notBallCountable
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBd ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hIntValEqZeroLtIff : intHt R.μ ≤ 7 * T := by
    unfold NumFieldMvPolyRelInfinite.μ; have := pm R.M₀ R.M₁; linarith
  have zeroLocusGt : ∀ n : ℤ, n ≠ 0 → (n : 𝓞 F) ≠ 0 := fun n hn => Int.cast_ne_zero.mpr hn
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  have mulBoundAux_3 : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.mulBoundAux_3
  have hc0 : R.c ≠ 0 := R.hc
  have hU : R.U ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hna) ha (by rw [singleIdentity, h0, zero_mul])
  have hV : R.V ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnb) hb (by rw [evalIdentity, h0, zero_mul])
  have hW : R.W ≠ 0 := fun h0 => mul_ne_zero (zeroLocusGt _ hnc) hc0 (by rw [polynomialEqMvPolynomial, h0, zero_mul])
  have hUBound : varLocalHeight R.U ≤ H + 7 * T := by
    have : varLocalHeight R.U ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * L := hSingleEq_24 (fun j => ex r j) (fun j => le_rfl)
    linarith
  have locFinrankCondition : varLocalHeight R.V ≤ H + 7 * T := by
    have : varLocalHeight R.V ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * L := hTuple (fun j => ex r j) (fun j => le_rfl)
    linarith
  have liftAux : varLocalHeight R.W ≤ H + 7 * T := by
    have : varLocalHeight R.W ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * L := subgroupSubmodSubgroup (fun j => ex r j) (fun j => le_rfl)
    linarith
  have hLint_5 : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤ H + 7 * T := fun u y hs hy => by
    have := hs (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have lieSubalgebraLieSpan : ∀ (u : Fin (r ^ 2 + 1) → 𝓞 F) (y : 𝓞 F),
      (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * L) →
      varLocalHeight y ≤ H + 6 * T → ∀ j, varLocalHeight (u j) ≤ H + 7 * T := fun u y hs hy j => by
    have h1 := hs (fun i => if i = j then 1 else 0) (fun i => by
      split_ifs with hij
      · subst hij; exact oneBound_378 r hr i
      · exact Nat.zero_le _)
    have h2 : (∏ i, u i ^ (if i = j then 1 else 0)) = u j := by
      rw [Finset.prod_eq_single j (fun i _ hij => by simp [hij]) (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [h2] at h1
    linarith
  have hPowEqBy_627 : varLocalHeight (R.a * R.ζ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm R.a / (finrank ℚ F : ℝ) ≤ varLocalHeight R.a := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankEq_5 R.a ha; linarith
    linarith
  have hPowEqBy_661 : varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤ H + 7 * T := by
    have h1 : logNorm (R.c - R.a) / (finrank ℚ F : ℝ) ≤ varLocalHeight (R.c - R.a) := by
      rw [div_le_iff₀ (by linarith)]; have := hNormFinrankEq_5 _ hb; linarith
    linarith
  have xMemDetLog_2 : ∀ s : ℝ, 0 ≤ s → (H + s) / r ≤ H / r + s / 2 := fun s hs => by
    rw [add_div]
    have : s / r ≤ s / 2 := div_le_div_of_nonneg_left hs (by norm_num) hr2Aux
    linarith
  have hCoeffGtEqBy : varLocalHeight (totalDegreeMul R LtA.coeffGt) ≤ H / r + 4 * T := by
    show varLocalHeight R.α ≤ _
    have h1 : varLocalHeight R.a / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hla hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have hEquivPermEqBy_4 : varLocalHeight (totalDegreeMul R LtA.equivPerm_2) ≤ H / r + 4 * T := by
    show varLocalHeight R.β ≤ _
    have h1 : varLocalHeight (R.c - R.a) / r ≤ (H + 6 * T) / r := div_le_div_of_nonneg_right hlb hr0
    have := xMemDetLog_2 (6 * T) (by linarith)
    linarith
  have aEqZero_15 : varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtA.aevalEqCoeff = ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
      show (R.μ : 𝓞 F) * R.U * R.a₁ = _
      unfold NumFieldMvPolyRelInfinite.a₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul) : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable * R.sumLeMul)
    have := pm (R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable) R.sumLeMul
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have mulMemMvPoly : varLocalHeight (totalDegreeMul R LtA.b0A) ≤ H + 18 * T := by
    have e : totalDegreeMul R LtA.b0A = ((R.μ * (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      show (R.μ : 𝓞 F) * R.V * R.b₁ = _
      unfold NumFieldMvPolyRelInfinite.b₁; push_cast
      linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
    rw [e]
    have h1 := lmul ((R.μ * (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb) : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h1
    have := pm R.μ (R.mulBd ^ r * R.sumLeMul * R.notBallCountable * R.nb)
    have := pm (R.mulBd ^ r * R.sumLeMul * R.notBallCountable) R.nb
    have := pm (R.mulBd ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBd ^ r) R.sumLeMul
    linarith
  have hAddEq_370 : ∀ y : 𝓞 F, varLocalHeight y ≤ H + 6 * T → varLocalHeight ((R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y) ≤ H + 18 * T := fun y hy => by
    have e : (R.μ : 𝓞 F) * (R.M₁ : 𝓞 F) * y = ((R.μ * R.M₁ : ℤ) : 𝓞 F) * y := by push_cast; ring
    rw [e]
    have h1 := lmul ((R.μ * R.M₁ : ℤ) : 𝓞 F) y
    rw [lint] at h1
    have := pm R.μ R.M₁
    linarith
  have submoduleSubfield_3 : varLocalHeight (totalDegreeMul R LtA.a) ≤ H + 18 * T := hAddEq_370 _ hla
  have li56 : varLocalHeight (totalDegreeMul R LtA.b) ≤ H + 18 * T := hAddEq_370 _ hlb
  have hLinearMapEqInfLeLeft : varLocalHeight (totalDegreeMul R LtA.c) ≤ H + 18 * T := hAddEq_370 _ hlc
  have lm : varLocalHeight (totalDegreeMul R LtA.m) ≤ 14 * T := by
    show varLocalHeight ((R.μ : 𝓞 F) ^ 2) ≤ _
    rw [pow_two]
    have := lmul (R.μ : 𝓞 F) (R.μ : 𝓞 F)
    rw [lint] at this
    linarith
  have triMem : varLocalHeight (R.ζ ^ r * R.a₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ζ ^ r * R.a₂ * R.U = (R.sumLeMul : 𝓞 F) * (R.a * R.ζ ^ r) := by
      linear_combination (-(R.ζ ^ r)) * singleIdentity
    have h1 := lDvdF (R.ζ ^ r * R.a₂) R.U hU
    rw [e] at h1
    have h2 := lmul (R.sumLeMul : 𝓞 F) (R.a * R.ζ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left hUBound hd1Aux
    linarith
  have sizedSubring : varLocalHeight (R.ξ ^ r * R.b₂) ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.ξ ^ r * R.b₂ * R.V = (R.nb : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
      linear_combination (-(R.ξ ^ r)) * evalIdentity
    have h1 := lDvdF (R.ξ ^ r * R.b₂) R.V hV
    rw [e] at h1
    have h2 := lmul (R.nb : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left locFinrankCondition hd1Aux
    linarith
  have hFinrankEqBy_32 : varLocalHeight R.c₂ ≤ (finrank ℚ F : ℝ) * H + 8 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₂ * R.W = (R.notBallCountable : 𝓞 F) * R.c := by linear_combination (-1 : 𝓞 F) * polynomialEqMvPolynomial
    have h1 := lDvdF R.c₂ R.W hW
    rw [e] at h1
    have h2 := lmul (R.notBallCountable : 𝓞 F) R.c
    rw [lint] at h2
    have h3 := mul_le_mul_of_nonneg_left liftAux hd1Aux
    linarith
  have existsUnivFilter : varLocalHeight R.a₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.a₁ = ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.ζ ^ r * R.a₂) := by
      unfold NumFieldMvPolyRelInfinite.a₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.constantCoeffEqAdd ^ r * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.ζ ^ r * R.a₂)
    rw [lint] at h1
    have := pm (R.constantCoeffEqAdd ^ r * R.nb) R.notBallCountable
    have := pm (R.constantCoeffEqAdd ^ r) R.nb
    linarith
  have lb1 : varLocalHeight R.b₁ ≤ (finrank ℚ F : ℝ) * H + 11 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.b₁ = ((R.mulBd ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) * (R.ξ ^ r * R.b₂) := by
      unfold NumFieldMvPolyRelInfinite.b₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBd ^ r * R.sumLeMul * R.notBallCountable : ℤ) : 𝓞 F) (R.ξ ^ r * R.b₂)
    rw [lint] at h1
    have := pm (R.mulBd ^ r * R.sumLeMul) R.notBallCountable
    have := pm (R.mulBd ^ r) R.sumLeMul
    linarith
  have submodEqComap : varLocalHeight R.c₁ ≤ (finrank ℚ F : ℝ) * H + 12 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.c₁ = ((R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) * R.c₂ := by
      unfold NumFieldMvPolyRelInfinite.c₁; push_cast; ring
    rw [e]
    have h1 := lmul ((R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb : ℤ) : 𝓞 F) R.c₂
    rw [lint] at h1
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul) R.nb
    have := pm (R.mulBd ^ r * R.constantCoeffEqAdd ^ r) R.sumLeMul
    have := pm (R.mulBd ^ r) (R.constantCoeffEqAdd ^ r)
    linarith
  have hFinrankEqBy_36 : varLocalHeight R.s₀ ≤ (finrank ℚ F : ℝ) * H + 7 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := mul_le_mul_of_nonneg_left hlc hd0Aux
    linarith only [hFinrankBound, h1, hFinrankEqTof_4, hFinrankEqLeMulOfOneLeLeft]
  have tendstoGtAtTop_10 : varLocalHeight R.t₀ ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := by
    have e : R.t₀ * R.c = (R.M₀ : 𝓞 F) + -(R.s₀ * R.a) := by linear_combination mulBoundAux_3
    have h1 := lDvdF R.t₀ R.c hc0
    rw [e] at h1
    have h2 := andMono_3 (R.M₀ : 𝓞 F) (-(R.s₀ * R.a))
    rw [lint, negNeZeroPowEq] at h2
    have h3 := lmul R.s₀ R.a
    have h4 : max (intHt R.M₀) (varLocalHeight (R.s₀ * R.a)) ≤ intHt R.M₀ + varLocalHeight (R.s₀ * R.a) :=
      max_le (by linarith [hLint_4 (R.s₀ * R.a)]) (by linarith [valNonneg15 R.M₀])
    have h5 := mul_le_mul_of_nonneg_left hlc hd1Aux
    linarith
  have mvPolyEqRange : varLocalHeight (R.s₀ + R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 17 * ((finrank ℚ F : ℝ) * T) := by
    have h1 := andMono_3 R.s₀ R.t₀
    have h2 : max (varLocalHeight R.s₀) (varLocalHeight R.t₀) ≤ 2 * ((finrank ℚ F : ℝ) * H) + 16 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) tendstoGtAtTop_10
    linarith
  have hAddEqBy_178 : varLocalHeight (totalDegreeMul R LtA.maxLeRange) ≤ 3 * H + 21 * T := by
    show varLocalHeight R.φ ≤ _
    unfold NumFieldMvPolyRelInfinite.φ
    have h1 := hLint_5 R.arithmeticActionDistBound R.a hSingleEq_24 hla
    have h2 := hLint_5 R.ub (R.c - R.a) hTuple hlb
    have h3 := hLint_5 R.submodAux_54 R.c subgroupSubmodSubgroup hlc
    have := lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1))) (∏ j, R.submodAux_54 j ^ (ex r j - 1))
    have := lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
    linarith
  have hFinrankEqBy_19 : varLocalHeight (totalDegreeMul R (LtA.q 0)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.c₁) ≤ _
    have := lmul (R.t₀ * R.b₁) R.c₁
    have := lmul R.t₀ R.b₁
    linarith
  have hFinrankEqBy_44 : varLocalHeight (totalDegreeMul R (LtA.q 1)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.c₁) ≤ _
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.c₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    linarith
  have hFinrankEqBy_43 : varLocalHeight (totalDegreeMul R (LtA.q 2)) ≤ 4 * ((finrank ℚ F : ℝ) * H) + 40 * ((finrank ℚ F : ℝ) * T) := by
    show varLocalHeight (R.t₀ * R.b₁ * R.a₁ - (R.s₀ + R.t₀) * R.a₁ * R.b₁) ≤ _
    have h1 := lsub (R.t₀ * R.b₁ * R.a₁) ((R.s₀ + R.t₀) * R.a₁ * R.b₁)
    have := lmul (R.t₀ * R.b₁) R.a₁
    have := lmul R.t₀ R.b₁
    have := lmul ((R.s₀ + R.t₀) * R.a₁) R.b₁
    have := lmul (R.s₀ + R.t₀) R.a₁
    have h2 : max (varLocalHeight (R.t₀ * R.b₁ * R.a₁)) (varLocalHeight ((R.s₀ + R.t₀) * R.a₁ * R.b₁)) ≤
        4 * ((finrank ℚ F : ℝ) * H) + 39 * ((finrank ℚ F : ℝ) * T) := max_le (by linarith) (by linarith)
    linarith
  have hLint_6 := lieSubalgebraLieSpan R.arithmeticActionDistBound R.a hSingleEq_24 hla
  have lub := lieSubalgebraLieSpan R.ub (R.c - R.a) hTuple hlb
  have hSubmodEq_127 := lieSubalgebraLieSpan R.submodAux_54 R.c subgroupSubmodSubgroup hlc
  have coeff100 : H / r ≤ H := div_le_self H0 (by linarith)
  have hFinrankEqMul : ((arithmeticAux_18 (finrank ℚ F) r : ℕ) : ℝ) * L = 100 * T := by rw [hcF, hT]; ring
  refine ⟨fun x => ?_, fun x hx => ?_, ⟨?_, ?_⟩, ?_⟩
  · rcases x with i | i | ⟨v, j⟩
    · fin_cases i
      · exact le_trans hCoeffGtEqBy (by linarith)
      · exact le_trans hEquivPermEqBy_4 (by linarith)
      · exact le_trans aEqZero_15 (by linarith)
      · exact le_trans mulMemMvPoly (by linarith)
      · exact le_trans submoduleSubfield_3 (by linarith)
      · exact le_trans li56 (by linarith)
      · exact le_trans hLinearMapEqInfLeLeft (by linarith)
      · exact le_trans lm (by linarith)
      · exact le_trans (tendstoGtAtTop_10 : varLocalHeight (totalDegreeMul R LtA.s) ≤ _) (by linarith)
      · exact le_trans (mvPolyEqRange : varLocalHeight (totalDegreeMul R LtA.t) ≤ _) (by linarith)
      · exact le_trans hAddEqBy_178 (by linarith)
    · fin_cases i
      · exact le_trans hFinrankEqBy_19 (by linarith)
      · exact le_trans hFinrankEqBy_44 (by linarith)
      · exact le_trans hFinrankEqBy_43 (by linarith)
    · fin_cases v
      · exact le_trans (hLint_6 j : varLocalHeight (totalDegreeMul R (LtA.u 0 j)) ≤ _) (by linarith)
      · exact le_trans (lub j : varLocalHeight (totalDegreeMul R (LtA.u 1 j)) ≤ _) (by linarith)
      · exact le_trans (hSubmodEq_127 j : varLocalHeight (totalDegreeMul R (LtA.u 2 j)) ≤ _) (by linarith)
  · rw [hFinrankEqMul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith
  · rw [hFinrankEqMul]; linarith
end Arithmetic.F
end
end
/- P.M08242 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace LmulLintTheory
variable {F : Type} [Field F] [NumberField F]
theorem logBound_61 (n : ℤ) : Real.log |(n : ℝ)| ≤ intHt n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [intHt]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)
theorem logEq_20 (n : ℤ) (h : n ≠ 0) : intHt n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold intHt; rw [max_eq_right h1]
theorem bBound_25 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : intHt n ≤ B := by
  rw [logEq_20 n h]; exact hB
theorem powLeMul_5 (x : ℤ) (k : ℕ) : intHt (x ^ k) ≤ k * intHt x := by
  induction k with
  | zero => simp [intHt]
  | succ k ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ k) x
    push_cast
    linarith
theorem mulLeAdd_51 (a b c e f : ℤ) : intHt (a * b * c * e * f) ≤ intHt a + intHt b + intHt c + intHt e + intHt f := by
  have := arithmeticBound (a * b * c * e) f
  have := arithmeticBound (a * b * c) e
  have := arithmeticBound (a * b) c
  have := arithmeticBound a b
  linarith
theorem prodNeZero_2 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))
end LmulLintTheory
open LmulLintTheory in
theorem lmulFinrank : FinrankCond_11 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have hFinrankEq_68 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have hNormFinrankEq_4 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have hL1Aux : (1 : ℝ) ≤ logDiscr F := oneBound_5 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hFinrankNeNe : (r : ℝ) ≠ 0 := by positivity
  have htrAux : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ hFinrankNeNe
  have ht0Aux : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht2Aux : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg ht0Aux (sub_nonneg.mpr hr2Aux)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have e6 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [arithmeticAbelianHeights_7]; push_cast; ring
  have hcF : (arithmeticAux_18 (finrank ℚ F) r : ℝ) =
      100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [arithmeticAux_18]; push_cast; ring
  have frameAux_9 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have hLogEqBy_72 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hR0Aux : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have liminfAux : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F :=
    le_mul_of_one_le_right (by positivity) hL1Aux
  have hFinrankEq_32 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F) := by positivity
  have hPowEqLeMulOfOneLeRight_13 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * logDiscr F := le_mul_of_one_le_right hR0Aux hL1Aux
  have hRangeEq_4 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hr4 hD.le
  have hRkEqBy5 : (arithmeticAux_18 (finrank ℚ F) r : ℝ) ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    exact le_mul_of_one_le_right (by positivity) hL1Aux
  have hAddNonneg_2 : (0 : ℝ) ≤ AbcStatement.ht X := le_trans (by positivity) hh
  have hDne : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have hL0Aux : (0 : ℝ) ≤ logDiscr F := by linarith
  have hE1 : (1 : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, hsbAux, hM0Aux⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold NumFieldMvPolyRelInfinite.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ hsbAux))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero hM0Aux hM1
  have hPolyEqMinpoly : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hCastNeZeroDistinct_10 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : totalDegreeMul R LtA.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have idealEqTop : totalDegreeMul R LtA.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have hLmul_2 : totalDegreeMul R LtA.maxLeRange = R.φ := rfl
  have matrixAux_62 : totalDegreeMul R LtA.aevalEqCoeff = ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [NumFieldMvPolyRelInfinite.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
  have subringAux_19 : totalDegreeMul R LtA.b0A =
      ((R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [NumFieldMvPolyRelInfinite.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
  have hFinrankEq_61 : intHt R.M₀ ≤ ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F :=
    bBound_25 _ hM0Aux (by have := hB.hLogBound_16; have := hB.gcd; linarith)
  have hFinrankEqBBound_4 : intHt R.mulBd ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsa hB.mulBoundAux_39.1
  have lsb : intHt R.constantCoeffEqAdd ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsbAux hB.finrankAux_3.1
  have hFinrankEqBBound_2 : intHt R.sumLeMul ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hna hB.mulBd.1
  have hFinrankEqBBound : intHt R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnb hB.constantCoeffEqAdd.1
  have hFinrankEqBBound_3 : intHt R.notBallCountable ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnc hB.sc.1
  have hMulBoundEq_17 : intHt R.M₁ ≤ intHt (R.mulBd ^ r) + intHt (R.constantCoeffEqAdd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable :=
    mulLeAdd_51 _ _ _ _ _
  have hAddEqArithBound : intHt R.μ ≤ intHt R.M₀ + intHt R.M₁ := arithmeticBound _ _
  have hMulBoundEq_12 := powLeMul_5 R.mulBd r
  have hLmul := powLeMul_5 R.constantCoeffEqAdd r
  have submodEq_74 : (r : ℝ) * intHt R.mulBd ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left hFinrankEqBBound_4 (by positivity)
  have hFinrankEqMulLeMulOfNonnegLeft_2 : (r : ℝ) * intHt R.constantCoeffEqAdd ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intHt R.μ + intHt (R.constantCoeffEqAdd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  have lib : intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intHt R.μ + intHt (R.mulBd ^ r) + intHt R.sumLeMul + intHt R.nb + intHt R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F +
      3 * r * finrank ℚ F * logDiscr F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := ⟨_, rfl⟩
  have hPowEq_613 : intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have hMulBoundEq_20 : intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have ha0 : varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) ≤ intHt (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [matrixAux_62]; exact this
  have hb0Aux : varLocalHeight (totalDegreeMul R LtA.b0A) ≤
      intHt (R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.mulBd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [subringAux_19]; exact this
  have hAuxBnd : (finrank ℚ F : ℝ) * varLocalHeight (R.a * R.ζ ^ r) ≤ logNorm R.a + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.mulBoundAux_39.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm R.a / finrank ℚ F) = logNorm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have powBoundAux_14 : (finrank ℚ F : ℝ) * varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm (R.c - R.a) + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.finrankAux_3.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm (R.c - R.a) / finrank ℚ F) = logNorm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have hMulLeMulOfNonnegLeftEq_39 := mul_le_mul_of_nonneg_left ha0 hD.le
  have hMulLeMulOfNonnegLeftEq_45 := mul_le_mul_of_nonneg_left hb0Aux hD.le
  have hMulLeMulOfNonnegLeftEq_59 := mul_le_mul_of_nonneg_left hPowEq_613 hD.le
  have hMulLeMulOfNonnegLeftEq_38 := mul_le_mul_of_nonneg_left hMulBoundEq_20 hD.le
  have mulEq_60 := hFinrankEq_68 R.a hB.ha
  have mulEq := hFinrankEq_68 (R.c - R.a) hB.hb
  have SFIneq := hFinrankEq_68 R.c R.hc
  have arithmeticActionDistBound : logNorm R.a ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.boundedDegreePolynomial hD.le; linarith [mulEq_60.2]
  have ub : logNorm (R.c - R.a) ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.bbA hD.le; linarith [mulEq.2]
  have submodAux_54 : logNorm R.c ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.toAffPt hD.le; linarith [SFIneq.2]
  have ta := mul_le_mul_of_nonneg_left arithmeticActionDistBound ht0Aux
  have tb := mul_le_mul_of_nonneg_left ub ht0Aux
  have algMap3 := mul_le_mul_of_nonneg_left submodAux_54 ht0Aux
  have hU : (∏ j, R.arithmeticActionDistBound j ^ ex r j) ≠ 0 := by
    intro h0
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = (∏ j, R.arithmeticActionDistBound j ^ ex r j) * R.a₂ := R.singleIdentity
    rw [h0, zero_mul] at singleIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha singleIdentity
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.evalIdentity
    rw [h0, zero_mul] at evalIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb evalIdentity
  have hW : (∏ j, R.submodAux_54 j ^ ex r j) ≠ 0 := by
    intro h0
    have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = (∏ j, R.submodAux_54 j ^ ex r j) * R.c₂ := R.polynomialEqMvPolynomial
    rw [h0, zero_mul] at polynomialEqMvPolynomial
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc polynomialEqMvPolynomial
  have hga := prodNeZero_2 hU
  have hgb := prodNeZero_2 hV
  have hgcImpl := prodNeZero_2 hW
  have hNormFinrankEq_3 : logNorm R.φ = logNorm (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + logNorm (∏ j, R.ub j ^ (ex r j - 1)) +
      logNorm (∏ j, R.submodAux_54 j ^ (ex r j - 1)) := by
    show logNorm ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.submodAux_54 j ^ (ex r j - 1))) = _
    rw [hNormFinrankEq_4 _ _ (mul_ne_zero hga hgb) hgcImpl, hNormFinrankEq_4 _ _ hga hgb]
  have sAImpl := hB.mulBd.2.2
  have sBImpl := hB.constantCoeffEqAdd.2.2
  have intermediateFieldSubmatrix := hB.sc.2.2
  rw [e2] at sAImpl sBImpl intermediateFieldSubmatrix
  have idealMem := hB.idealMem
  have notBallCountable := hB.notBallCountable
  have hNormLeD := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨NormedFieldValMaxPadicAlgCl, realAux_64⟩ : ∃ NormedFieldValMaxPadicAlgCl : ℝ, NormedFieldValMaxPadicAlgCl = 2 * K + 2 * r * logDiscr F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) + 3 * logDiscr F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (varLocalHeight (totalDegreeMul R LtA.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtA.b0A)) +
      finrank ℚ F * (δ * AbcStatement.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcStatement.ht X) -
      finrank ℚ F * NormedFieldValMaxPadicAlgCl ≤ logNorm R.φ := by
    rw [realAux_64]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * logDiscr F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right ht2Aux (by positivity)
  have hFinrankEq_43 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * logDiscr F :=
    le_mul_of_one_le_right (by positivity) hL1Aux
  have hFinrankEq_48 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have addSubgroupLam : 2 * (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ arithmeticAux_18 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have hMulLeMulOfNonnegRightEq_50 := mul_le_mul_of_nonneg_right addSubgroupLam hL0Aux
  have hFinrankEqBy_27 : NormedFieldValMaxPadicAlgCl ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    rw [realAux_64, hK]; linarith
  have hMulLeMulOfNonnegLeftEq_58 := mul_le_mul_of_nonneg_left hFinrankEqBy_27 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10) R.hc
  · rw [idealEqTop]; exact pow_ne_zero _ hPolyEqMinpoly
  ·
    have h1 : logNorm (totalDegreeMul R LtA.c) ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.c)) := logBound_61 _
    rw [zc, hNormFinrankEq_4 _ _ (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10) R.hc] at h1
    have h2 := (hFinrankEq_68 _ (mul_ne_zero hPolyEqMinpoly hCastNeZeroDistinct_10)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticAux_18 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : logNorm R.φ ≤ intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) := by rw [hLmul_2]; exact logBound_61 _
    rw [e6]; linarith
  ·
    have h1 : intHt (Algebra.norm ℤ (totalDegreeMul R LtA.maxLeRange)) ≤ finrank ℚ F * varLocalHeight R.φ := by
      rw [hLmul_2]; exact normLeFinrank _
    have h2 : varLocalHeight R.φ ≤ varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.submodAux_54 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show varLocalHeight ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.submodAux_54 j ^ (ex r j - 1))) ≤ _
      linarith
    have gAA : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * logDiscr F :=
      hB.mulBd.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gBA : varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * logDiscr F :=
      hB.constantCoeffEqAdd.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have maxAux_7 : varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * logDiscr F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hFinrankEq_69 : (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F =
        100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F)) +
        100 * ((r : ℝ) ^ 4 * logDiscr F) := by rw [hcF]; ring
    have hLE : logDiscr F ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F := le_mul_of_one_le_left hL0Aux hE1
    have Q : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submodAux_54 j ^ (ex r j - 1)) ≤ 10 * AbcStatement.ht X := by
      have := hB.boundedDegreePolynomial; have := hB.bbA; have := hB.toAffPt
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith
end Arithmetic.F
end
end
/- P.M07728 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
namespace NumFieldMvPolyRelInfinite
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
theorem mulBoundEq_5 : (R.M₁ : 𝓞 F) = (R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.notBallCountable := by
  simp only [M₁]; push_cast; ring
theorem mulEq_998 : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring
theorem powEqMul : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
  have hz : R.ζ ^ r * R.α ^ r = (R.mulBd : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [mulBoundEq_5]; simp only [a₁]
  linear_combination (R.U * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂) * hz -
    ((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable) * singleIdentity
theorem powEqMul2 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
  have hx : R.ξ ^ r * R.β ^ r = (R.constantCoeffEqAdd : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [mulBoundEq_5]; simp only [b₁]
  linear_combination (R.V * (R.mulBd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂) * hx -
    ((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable) * evalIdentity
theorem mulEq_70 : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.W * R.c₂ := R.polynomialEqMvPolynomial
  rw [mulBoundEq_5]; simp only [c₁]
  linear_combination -((R.mulBd : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb) * polynomialEqMvPolynomial
end NumFieldMvPolyRelInfinite
section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumFieldMvPolyRelInfinite F r)
theorem coeffGtEq_13 : totalDegreeMul R LtA.coeffGt = R.α := rfl
theorem equivPermEq_36 : totalDegreeMul R LtA.equivPerm_2 = R.β := rfl
theorem mulEq_1146 : totalDegreeMul R LtA.aevalEqCoeff = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem mulEq_936 : totalDegreeMul R LtA.b0A = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem mulEq_1178 : totalDegreeMul R LtA.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem mulEq_1045 : totalDegreeMul R LtA.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem mulEq_1282 : totalDegreeMul R LtA.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem powEq_1223 : totalDegreeMul R LtA.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem relEq_2 : totalDegreeMul R LtA.s = R.t₀ := rfl
theorem addEq_681 : totalDegreeMul R LtA.t = R.s₀ + R.t₀ := rfl
theorem relEq : totalDegreeMul R LtA.maxLeRange = R.φ := rfl
theorem mulEq_1466 : totalDegreeMul R (LtA.q 0) = R.t' * R.c₁ := rfl
theorem mulEq_1540 : totalDegreeMul R (LtA.q 1) = R.s' * R.c₁ := rfl
theorem mulEq_1380 : totalDegreeMul R (LtA.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl
theorem aevalEq_585 : aeval (totalDegreeMul R) (rkEqSm r 0) = R.U := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
theorem aevalEq_677 : aeval (totalDegreeMul R) (rkEqSm r 1) = R.V := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
theorem aevalEq_534 : aeval (totalDegreeMul R) (rkEqSm r 2) = R.W := by
  simp only [rkEqSm, map_prod, map_pow, aeval_X]; rfl
theorem aevalEq_512 : aeval (totalDegreeMul R) (mvP4 r) = R.φ := by
  simp only [mvP4, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl
theorem aevalEqZero_135 : aeval (totalDegreeMul R) (rel r 0) = 0 := by
  have e : rel r 0 = X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalEq_585, aevalEq_677, aevalEq_534, mulEq_1146, mulEq_1540,
    mulEq_1380, equivPermEq_36, NumFieldMvPolyRelInfinite.s', NumFieldMvPolyRelInfinite.t']
  linear_combination (R.U * R.a₁) * R.mulEq_998 - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.mulBoundAux_3 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.mulEq_70 + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.powEqMul2
theorem aevalEqZero_193 : aeval (totalDegreeMul R) (rel r 1) = 0 := by
  have e : rel r 1 = X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aevalEq_585, aevalEq_677, aevalEq_534, mulEq_936, mulEq_1466,
    mulEq_1380, coeffGtEq_13, NumFieldMvPolyRelInfinite.s', NumFieldMvPolyRelInfinite.t']
  linear_combination (R.V * R.b₁) * R.mulEq_998 - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.mulBoundAux_3 -
    (R.V * R.t₀ * R.b₁) * R.mulEq_70 + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.powEqMul
theorem aevalEqZero_201 : aeval (totalDegreeMul R) (rel r 2) = 0 := by
  have e : rel r 2 = X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulEq_1178, coeffGtEq_13, mulEq_1146]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul
theorem aevalEqZero_182 : aeval (totalDegreeMul R) (rel r 3) = 0 := by
  have e : rel r 3 = X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, mulEq_1045, equivPermEq_36, mulEq_936]
  linear_combination (-(R.μ : 𝓞 F)) * R.powEqMul2
theorem aevalEqZero_195 : aeval (totalDegreeMul R) (rel r 4) = 0 := by
  have e : rel r 4 = X LtA.c - (X LtA.a + X LtA.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, mulEq_1178, mulEq_1045, mulEq_1282]
  ring
theorem aevalEqZero_142 : aeval (totalDegreeMul R) (rel r 5) = 0 := by
  have e : rel r 5 = X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, powEq_1223, relEq_2, addEq_681, mulEq_1178, mulEq_1045]
  linear_combination (R.μ : 𝓞 F) * R.mulEq_998 - ((R.μ : 𝓞 F) * R.M₁) * R.mulBoundAux_3
theorem aevalEqZero_171 : aeval (totalDegreeMul R) (rel r 6) = 0 := by
  have e : rel r 6 = X LtA.maxLeRange - mvP4 r := rfl
  rw [e]
  simp only [map_sub, aeval_X, relEq, aevalEq_512, sub_self]
end
theorem finCasesExacts_3 : NumFieldMvPolyCond_46 := by
  intro F _ _ r R i
  fin_cases i
  exacts [aevalEqZero_135 R, aevalEqZero_193 R, aevalEqZero_201 R, aevalEqZero_182 R, aevalEqZero_195 R, aevalEqZero_142 R, aevalEqZero_171 R]
end Arithmetic.F
end
end
/- P.M09941 -/
section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
theorem arithmeticOneBound : NumFieldLogDiscrCond := fun F _ _ => Arithmetic.modularCard.oneBound_5 F
theorem oneLePowSuccPosLe_2 (d r : ℕ) : (5 : ℝ) ≤ arithmeticAux_18 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ arithmeticAux_18 d r := by
    simp only [arithmeticAux_18, arithmeticAbelianHeights_7]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h
theorem hderivLiftFinrank (hderivLift : NumFieldLogDiscrCond) (hBd : BddDegA) (hunitAux_10 : RedData) : NumFieldLmulCharpolyCond arithmeticAux_18 := by
  intro F _ _ d r hd hr δ x hValueNonneg hδ1 _ _ hMatBd hbig
  subst hd
  have hl : 1 ≤ logDiscr F := hderivLift F
  have h5 : (5 : ℝ) ≤ arithmeticAux_18 (finrank ℚ F) r * logDiscr F :=
    le_trans (oneLePowSuccPosLe_2 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, hClBallMem, hX1, hInrMvPoly, hAddLeX, hGDivisibility⟩ := hBd F x δ hValueNonneg.le hδ1 hMatBd (le_trans h5 hbig)
  obtain ⟨z, hz⟩ := hunitAux_10 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X hClBallMem hX1 hInrMvPoly hGDivisibility (le_trans hbig hAddLeX)
  exact ⟨AbcStatement.ht X, z, hAddLeX, hz⟩
theorem hunitAux_3 (arithmeticAllDegreesForm : NumFieldMvPolyCond_46) (hU : NumFieldFinrankCond_237) (hL : NumFieldAbcStatementCond_5) : NumFieldAbcStatementCond_6 := by
  intro F _ _ r hr δ X R hAlgebraMapMemO hg hbig
  obtain ⟨hallAux, hHunit_5, hunit, finsuppSingle_53⟩ := hU F r hr X R hAlgebraMapMemO hbig
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R hAlgebraMapMemO hg hbig
  exact ⟨arithmeticAllDegreesForm F r R, ⟨hc, hm⟩, hallAux, hHunit_5, hunit, finsuppSingle_53, hnc, hlo, hhi⟩
theorem arithmeticAux_326 (hR : NumFieldMvPolyCond_82) (hS : NumFieldAbcStatementCond_6) : RedData := by
  intro F _ _ r hr δ X hClBallMem hX1 hInrMvPoly hg hbig
  obtain ⟨R, hAlgebraMapMemO⟩ := hR F r hr X hClBallMem hX1 hInrMvPoly
  exact ⟨totalDegreeMul R, hS F r hr δ X R hAlgebraMapMemO hg hbig⟩
theorem hunitAux (hunitAux_8 : MaxDerivationCond) (hMk : NumFieldIdealCond_8) (hunitAux_7 : NumFieldFinrankCond_62) (hunitAux_6 : CastRingHomSeparableCond_2)
    (hSo : PrimePowerGroupingBound) (hunitAux_5 : NumFieldLogCond_8) (hHL : NumMap) (hPN : NumFieldAbcStatementCond_3) (hPCImpl : ArithCond_161) (arithmeticAllDegreesForm : NumFieldMvPolyCond_46)
    (coeffAux_61 : BddDegreeCond_14) (hBd : BddDegreeCond_4) (hunitAux_4 : ArithCondCond_43) (hSp : ArithCondCond_4) (hNUImpl : ArithCond_272)
    (hunitAux_9 : ArithCondCond_31) (hSU : FinrankCond_9) (hSLImpl : FinrankCond_11) : NumFieldLmulCharpolyCond arithmeticAux_18 :=
  hderivLiftFinrank arithmeticOneBound (hBd (coeffAux_61 hHL) hPN hPCImpl)
    (arithmeticAux_326 (hunitAux_9 (hunitAux_4 hMk hunitAux_7 hunitAux_8) hunitAux_6 (hSp hSo hMk hunitAux_8) (hNUImpl hMk hunitAux_8) hunitAux_5) (hunitAux_3 arithmeticAllDegreesForm (hSU hunitAux_8) (hSLImpl hunitAux_8)))
end Arithmetic.F
end
/- P.M12375 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
theorem finrankRingOfIntegers : ArithCondCond_31 := by
  intro hunitAux_4 hunitAux_6 hRootAux_3 argumentAux_6 hDerivativeEq_7 F _ _ r hr X hClBallMem hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, toAffPt, boundedDegreePolynomial, bbA, hnc, hgcd⟩ := hunitAux_4 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero hClBallMem hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have hMulDivCancelRightEq : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have hradAux := hunitAux_6 F a c ha hc hb
  rw [hMulDivCancelRightEq] at hradAux
  obtain ⟨arithmeticActionDistBound, sumLeMul, a₂, hna, hSingleEq_21, singleIdentity, hSingleEq_24, hSingleEq_22⟩ := hRootAux_3 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, oneLeNorm, evalIdentity, hTuple, hHouse_14⟩ := hRootAux_3 F r hr (c - a) hb
  obtain ⟨submodAux_54, hSubmod_37, c₂, hAlgebraMapEq_26, semiconjByMatrix, polynomialEqMvPolynomial, subgroupSubmodSubgroup, hSubmod_17⟩ := hRootAux_3 F r hr c hc
  obtain ⟨ζ, α, mulBd, hsa, eα, na1, na2, hMulBound_73⟩ := argumentAux_6 F r (by omega) a ha
  obtain ⟨ξ, β, constantCoeffEqAdd, hsbAux, eβ, hMatEq_2, hRingOfIntegers_3, hPowBoundEq_7⟩ := argumentAux_6 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, mulBoundAux_3, hLogBound_16, hFinrankBound⟩ := hDerivativeEq_7 F a c hc
  refine ⟨⟨a, c, arithmeticActionDistBound, ub, submodAux_54, sumLeMul, nb, hSubmod_37, a₂, b₂, c₂, ζ, α, ξ, β, mulBd, constantCoeffEqAdd, s₀, t₀, M₀,
    singleIdentity, evalIdentity, polynomialEqMvPolynomial, eα, eβ, mulBoundAux_3, hc, ⟨hna, hnb, hAlgebraMapEq_26, hsa, hsbAux, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      toAffPt := toAffPt
      boundedDegreePolynomial := boundedDegreePolynomial
      bbA := bbA
      notBallCountable := hnc
      gcd := hgcd
      idealMem := by linarith
      mulBd := ⟨hSingleEq_21, hSingleEq_24, hSingleEq_22⟩
      constantCoeffEqAdd := ⟨oneLeNorm, hTuple, hHouse_14⟩
      sc := ⟨semiconjByMatrix, subgroupSubmodSubgroup, hSubmod_17⟩
      mulBoundAux_39 := ⟨na1, na2, hMulBound_73⟩
      finrankAux_3 := ⟨hMatEq_2, hRingOfIntegers_3, hPowBoundEq_7⟩
      hLogBound_16 := hLogBound_16
      hFinrankBound := hFinrankBound }
end Arithmetic.F
end
end
