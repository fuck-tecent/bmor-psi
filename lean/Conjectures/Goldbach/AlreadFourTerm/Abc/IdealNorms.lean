import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits4
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M14570 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
omit [NeZero q] [NeZero q'] in
theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MSS → ZMod m} (h₀ : FilterPrimesPrimes s E₀ (lieLeNorm B.Y)) :
    ∃ E : MSS → ZMod m, FilterPrimesPrimes s E (lieLeNorm B.Y) ∧ Indep B.X (pairV B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  classical
  have locA4 : Loc B.Y := ⟨_, dependsCoord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProb]⟩
  obtain ⟨E, U, hd, hE, -, opTgt, evenFm⟩ := disjointBd (V := sm2 m (lieLeNorm B.Y))
    (locA4.rootConjecture fun _ _ e => by simp only [sm2, lieLeNorm, e]) h₀.1 unit B.I
  have hAdjoinEq : DetBy E (pairV B.Y (smSz U)) := fun _ _ e => evenFm _ _ <| by
    simp only [pairV, sm2, lieLeNorm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, opTgt.trans h₀.2⟩, ?_, fun v => locEqZ hAdjoinEq (funext fun ω => Prod.ext
    (congrFun (B.mvPolynomialInl_2 v) ω) (congrFun (Renaming.zId2 (B.suppAlg v) hd (dependsSz U)) ω))⟩
  refine (indepA (Z' := pairV B.Y (smSz U)) (I' := insert (coordIdx q' B.natural2) U) (dependsCoord _ _)
    (fun ω ω' h => Prod.ext (dependsCoord _ _ fun n hn => h n ?_) (dependsSz U fun n hn => h n ?_)) ?_).mono
    smInjSm (zAux smInj hAdjoinEq)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩
theorem addBd5 {A B C : MSS → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProb A ≤ eventProb B + eventProb C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)
omit [NeZero m] in
theorem zModLeSubmod_5 {X : MSS → ZMod q} {Y : MSS → ZMod q'} {E : MSS → ZMod m} (hX : LocU X) (hi : Indep X Y) (v : ℕ) :
    eventProb (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm Y) ω) + v * q' / q := by
  have wrap := smLePow (V := fun ω => v * lieLeNorm Y ω) (m := v * q') hX
    (hi.mono smInjSm fun _ _ e => by simp only [lieLeNorm, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lieLeNorm, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (addBd5 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, sm2, lieLeNorm, Int.cast_natCast, cast])
end FilterPrimesPrimes
theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), MatPosBits.hat, addLePow_8 n h₀, cBd 2] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 2, logBound_50 n C₀, lamBound_16, cLeLam 8, cBd 2] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith
theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 17, lamBound_16, lamBd2, evalEqDep (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂),
      T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
theorem lamBound_24 : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 19, lamBd4 2 1 17, lamBound_16, lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)
theorem differentialEqEval {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n : ℕ} {lam η : ℝ} (S : DenseD sm29 n lam η)
    (L : SubHom S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → MixRen) {w : S.W.M.F} (hw : StepH w R) {subringAux_19 : sm29.M.F} (hz : StepStep subringAux_19 ϑ (r * ϑ))
    {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) ≤
        √(err σ) + dist subringAux_19 (S.evalEqZero2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership sm29.M sm29.mass
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have cellA : ∀ i, StepStep (g i • subringAux_19) ϑ (r * ϑ) := fun i => (stepH3 (g i)).2 hz
  have range : ∀ i, StepH (g i • w) R := fun i => (stepH3 (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepH (S.evalEqZero2 (g i • w)) (r * ϑ) := fun i => StepH.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ fun i => (cellA i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := distLeErr sm29.mass L' hValuePos_4 hν hπ cellA h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have evalBd : dist ξ₁ ξ₂ ≤ dist subringAux_19 (S.evalEqZero2 w) := (h₁.evalBd h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.appTopEq, dist_smul]
  have compare : dist (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₂) ≤ 9 * √r * ϑ :=
    appStepCond S.W.mass sm29.mass S.φ S.logAbs L L' hValuePos_4 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₁)
    (L'.evalEq_14 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.distBound_40 0 ξ₁ ξ₂]
end APF.ResGeo.InjNat
end
end
/- P.M52607 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA InjNat
private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂)) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, lamBound_16, powLeMul_2, lamBd2, evalE9 2 2, cLeLam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y →
    dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) y)
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + s.erA a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [arithmeticSubIff_11, subIffAlgClosure h₀, stepCondNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀, lamBound_24,
    logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBd2, evalE9 2 2] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith
theorem arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧
      sm7 S.T j (δ + s.erA a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [submodMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgClosure h₀, lamBound_24, lamBound_16, powLeMul_2, lamPos_2, lamBd2, evalEqDep n]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH (APF.RMA.box (yo B.X) y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • (APF.RMA.box (yo B.X) y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • (APF.RMA.box (yo B.X) y)) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) y) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) (S.evalEqZero2 (APF.RMA.box (yo B.X) y)), he E hE,
      (cellA r hr').2]
end APF.ResGeo
end
end
/- P.M78171 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
theorem spanLeCard {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa only [boxEqTop, radius] using distBd x y 0 0
theorem arSubIff2 : ∀ᶠ s : Sc in subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem arithmeticSubIff_5 : ∀ᶠ s : Sc in subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [arSubIff2, evalEqDep 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith
theorem lamNonneg : ∀ᶠ s : Sc in subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
    (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ s.lam := by
  filter_upwards [arSubIff2, evalEqDep 1, cLeLam 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.srMem s.lam := by linarith [h.mulBd2]
  have h₄ : 0 ≤ winMass s.srMem := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBd2, h.small]
    _ = s.lam := by ring
section ValMvPH
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstsAux W n lam η)
theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ winMass η) {E} (hE : LocU E) : radius (T.G j E) ≤ √(n * winMass η) :=
  Real.le_sqrt_of_sq_le ((T.hPowEqMul j hj E hE).1.trans_le (by gcongr))
end ValMvPH
end APF.ResGeo.TranscendentalEval
end
end
/- P.M21861 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hSLeZ)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left hSLeZ hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n j k : ℕ} {lam η α : ℝ} (S : DenseD sm29 n lam η)
theorem distBd21 (hk : k ≤ p) (D : BinFm.Data sm29.M k) (hg : ∀ v, D.g v = matZ _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.saMvP (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.rHBd (Q, (1 : ℤ))) (S.evalEqZero2 (hZImpl p (exMvIdeal k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero2 (x v)) := by
  have hc := injGtOnePt (AlgebraicClosure (ZMod p)) p hk
  have e : D.rHBd (Q, (1 : ℤ)) = hZImpl p (exMvIdeal k) D.z Q := by
    rw [rangeBdOnePtEq p hc sm29.mass D (fun v => (hg v).trans (onePt8 _ v)), ← D.stepVarEq hQ, Int.cast_one]
  rw [e, DenseD.evalEqZero2, ← appA p hc]
  exact distBd19 p hc _ _ Q
theorem toNNRealLePow_3 {W : ResGG p} (T : TowerConstsAux W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ winMass η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : LocU E) (hEImpl : LocU E') :
    radius (lab T j α E E') ≤ 2 * lo η lam * √(n * winMass η) := by
  rw [lab, val3, toNNRealSubm2, Real.coe_toNNReal _ hl]
  have := (spanLeCard _ _).trans (add_le_add (mulBd12 T hj hα hw hE) (lamBound_19 T hj.le hw hEImpl))
  nlinarith
theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (dependsOnAux_13 : 0 ≤ Z) (hZImpl : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have inl57 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith
variable (hw : AMAlg η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : MSS → ZMod (p ^ n)} (hE : LocU (pairV E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE
theorem labLam {W : ResGG p} (T : TowerConstsAux W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (exMvIdeal k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • hZImpl p (exMvIdeal k) x Q)
      (APF.RMA.box (T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (T.ValMvPH j (1 / k) E₂)) ≤ η * √(2 * winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.toNNRealDist j hj k (exMvIdeal k) Q α E₁ E₂ (by omega) (injGtOnePt _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expBd4, hw.small]
include hl
theorem distLeAdd_9 {h : sm29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero2 (hZImpl p (exMvIdeal k) (fun v => lab S.T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • h) (S.evalEqZero2 (APF.RMA.box (S.T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (S.T.ValMvPH j (1 / k) E₂))) ≤
      e + 2 * η * √(winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.mulBd2]
  have h₁ := (labLam hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist8, S.isoEqEq] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [RMA.distE, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * winMass η) ≤ 2 * √(winMass η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * winMass η) / k ≤ η * (2 * √(winMass η)) / k := by gcongr
      _ = _ := by ring
theorem sumLeLam {W : ResGG p} (T : TowerConstsAux W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(winMass η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - radius (lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂)| ≤ β)
    (hb : |b - radius (hZImpl p (exMvIdeal k) (fun v => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * winMass η) := by
  set x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.mulBd2]
  have hw0 : 0 ≤ winMass η := by linarith [hw.hLe_7, hw.pos]
  have dependsOnAux_13 : 0 ≤ ∑ v, radius (x v) := Finset.sum_nonneg fun v _ => valNN _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => radius (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZImpl : ∑ v, radius (x v) ≤ k * radius (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (labLam hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, radius (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (mulLePow_44 (m := k * lo η lam * ((1 + η) * lo η lam * √(winMass η) ^ 2)) (valNN _)
    (sumBd9 p (injGtOnePt _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ dependsOnAux_13 hZImpl 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := hLeAdd (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (winMass η)) hη ((abs_nonneg _).trans hb) hβ dependsOnAux_13 (hZImpl.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact toNNRealLePow_3 T hj ⟨by linarith, hα'⟩ hw0 hlo (shiftMod hE _) (indepIff.1 hE).2.1
end APF.ResGeo.TranscendentalEval
end
end
/- P.M74735 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem logBd40 (hA : NumMap d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [cLeLam (8 * C), cLeLam 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBd79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ log7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold log7
    positivity
  calc (k + 1) * log7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀
theorem logLeSubm2 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [powBd30 h₀, cBd (2 * C₁ + 2), lamBd 1 2, lamBd2] with s hn hC h2 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ k Q hQ hk diffExp
  have hl : 0 < s.lam := by linarith
  have hJA : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcard (s.tiA 2) fun p : sm12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcard.coeffBd (by omega) ?_
    have hvAux : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Aux : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiA 2 * s.J ^ 9 := by
      rw [Sc.tiA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJA (by norm_num)
    have h₃ : 0 ≤ s.tiA 2 := by unfold Sc.tiA; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiA 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcard.mulGt4 one).mono ?_ fun _ h => h
  calc k * s.tiA 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiA; gcongr
    _ = s.tiA 1 := by unfold Sc.tiA; field_simp
include hA
theorem dLeLam : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b)) ≤
        lo s.srMem s.lam * (dist (A.reduceFil p.1 y₁) a + dist (A.reduceFil p.1 y₂) b) + 3 := by
  obtain ⟨C', prodMulDistribHprod⟩ := isRatBd hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [prodMulDistribHprod, arSubIff2, evalE9 8 1, lamBd2] with s prodMulDistribHprod hw h8Aux ⟨ht, htlAux, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBd73 hPowBd75
  rw [pow_one] at prodMulDistribHprod h8Aux
  have hlo : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have e : (toNNRealSubm2 s.srMem s.lam : ℝ) = lo s.srMem s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBd73 hPowBd75
  obtain ⟨z, fin, cellA, hD, opTgt, mean⟩ := (hw₀.smul hA (toNNRealSubm2 s.srMem s.lam)).inlBd hA one_pos
    (Nat.le_ceil (toNNRealSubm2 s.srMem s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, suppMonomialIff.1 cellA, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.srMem s.lam * s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBd3 p.1 _ _).trans opTgt
    rw [AGG.resE] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBd _ _ a b))
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • A.reduceFil p.1 w) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem sumLeDist (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcard (2 * s.tiA 1) fun p => ∀ x, dist (A.reduceFil p.1 ((dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) x Q)) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (x v)) + 1 := by
  filter_upwards [sumLeD hA h₀ 5, logLeSubm2 h₀ C₁, antitoneBd, lamBd2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlAux, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR diffExp hD
  have hl : 2 ≤ s.lam := ht.trans htlAux
  have dEqAdd : ((dExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dExtIff z R hf hz).sumR = k * R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dAux (M := (A.res p.1).M) (injGtOnePt _ p.1 hkp) (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off : D.saMvP ((Q : ℤ), (1 : ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBd21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dExtIff z R hf hz).H : ℝ) * (dExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end APF.ResGeo.TranscendentalEval
end
end
/- P.M25581 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)
def SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev boxInitCond (s : Sc) (n C₀ j : ℕ) := Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j))
structure InitH {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjoint I G ∧ coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) B.natural3 ∉ I
structure MvPIsLeft {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (stabProj B.X y) ≤ s.tiA 2
  shadow : EvalGtNcard ε fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧ StepH (yo B.X) R ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam
def MatAlg {s : Sc} {j : ℕ} (B : boxInitCond s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcard ς fun p : sm12 C₀ s.J => dist (B.g p.1 • (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)))
    (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)) ≤ e
variable (n C₀)
def KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yo, sm7 (𝒮 p).T j (s.erA a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.erA a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.erA a * s.lam
def SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j (s.erA a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.erA a * s.lam
def SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedFun 𝒮 (s.erA a) (s.erA a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def IsRatVal {s : Sc} (𝒮 : FamA A n C₀ s) (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, MesUnif s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ RedFun 𝒮 ε ε y x L
def Sc.val5 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem
variable (n C₀)
def SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.val5 * j * z + s.lam ^ c)
end APF.ResGeo
end
end
/- P.M13863 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
theorem resLam_2 {P : Nat.Primes} {lam η : ℝ} (S : DenseD (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |radius y - radius x| ≤ dist (A.reduceFil P y) (S.evalEqZero2 x) := by
  rw [← (resE2 P y).2, ← (S.coneIdMatIdEq x).2]
  exact subLeDist9 _ _
theorem mulLeLam_3 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) ∧ s.srMem ≤ 1 / √s.t := by
  filter_upwards [arSubIff2, arithmeticSubIff_5, evalE9 (768 * √n) (κ + 2), lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(winMass s.srMem) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBd2
  · calc s.srMem = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr
structure IndepH (d : ArakDeg A) {s : Sc} (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : MSS → ℤ
  Y : MSS → ℤ
  locA12 : Loc X
  locA4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRat4 : IsRat d y₁ (s.t + 1) D₁
  isRat5 : IsRat d y₂ (s.t + 1) D₂
  leRfl_3 : RedFun 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.ValMvPH j α) X
  lift₂ : RedFun 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → MixRen
  E₁ : ∀ p : sm12 C₀ s.J, MSS → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : sm12 C₀ s.J, MSS → ZMod ((p.1 : ℕ) ^ n)
  valE2 : ∀ p, LocU (pairV (E₁ p) (E₂ p))
  hat : ∀ p v, FilterPrimesPrimes s (isHomMap (E₁ p) (E₂ p) (exMvIdeal k v)) (moveVar (g v) X) ∧ FilterPrimesPrimes s (E₂ p) (moveVar (g v) Y)
abbrev IndepH.x {s : Sc} {𝒮 : FamA A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : sm12 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (isHomMap (U.E₁ p) (U.E₂ p) (exMvIdeal k v)) (U.E₂ p)
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem logPos3 : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
        dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo s.srMem s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hlab⟩ := dLeLam hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hlab, arSubIff2, cLeLam 0] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBd73 hPowBd75
  obtain ⟨z, R, fin, int, hR, mean, hD, opTgt⟩ := hlab _ _ _ _ U.isRat4 U.isRat5 hPowBd73 hPowBd75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valStrictBd _, fun v => suppMonomialIff.1
    ((stepH3 (U.g v)).2 (suppMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul5 fun v => (d.actAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt opTgt).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine distBd48 (𝒮 p) hj hα U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [lab, DenseD.isoEqEq, DenseD.coneMatEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]
theorem admEqRange (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, hlab⟩ := logPos3 (n := n) hA h₀
  obtain ⟨c₂, hRkE⟩ := logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hlab, hRkE, sumLeDist (n := n) hA h₀ C₁, arSubIff2, lamBd 1 c₁, lamBd 2 2, lamBd2, cLeLam 4]
    with s hlab hRkE hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hRkE := hRkE (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.srMem s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_),
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.srMem s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).negShift - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBd79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBd79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul5 h₁]
theorem polynomialEqIdeal (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.val5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        (APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p)))) ≤
        ε₁ + ε₂ + 12 * s.tiA 1 + 2 * s.srMem * √(winMass s.srMem) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hInjBound⟩ := admEqRange (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [hInjBound, mulLeLam_3 hn κ, arSubIff2, evalE9 2 κ, lamBd2, cLeLam 4, valPos13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPAux 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ diffExp hα hα' hε hPowBd73 hPowBd75
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : sm12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ diffExp
    ⟨by linarith, hα'⟩ hPowBd73 hPowBd75
  have hti : s.tiA 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.srMem s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiA 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPAux) (powNonneg U.lift₂ hnPAux)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeRk small hnPAux
    have hβ : k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) ≤ lo s.srMem s.lam * √(winMass s.srMem) / (8 * √n * √s.t) :=
      calc _ = lo s.srMem s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) +
            lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.val5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [AGG.resE]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.srMem s.lam * (12 * s.tiA 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBd2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end APF.ResGeo.TranscendentalEval
end
end
/- P.M29992 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
theorem hNeIsHomog : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ sm123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := existsPrimeCharP
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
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
end APF.PPM.WCP
end
end
/- P.M95527 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
abbrev LtA (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtA
variable {r : ℕ}
abbrev coeffGt : LtA r := .inl 0
abbrev equivPerm_2 : LtA r := .inl 1
abbrev aevalEqCoeff : LtA r := .inl 2
abbrev b0A : LtA r := .inl 3
abbrev a : LtA r := .inl 4
abbrev b : LtA r := .inl 5
abbrev c : LtA r := .inl 6
abbrev m : LtA r := .inl 7
abbrev s : LtA r := .inl 8
abbrev t : LtA r := .inl 9
abbrev maxLeRange : LtA r := .inl 10
abbrev q (i : Fin 3) : LtA r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtA r := .inr (.inr (v, j))
end LtA
def rkEqSm (r : ℕ) (v : Fin 3) : MvPolynomial (LtA r) ℤ := ∏ j, X (LtA.u v j) ^ ex r j
def mvP4 (r : ℕ) : MvPolynomial (LtA r) ℤ := ∏ v, ∏ j, X (LtA.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (LtA r) ℤ :=
  ![X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)),
    X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)),
    X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff,
    X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A,
    X LtA.c - (X LtA.a + X LtA.b),
    X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a),
    X LtA.maxLeRange - mvP4 r]
def mvPIffVal (r : ℕ) : ℕ → LtA r
  | 0 => LtA.maxLeRange
  | _ + 1 => LtA.c
def sm26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def sgEquiv (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => sm26 m * (l - (2 * s + 1))
  | j + 1 => sgEquiv d κ (j + 1)
def gam (d r s l m κ : ℕ) (τ : LtA r → ℝ) : ℕ → ℝ
  | 0 => d * sm26 m * ((τ LtA.aevalEqCoeff + τ LtA.b0A) * (l + s) + (τ LtA.coeffGt + τ LtA.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) +
      ((d - 1) * τ LtA.c + τ LtA.m) * ∑ i ∈ Finset.range (j + 1), (sgEquiv d κ (i + 1) : ℝ)
def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1))
def submodAux_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ)
    (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : LtA r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalId p (fun _ : LtA r × Fin d => m + 1) K (y, x.2)) (rel r x.1))
        (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal r j, i))) ^ g j
def CardPrimeCond : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomIsUnit s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResGeo.PFC p) (∏ i, X (LtA.c, i) ^ e i * X (LtA.m, i) ^ e' i) ∈
        submodAux_180 p (ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
def varLocalHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
structure RelAevalAllRelData (d r : ℕ) (δ h o : ℝ) (z : LtA r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z LtA.c ≠ 0 ∧ z LtA.m ≠ 0
  all : ∀ x, varLocalHeight (z x) ≤ 10 * d * h
  facBd : ∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), varLocalHeight (z x) ≤ h + o
  unit : varLocalHeight (z LtA.coeffGt) ≤ h / r + o ∧ varLocalHeight (z LtA.equivPerm_2) ≤ h / r + o
  small : varLocalHeight (z LtA.m) ≤ o
  notBallCountable : d * (h - o) ≤ intHt (Algebra.norm ℤ (z LtA.c))
  lo : d * (varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A) + h * (δ - 6 / r) - o) ≤ intHt (Algebra.norm ℤ (z LtA.maxLeRange))
  hi : intHt (Algebra.norm ℤ (z LtA.maxLeRange)) ≤ 10 * d * h
end Field
def NumFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtA r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z
def lamEqMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lamE (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def matrixAux_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamEqMatrix d t * cF d (lamEqMatrix d t) + J₀ + Q + 1
def MaxCandidateOrderCond : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumFieldLmulCharpolyCond cF → CardPrimeCond → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d →
      IsDomIsUnit s (lamE s d t) m κ →
    NumFieldFinrankCond_11 d (LtA (lamEqMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ) J₀ Q →
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t J₀ Q)
end Arithmetic.modularCard
end
end
end
/- P.M33352 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
abbrev arithmeticAux_2 (r m : ℕ) : LtA r → ℕ := fun _ => m + 1
end Arithmetic.A
end
end
/- P.M23309 -/
section
section
noncomputable section
namespace Arithmetic
open modularCard
def BlockSizeCardCond (blockSize : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    NumFieldFinrankCond_11 d ι κ n s k J₀ ((Q + 1) * blockSize k)
theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtA r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤
        powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by
    have : m + 1 ≤ sm26 m := by unfold sm26; nlinarith
    nlinarith [Nat.zero_le (sgEquiv d κ (d + 1)), Nat.zero_le (sm26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtA r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [powEqMul, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6Aux : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8Aux : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9Aux : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem unfoldLe (d t : ℕ) : 2 ≤ lamEqMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamEqMatrix
  nlinarith
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
theorem mvPEqZero2 (ε A : ℝ) : AbcStatement.RelativeAt 0 ε A := fun _F _ _ h => absurd h Module.finrank_pos.ne'
end Arithmetic
end
end
end
/- P.M11848 -/
section
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
def MonomTotalDegreeCond (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c
theorem mvPolyAux_621 : MonomTotalDegreeCond (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem MonomTotalDegreeCond.mono (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : MonomTotalDegreeCond f n' := ⟨hf.1, hf.2.trans h⟩
theorem MonomTotalDegreeCond.mul (hf : MonomTotalDegreeCond f n) (hg : MonomTotalDegreeCond g n') : MonomTotalDegreeCond (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem MonomTotalDegreeCond.pow (hf : MonomTotalDegreeCond f n) (e : ℕ) : MonomTotalDegreeCond (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolyAux_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem MonomTotalDegreeCond.valLePow (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Bd.midFldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly
section Field
variable {F : Type} [Field F] [NumberField F]
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * varLocalHeight x := by
  unfold intHt varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
end Field
end Arithmetic.modularCard
end
end
end
/- P.M85888 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|
def uniqueFactorMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)
def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x) ∧
      (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|
def NumFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))
def PrimePowerGroupingBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)
def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y
end Arithmetic.F
end
end
/- P.M01568 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
namespace NormEqProdEmbeddingsHxyTheory
variable {F : Type} [Field F] [NumberField F]
theorem normLeHouse (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ
theorem heightLeFinrank_4 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ
theorem comapEqMul : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ
theorem absNormBound (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h
theorem prodEqNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]
theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine heightLeFinrank_4 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (normLeHouse _ φ) (normLeHouse _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine heightLeFinrank_4 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (normLeHouse _ φ) (normLeHouse _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (varLocalHeight x) (varLocalHeight y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc varLocalHeight (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by linarith
theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold varLocalHeight
  rw [this]
theorem finrankBound_47 (x y : 𝓞 F) (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
  classical
  have hMaxEqLeMaxLeft_4 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prodEqNorm y
  have hN1 := absNormBound y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hrestA : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (normLeHouse (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              comapEqMul]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (normLeHouse _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hrestA (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hMaxEqLeMaxLeft_4)) (heightLeFinrank_4 _ hB key)
  have hd1Aux : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc varLocalHeight x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hd1Aux,
            Nat.cast_one]
        rfl
theorem finrankNonneg_2 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x := by
  have h1 := absNormBound x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (normLeFinrank x)⟩
  unfold logNorm intHt
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)
theorem mulEqAdd_61 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : logNorm (x * y) =
    logNorm x + logNorm y := by
  have h1 := absNormBound x hx
  have h2 := absNormBound y hy
  unfold logNorm
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]
theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    heightLeFinrank_4 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hNeA : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, comapEqMul]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hNeA
  have hgeAux : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := normLeHouse (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold varLocalHeight intHt
  rw [le_antisymm hle' hgeAux]
theorem finrankEq_54 (n : ℤ) : logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold logNorm
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]
end NormEqProdEmbeddingsHxyTheory
theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro F _ _ x y
  exact ⟨NormEqProdEmbeddingsHxyTheory.mulLeAdd_4 x y, NormEqProdEmbeddingsHxyTheory.addLeMax_9 x y, NormEqProdEmbeddingsHxyTheory.houseCanonicalEmbeddingEq x,
      valueNonneg_7 x,
    fun hy => NormEqProdEmbeddingsHxyTheory.finrankBound_47 x y hy, fun hx => NormEqProdEmbeddingsHxyTheory.finrankNonneg_2 x hx,
    fun hx hy => NormEqProdEmbeddingsHxyTheory.mulEqAdd_61 x y hx hy,
    fun n => ⟨NormEqProdEmbeddingsHxyTheory.arithmeticEqLog n, NormEqProdEmbeddingsHxyTheory.finrankEq_54 n⟩⟩
end Arithmetic.F
end
end
/- P.M79669 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]
theorem normFinrankEqLog (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
theorem idealEq_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]
theorem normFinrankEq {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealEq_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]
theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Aux : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith
theorem valueNonpos_20 (hL : MaxDerivationCond) : varLocalHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intHt]
theorem powLeMul_21 (hL : MaxDerivationCond) (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]
theorem prodLeSum_4 (hL : MaxDerivationCond) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    varLocalHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * varLocalHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]
end DvdNotDvdNotUnit
end Arithmetic.F
end
end
/- P.M91635 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module
section aux
variable {K : Type} [Field K] [NumberField K]
private lemma valueNonneg_222 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _
private lemma oneBound_180 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r
private lemma maxBound_41 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_180 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1))
        hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_222 w _)
          (pow_nonneg (le_max_of_le_left (valueNonneg_222 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)
end aux
section aux2
variable {K : Type} [Field K] [NumberField K]
private lemma powEqIdeal_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩
private lemma maxEq_40 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) :
    max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_41 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)
end aux2
section aux3
variable {K : Type} [Field K] [NumberField K]
private lemma finitePlaceEq_2 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal_2 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKImpl : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKImpl)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_222 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKImpl, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_40 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqImpl : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqImpl, ← map_pow (Algebra.norm ℚ) (c : K) n,
        ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKImpl)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp
end aux3
theorem finrankCastPos_2 : NumFieldFinrankCond_62 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * AbcStatement.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold AbcStatement.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have hLogEq_63 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hCEq_3 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  have hIdealEqPosOfNeZero_2 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hNBound_5 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hFinitePlaceEq_5 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff hIdealEqPosOfNeZero_2.ne']; exact finitePlaceEq_2 a c hc
  rw [Real.log_mul hinf.ne' (by rw [hFinitePlaceEq_5]; exact (div_pos hNBound_5 hIdealEqPosOfNeZero_2).ne'), hFinitePlaceEq_5,
    Real.log_div hNBound_5.ne' hIdealEqPosOfNeZero_2.ne', hLogEq_63]
  unfold logNorm
  ring
end Arithmetic.F
end
end
/- P.M82907 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex idlInc down)
namespace ProdMultisetCountCountPosTheory
theorem idealInclusionEq_17 {r v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧
    down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]
theorem idealInclusionEq_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
theorem idealInclusionLeV {r v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]
def idealAux_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
    P ^ down r ((normalizedFactors I).count P)
theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)
omit [DecidableEq (Ideal (𝓞 F))] in
theorem logEq_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)
theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)
theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealAux_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (idlInc r ((normalizedFactors I).count P)) * down r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idlInc r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealAux_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
        (down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealAux_22]
  exact logEq_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1
end ProdMultisetCountCountPosTheory
open ProdMultisetCountCountPosTheory in
theorem group_prime_powers_with_radical_bound : PrimePowerGroupingBound := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealAux_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArith : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logEq_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (idlInc r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idlInc r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArith, uniqueFactorMonoidAux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
end Arithmetic.F
end
end
/- P.M44363 -/
section
namespace Arithmetic.E
open modularCard
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
def DepCardCond_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
        |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ
def ComputableMonotoneCond_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCond_2 F
def RulesSumCond (T : FinRules) (len : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e
end Arithmetic.E
end
end
/- P.M37643 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
def ArithRulesCond : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.ForAllA (Arithmetic.IhCases.SrLam k') ∧ (r.K T.o).ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.ForAllA (Arithmetic.IhCases.SrLam k') ∧ saMvP2 f.P ≤ T.k ∧
    (sm6.atom (Arithmetic.IhCases.t r.z {f.ϖ} r.θ) : sm6 (Arithmetic.IhCases T.ι T.V)).ForAllA (Arithmetic.IhCases.SrLam k')
def SumCond_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)
def SumCond : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b
def ArithCond_181 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)
def ArithCond_141 : Prop := ∀ (k F m : ℕ) (A spanList : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → spanList ≤ 1 → 1 ≤ F * spanList →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * spanList
def ArithCond_182 : Prop := ∀ (k F m p : ℕ) (spanList σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * spanList → spanList ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ spanList * σ ∧ (spanList * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ
end Arithmetic.E.AtomRulesTh
end
/- P.M49103 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section valEqZero23
def eCImpl (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def mvPolyGt (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def mvPolyBound (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)
def intermediateFieldAux_2 (k s : ℕ) : ℝ := mvPolyBound k s 1 * eCImpl k / (20 * (k : ℝ) ^ 2)
def intermediateFieldIoc (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * intermediateFieldAux_2 k s
def intermediateFieldIoc_2 (k s j : ℕ) : ℝ := intermediateFieldAux_2 k s + mvPolyGt k * ∑ i ∈ Finset.Ioc j s, mvPolyBound k s i
def max6 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvPolyBound k s j * N⌋₊
def maxAux_7 (k s j G : ℕ) : ℝ := G * (mvPolyBound k s j - 2 * mvPolyBound k s (j - 1) - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s
def maxIntermediateField (k s j G : ℕ) : ℝ := max 0 (maxAux_7 k s j G)
def intermediateFieldAux_14 (k s j : ℕ) (γ' : ℝ) : ℝ := mvPolyBound k s j * γ' + intermediateFieldIoc k s j + intermediateFieldAux_2 k s
def intermediateFieldAux_7 (k s : ℕ) : ℕ := ⌈(k : ℝ) / intermediateFieldAux_2 k s⌉₊
def gBA (d n k s : ℕ) : ℕ := arTuple2 d n (intermediateFieldAux_7 k s)
def arTuple (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eCImpl k) + 2) ^ (j + 1) / (mvPolyBound k s 1 * eCImpl k)
end valEqZero23
def trEnd (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gBA (Fintype.card ι) n k s
abbrev sgA (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) decAux_2 (ι κ φ : Type) (s : ℕ) : DecidableEq (sgA ι κ φ s) :=
    Classical.decEq _
abbrev elim6 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))
section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def subgroupAux_11 : sgA ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
variable {ι κ φ s k}
variable (κ)
open Classical in
def subgroupAux_10 (i : Fin s) : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def subgroupAux_29 : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}
variable (κ)
def submodSubgroup_2 (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .atom (.t (.inr (.inl i)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
def natAddZeta : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) := .atom (.t (.inl ()) (subgroupAux_29 κ) (intermediateFieldAux_2 k s))
variable (ι φ s k)
end subgroupElim_2
section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def eisensteinSeriesUpperHalfPlane (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0
def elimInrSubgroup (n : ℕ) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def supId (p : ℕ) [Fact p.Prime] (n : ℕ) :
    psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
end valBd9
end Arithmetic.ConstTuple
end
end
/- P.M71588 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
abbrev ArithCarrier (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev ArithCarrier_3 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2
section
variable {ι κ φ : Type} {s : ℕ}
def evalIff5 : ArithCarrier ι φ s := Sum.inr (Sum.inl ())
def inrA (j : Fin s) (f : φ) (a : Fin 4) : ArithCarrier ι φ s := Sum.inr (Sum.inr ((j, f), a))
def mvPolySupport (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def mvPolySupport_3 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def trEqMul (k : ℕ) : ℕ := 1000 * k ^ 8
def mvPolySupport_2 (k : ℕ) : ℕ := 4 * k
def zilberHeights (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mvPolySupport n k : ℝ) * τ l⌉₊
def supportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ArithCarrier ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def subgroupAux_14 (n k : ℕ) : ℝ := (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / mvPolySupport_2 k
def inlSubgroup (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l * subgroupAux_14 n k
  | Sum.inr (Sum.inl _) => subgroupAux_14 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mvPolySupport_2 k : ℝ)), supportSup (zilberHeights n k τ) (u j f) * subgroupAux_14 n k,
      (1 / 4 + mvPolySupport_3 k) / mvPolySupport_2 k, (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / mvPolySupport_2 k] : Fin 4 → ℝ) a
def inrAevalIff_2 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mvPolySupport_2 k
def inrAevalIff (s : ℕ) (j : ℕ) (f : φ) : ArithCarrier ι φ s := if h : j < s then inrA ⟨j, h⟩ f 0 else evalIff5
def logMvPoly (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mvPolySupport n k : ℝ) * Real.log q)⌉₊
def mvPolyAux_53 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArithCarrier_3 κ φ s → MvPolynomial (ArithCarrier ι φ s) ℤ
  | Sum.inl i => hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA j f 0) * X
                             (inrA j f 1),
      X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1] : Fin 2 → MvPolynomial (ArithCarrier ι φ s) ℤ) a
end
end Arithmetic.E.ConstStmt
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
def CardCond_43 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ArithCarrier ι φ s) ≤ trEqMul k ∧ Fintype.card (ArithCarrier_3 κ φ s) ≤ trEqMul k ∧ Fintype.card φ ≤ trEqMul k ∧ n ≤
      trEqMul k ∧ s ≤ trEqMul k ∧
    k < trEqMul k ∧ 1 ≤ k
end Arithmetic.E.ConstStmt
end
end
namespace Arithmetic.E.ConstStmt
theorem cardCond : CardCond_43 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have pointsAux_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [trEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith
end Arithmetic.E.ConstStmt
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
namespace CardMvPolyCond_3
theorem powEq_111 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolySupport]
theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : zilberHeights n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le, powEq_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith
end CardMvPolyCond_3
end Arithmetic.E.ConstStmt
end
end
end
/- P.M54017 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumField
section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}
theorem powBoundAux_246 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤
    S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))
theorem prodMemPow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)
theorem powLeZ {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow
section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk
theorem valuePos_40 : 0 < mvPolyGt k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvPolyGt; positivity
theorem mat3 : 0 < eCImpl k / (k : ℝ) ^ 2 ∧ eCImpl k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eCImpl
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
theorem valuePos_24 (j : ℕ) : 0 < mvPolyBound k s (j + 1) := by
  have := valuePos_40 hk
  have := (mat3 hk).1
  rw [mvPolyBound, ite_eq_right (Nat.succ_ne_zero j)]
  positivity
theorem mulLeAdd_8 {j : ℕ} (hj : j < s) : 12 * mvPolyBound k s j ≤ mvPolyBound k s (j + 1) := by
  cases j with
  | zero => rw [mvPolyBound, ite_eq_left rfl, mul_zero]; exact (valuePos_24 hk 0).le
  | succ j =>
    have e : mvPolyBound k s (j + 1) = mvPolyBound k s (j + 1 + 1) * (eCImpl k / (k : ℝ) ^ 2) := by
      rw [mvPolyBound, mvPolyBound, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk (j + 1)).le
    linarith
theorem rangeLeMul {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvPolyBound k s (i + 1) ≤ 2 * mvPolyBound k s j := by
  induction j with
  | zero => simp [mvPolyBound]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk (show j < s by omega)
    have h3 := valuePos_24 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith
theorem mulBoundAux_25 (j : ℕ) : mvPolyGt k * mvPolyBound k s j ≤ 1 / 4 := by
  have hq := valuePos_40 hk
  rw [mvPolyBound]
  split_ifs
  · norm_num
  · have h1 : (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 :=
        pow_le_one₀ (mat3 hk).1.le (by linarith [(mat3 hk).2])
    have e : mvPolyGt k * (1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)) =
        1 / 4 * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith
omit hk in
theorem inrEq_2 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (eCImpl k / (k : ℝ) ^ 2) / 20 := by
  rw [intermediateFieldAux_2]; ring
theorem intermediateFieldPos : 0 < intermediateFieldAux_2 k s := by
  have := valuePos_24 (s := s) hk 0
  have := (mat3 hk).1
  rw [inrEq_2]; positivity
theorem lamBound_18 {j : ℕ} (hj : j < s) : 240 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk 0).le
    rw [inrEq_2]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk hj
    have h3 := valuePos_24 (s := s) hk j
    linarith
omit hk in
theorem addEq_93 {j : ℕ} (hj : j < s) : intermediateFieldIoc_2 k s j = intermediateFieldIoc_2 k s (j + 1) + mvPolyGt k * mvPolyBound k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [intermediateFieldIoc_2, intermediateFieldIoc_2, e, Finset.sum_insert (by simp)]
  ring
theorem leInductionBaseLe {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ intermediateFieldIoc_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := addEq_93 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_40 hk) (valuePos_24 (s := s) hk j)
    linarith [ih (by omega)]
theorem sqrtBound_5 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ 2 / 3 := by
  refine (leInductionBaseLe hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i = ∑ i ∈ Finset.range s, mvPolyBound k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvPolyBound k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul hk (le_refl s)) (valuePos_40 hk).le
  have h2 := mulBoundAux_25 (s := s) hk s
  have h3 := lamBound_18 hk hs
  have h4 := mulBoundAux_25 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvPolyGt k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvPolyGt; nlinarith
  have h6Aux := le_mul_of_one_le_left (valuePos_24 (s := s) hk 0).le h5
  rw [intermediateFieldIoc_2, e]
  linarith
theorem intermediateFieldBound_4 {i j : ℕ} (h : i < j) (hj : j ≤ s) : intermediateFieldIoc k s j + 2 * intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (intermediateFieldPos (s := s) hk).le
  unfold intermediateFieldIoc
  linarith
end Num
end Arithmetic.ConstTuple.ContainsSpecialLinearNumField
end
end
/- P.M38318 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
def MatrixIntermediateFieldCond_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arTuple4 l M ≤ arTuple4 l' M') ∧
  ∀ l M, arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
end Arithmetic.ConstTuple
end
end
/- P.M89925 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def submodSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
        Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U j) * smDep p _ _ 1 k
end
end Arithmetic.ConstTuple
end
end
/- P.M72764 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)
variable (n) in
def elimInrSubgroup_2 (i : Fin s) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def subfieldSubgroup (i : Fin s) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p)
    (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
def subgroupSubfield : Pt p (sgA ι κ φ s) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
def totalDegreeLeAeval (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end
end Arithmetic.ConstTuple
end
end
/- P.M60053 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]
theorem finrankLeDep {b : Submodule K (DualCarrier p dep K N)} {F : psIdl K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ smDep6 p dep K 1 θ, F * Q ∈ mvPolyIffAeval p dep K N b) :
    (Module.finrank K (smDep6 p dep K 1 θ) : ℝ) ≤
        relativeFinrank (natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valLtOne2]
  have := finrankBound_25 (a := natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) (b := b)
    (M := (smDep6 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depEq_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algIndepEqZero dep K z Q ∈ smDep7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMem16 (fun _ => zero_le_one) z hQ
      have h5 : algIndepEqZero dep K z Q = 0 := by
        by_contra h6Aux
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Aux
        exact lt_asymm (depIffSupp5.1 h3 a ha) (depIffSupp4.1 h4 a ha)
      have h7 := trdeg2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relativeFinrank, le_sub_iff_add_le]
  exact_mod_cast this
end
end Arithmetic.ConstTuple
end
end
/- P.M31552 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section depAux_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem supEq_16 :
    supId (κ := κ) (φ := φ) (s := s) p n =
      rename (SigDep.elimInrDep2 (natural37 := fun _ : ι => n) (dep := subgroupAux_11 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl
omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem supEq_7 {γ : ℝ} {Q : psIdl (ResGeo.PFC p) (fun _ : ι => n)} (hQ : Q ∈ smDep p _ _ 1 γ) :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 γ := by
  rw [supEq_16]
  exact SigDep.renameSmDep _ hQ
omit [Fintype ι] in
theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResGeo.PFC p))
    (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 h a ha]
  have hcomapAux_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapAux_2
end depAux_159
end Arithmetic.ConstTuple
end
end
/- P.M02278 -/
section
namespace Arithmetic.ConstTuple
theorem valueEqZero_848 (M : ℕ) : arTuple4 0 M = 0 := rfl
theorem addEqPow_48 (l M : ℕ) : arTuple4 (l + 1) M = 2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2) := rfl
theorem powLePowLeftLe : ∀ (l M M' : ℕ), M ≤ M' → arTuple4 l M ≤ arTuple4 l M'
  | 0, M, M', _ => by simp [valueEqZero_848]
  | l + 1, M, M', h => by
    rw [addEqPow_48, addEqPow_48]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := powLePowLeftLe l _ _ h1
    omega
theorem addBound_555 (l M : ℕ) : arTuple4 l M ≤ arTuple4 (l + 1) M := by
  rw [addEqPow_48]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := powLePowLeftLe l _ _ h1
  omega
theorem reflLeRflLe (M l l' : ℕ) (h : l ≤ l') : arTuple4 l M ≤ arTuple4 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (addBound_555 _ M)
theorem powBoundAux_1756 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := powBoundAux_1756 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]
theorem powBoundAux_1366 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]
theorem powBoundAux_1659 : ∀ (l M : ℕ), arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [valueEqZero_848]
  | l + 1, M => by
    rw [addEqPow_48]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := powBoundAux_1659 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      powBoundAux_1756 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact powBoundAux_1366 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega
theorem powBoundLeTrans : MatrixIntermediateFieldCond_3 := by
  refine ⟨fun l l' M M' hl hM => ?_, powBoundAux_1659⟩
  exact le_trans (powLePowLeftLe l M M' hM) (reflLeRflLe M' l l' hl)
end Arithmetic.ConstTuple
end
/- P.M56484 -/
section
namespace Arithmetic
def ComputableMonotoneCond_4 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : FinRules, T.ArBd → T.ValConj (F T.k) (F T.k)
end Arithmetic
end
