import Conjectures.Goldbach.AlreadFourTerm.Abc.DistributionLimits
import Conjectures.Goldbach.AlreadFourTerm.Abc.UnipotentAverages
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M75951 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns ShareSmul
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {Γ Δ : Type} {n : ℕ}
theorem sm7.opTgt {lam η : ℝ} {T : TowerConstsAux W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo hAlgebraMapEqRingHom : (MSS → ZMod q) → W.M.F}
    (h : sm7 T j δ yo) (h' : Eqv hAlgebraMapEqRingHom) {X : MSS → ZMod q} (hX : LocU X) (hd : dist (yo X) (hAlgebraMapEqRingHom X) ≤ e) :
    sm7 T j (δ + 2 * e) hAlgebraMapEqRingHom := by
  have all : ∀ X', LocU X' → dist (yo X') (hAlgebraMapEqRingHom X') ≤ e := fun X' hX' => (distEq_64 h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((distBd18 _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.degEv X' hX' E hE hi)
      ((distBd18 _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((distBd17 _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (addGt2 hE))) (h.up E E' hE)
      ((distBd17 _ _ _).trans (all E (indepIff.1 hE).1))).trans_eq ?_)
    ring
namespace ShareSmul
variable [W.IsDense]
omit [NeZero p] in
theorem submodMatrixMulEqEq [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (hLamBd3 : θ + ϱ = 3 * l) {X₀ C : MSS → Γ}
    {Z : MSS → Δ} (h₀ : LocU X₀) (hi : Indep X₀ Z) (hC : DetBy C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, StabFix Z (y v))
    {g : MixRen} (g₀ : moveVar g X₀ = X₀) (maxAux_7 : moveVar g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (APF.RMA.box (l • entF W X₀) (y v)) = (APF.RMA.box (l • entF W X₀) (y v))) :
    (APF.RMA.box (g • stabProj C (isDnsSm θ y)) (ϱ • entF W X₀)) = (APF.RMA.box (stabProj C (isDnsSm θ y)) (ϱ • entF W X₀)) := by
  have submoduleZMod_2 : ∀ c : ℝ≥0, StabFix X₀ (c • entF W X₀) := smMat7 (smMat3 h₀.1)
  have split : (isDnsSm θ fun v => (APF.RMA.box (l • entF W X₀) (y v))) = (APF.RMA.box (ϱ • entF W X₀) (isDnsSm θ y)) := by
    rw [isDnsSm, mul104 (injGtCl hp) h₀ hi hy, Nat.cast_ofNat, ← hLamBd3, lamSmE h₀ hi (injCl (injGtCl hp) hy 6) le_self_add,
      (add_tsub_cancel_left)]
  have keep := smLocGt hp (h₀.1.evalEqZero hi.2.1) (y := fun v => (APF.RMA.box (l • entF W X₀) (y v)))
    (fun v => smMatGt ((submoduleZMod_2 l).mono (smInj _ _)) ((hy v).mono (smInj2 _ _))) θ g
  simp only [gy, split] at keep
  have part : moveVar g (pairV X₀ C) = pairV X₀ fun ω => C ω + X₀ ω :=
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun maxAux_7 ω)
  have := distBd57 (g := g) (Z := pairV X₀ C) (part ▸ by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (part ▸ fun ω ω' e => ?_)
    (APF.RMA.box (ϱ • entF W X₀) (isDnsSm θ y))
  · rw [keep, dist_self, dist_le_zero, distUEq hi hC ((matH h₀.1).smul ϱ) (submoduleZMod_2 ϱ) (smLoc hp hi.2.1 hy θ),
      isoWithEq, submoduleZMod_2 ϱ g g₀] at this
    rw [boxMidEqL, this, boxMidEqL]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))
variable {s : Sc} {T : TowerConstsAux W n s.lam s.srMem} {κ ℓ : ℝ} (ok : SrLam (p ^ n) s.lam s.srMem (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairComm s (p ^ n) q q')
include ok hj
omit hp in
theorem distLeLam_3 {E E' : MSS → ZMod (p ^ n)} {V : MSS → ℤ} (h : FilterPrimesPrimes s E V) (h' : FilterPrimesPrimes s E' V) :
    dist (s.lamE • T.G j E) (s.lamE • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lamE, ok.lamEq_12] using ok.binBd.distLeMul2 (eqvSmul (T.eqvReflMat j hj.le).eqv s.lamE)
    ((T.diffHj j hj.le).smul s.lamE) h.1 h'.1 (powBoundAux_59 h h')
include hp sz
section OneMod
variable {E : MSS → ZMod (p ^ n)} (hE : LocU E) (hi : Indep B.X (pairV E B.Y)) {spanUniv_3 : W.M.F}
  (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 s.srMem s.lam) fun v => (APF.RMA.box (s.lamE • entF W (smZMod4 B (toNNRealSubm v))) (s.lamE • T.G j E)))
include hE hi hysAux
set_option maxHeartbeats 400000 in
theorem lamGtZMod (hSubmodDistinct : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polyIff spanUniv_3) ≤ π) :
    IndepDist (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (smZMod4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (stabProj (smZMod4 B 6) spanUniv_3) := by
  have hZInclusion_2 := smZMod62 B (smInj B.X (pairV E B.Y)) (zA2 (smInj2 _ _) (smInj2 _ _))
  have hUXY : DetBy E (pairV B.X (pairV E B.Y)) := by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  have hSubmodEq_28 : DetBy (sm2 (p ^ n) (lieLeNorm B.X)) (pairV B.X (pairV E B.Y)) := by (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h])
  have small : ∀ v : ℕ, v ≤ 6 →
      eventProb (fun ω => isHomMap (sm2 _ (lieLeNorm B.X)) E v ω ≠ ((smZMod4 B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v hvAux => by
    have := sz.submodLePow_3 B (valEqZero28 (A := fun ω => sm2 (p ^ n) (lieLeNorm B.X) ω ≠ _) fun _ h => h rfl).le hSubmodDistinct hvAux
    simp only [sm2, lieLeNorm, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.powNonneg]
  have hSmallEq_7 := small 6 le_rfl
  rw [Nat.cast_ofNat] at hSmallEq_7
  refine lamSpanUniv (T := T) (r := T.f j) (V := sm2 (p ^ n) (lieLeNorm B.X)) (D := E)
    (Z := pairV B.X (pairV E B.Y)) (δ := s.lam * κ) (C := smZMod4 B 6)
    (f := fun x => (x.val : ZMod (p ^ n))) (spanUniv_3 := spanUniv_3)
    ok hp hj (.inl rfl) (hi.1.evalEqZero hi.2.1) hE hUXY hSubmodEq_28 (c := fun v => s.lamE • entF W (smZMod4 B (toNNRealSubm v)))
    (fun v => smMat7 ((smMat3 (hi.1.locA _)).mono (hZInclusion_2 _)) _) (fun v L hL iL => ?_) hysAux hπ (hZInclusion_2 6) hSmallEq_7
  have hf := eqvSmul (T.eqvInd j hj).eqv s.lamE
  have le := (T.valuationLeOne_2 j hj).smul s.lamE
  have tiA := add10 hf le hL (indep2 iL (hZInclusion_2 (toNNRealSubm v))) fun x => (x.val : ZMod (p ^ n))
  have dimA := ok.binBd.distLeMul2 hf le (shift hL iL (shiftMod2 hSubmodEq_28 hUXY (toNNRealSubm v))).1
    (shift (f := fun ω => ((smZMod4 B (toNNRealSubm v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [hZInclusion_2 _ _ _ e]).1
    ((mesSmLe fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (revertNeZeroLe v)))
  rw [show (s.lamE : ℝ) = s.lam from ok.lamEq_12] at dimA
  simp only [Sc.lamE] at tiA ⊢
  rw [← tiA]
  exact (distBd17 _ _ _).trans dimA
theorem submodZModGtArith : DistSm 0 (locA3 (smZMod4 B 6) (stabProj (smZMod4 B 6) spanUniv_3)) fun X => hiN s.srMem s.lam • entF W X := by
  have hZInclusion_2 := smZMod62 B (smInj B.X (pairV E B.Y)) (zA2 (smInj2 _ _) (smInj2 _ _))
  have eqv51 : ∀ v, LocU (smZMod4 B v) := fun v => (indepIff.1 (sz.smZMod18 B v)).1
  have submoduleZMod_2 : ∀ v, StabFix (pairV B.X (pairV E B.Y)) (s.lamE • entF W (smZMod4 B v)) := fun v =>
    smMat7 ((smMat3 (eqv51 v).1).mono (hZInclusion_2 v)) _
  have sg16 : StabFix (pairV B.X (pairV E B.Y)) (s.lamE • T.G j E) :=
    smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU hE).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))) _
  obtain ⟨X₀, h₀, i₀⟩ := isRatLeSqrt (ZMod q) (hi.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, univEqMemSpan⟩ := add34 (f := X₀) (indepIff.1 (B.valE2 sz.two sz.vId2)).1 (i₀.elimA hi).2
    (smInj _ _)
  have g₀ : moveVar g X₀ = X₀ := vIdL univEqMemSpan (smInj _ _)
  have inlA2 : moveVar g E = E := vIdL univEqMemSpan (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have inrLeVal := submodZModEq_6 B mvPolynomialInl (vIdL univEqMemSpan (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))
  have hSmEqIndep : ∀ v, LocU (pairV (smZMod4 B v) X₀) := fun v => finLI (eqv51 v) h₀ (indep2 i₀ (hZInclusion_2 v)).symm
  have keep := submodMatrixMulEqEq hp ok.lamEq_15 h₀ i₀ (hZInclusion_2 6) (fun v => smMatGt (submoduleZMod_2 (toNNRealSubm v)) sg16) g₀ (inrLeVal 6) fun v => by
    rw [(dist3 i₀ ((matH h₀.1).smul _) (smMat7 (smMat3 h₀.1) _) (submoduleZMod_2 _) sg16).2, isoWithEq, Sc.lamE, ← boxE,
      smul_comm g, smul_comm g, isoWithEq, locE g h₀.1, locE g (eqv51 _).1, (T.eqvReflMat j hj.le).eqv g _ hE, g₀, inlA2, inrLeVal,
      boxMidEqL (entF W X₀), sm68 _ _ (hSmEqIndep _), boxMidEqL (entF W X₀)]
  obtain ⟨eqv, base⟩ := eqvEqY (eqv51 6) (smMat11 (smZMod4 B 6) spanUniv_3)
  refine sumA3 eqv (eqvSmul eqvSm _) (hSmEqIndep 6) ?_
  rw [← inrLeVal, loc6 (smMat11 _ spanUniv_3), base, hysAux, keep, dist_self]
theorem submodLam_2 (hSubmodDistinct : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : radius (polyIff spanUniv_3) ≤ π) :
    sm7 T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (locA3 (smZMod4 B 6) (stabProj (smZMod4 B 6) spanUniv_3)) := by
  have eqv51 := (indepIff.1 (sz.smZMod18 B 6)).1
  refine ⟨(eqvEqY eqv51 (smMat11 _ spanUniv_3)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (submodZModGtArith ok hp hj B sz hE hi hysAux X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := algNumsEqConj eqv51 hX'
    rw [loc6 (smMat11 _ spanUniv_3)]
    exact (hEHi_2 (T.hLt2 j hj).eqv (lamGtZMod ok hp hj B sz hE hi hysAux hSubmodDistinct hπ) g L hL iL).trans_eq (by ring)
  · have := ok.valueNonneg_39
    have := ok.valueNonneg_49
    positivity
end OneMod
theorem distLeLam : ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ π →
      sm7 T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) := by
  have uXY := B.valE2 sz.two sz.vId2
  obtain ⟨eqv51, setoid20, hIndepIffUXY⟩ := indepIff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.subMemQ B.Y setoid20
  obtain ⟨E, hE, hi, pE⟩ := exSmZMod (V := sm2 _ (lieLeNorm B.Y)) hIndepIffUXY.symm (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) h₀
  have hat : FilterPrimesPrimes s E (lieLeNorm B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.powNonneg])⟩
  set z := stabProj (pairV B.X B.Y) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))
  have sr8 : StabFix (pairV B.X B.Y) z := smMat11 _ _
  have opTgt : ∀ E', FilterPrimesPrimes s E' (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E')) ≤ 2 * (s.lam * κ) :=
    fun E' hEImpl => by
      have h₁ := distBd30 (pairV B.X B.Y) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) (δ := s.lam * κ) fun g hg => by
        rw [isoWithEq, smMat7 (smMat3 eqv51.1) _ g (vIdL hg (smInj _ _)), smul_comm g,
          (T.eqvReflMat j hj.le).eqv g _ hE]
        exact (distBd18 _ _ _).trans (distLeLam_3 ok hj (locA7 hat uXY.1 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) hat)
      have h₂ := (distBd18 (s.lamE • entF W B.X) _ _).trans (distLeLam_3 (T := T) ok hj hat hEImpl)
      linarith [dist_triangle_left z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E')) (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))]
  refine ⟨z, sr8, opTgt, fun π hπ => ?_⟩
  set spanUniv_3 := isDnsSm (toNNRealSubm3 s.srMem s.lam) fun v => (APF.RMA.box (s.lamE • entF W (smZMod4 B (toNNRealSubm v))) (s.lamE • T.G j E)) with hysAux
  have hSubmodZModEq_3 := (indepIff.1 (sz.smZMod18 B 6)).1
  have close : dist spanUniv_3 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (distBd42 hp (uXY.1.evalEqZero hE.1) uXY.1 (fun v => smMatGt (smMat7 ((smMat3 (eqv51.1.locA _)).mono
      (zA2 (smZMod62 B (smInj _ _) (smInj2 _ _) _) (smInj _ _))) _)
      (smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU hE).mono (smInj2 _ _)) _)) (fun v => smulMono B sr8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := opTgt _ (sz.locBox B hat (toNNRealSubm v))
    rwa [← dist_smul (B.g (toNNRealSubm v)), isoWithEq, smul_comm (B.g _), smul_comm (B.g _), locE _ eqv51.1,
      (T.eqvReflMat j hj.le).eqv _ _ (hE.locA _), zId7, dist_comm] at this
  have main := submodLam_2 ok hp hj B sz hE hi.symm hysAux (pE.trans p₀) ((distBd16 _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := eqvEqY hSubmodZModEq_3 (smMat11 (smZMod4 B 6) (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))
  refine (main.opTgt eqv hSubmodZModEq_3 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (eqvEqY hSubmodZModEq_3 (smMat11 _ spanUniv_3)).2]
  exact (distBd12 _ _ _).trans close
end ShareSmul
end APF.ResGeo
end
end
/- P.M87672 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ShareSmul
open RMA ENNIsDns
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
omit [NeZero p] in
theorem distLeAdd_16 [Fintype Γ] [AddCommGroup Γ] {x : (MSS → Γ) → W.M.F} (hx : CtrEqv x) {ϱ : ℝ≥0}
    (h : Le x fun E => ϱ • entF W E) {E : MSS → Γ} (hE : LocU E) {y : W.M.F} (hy : StabFix E y) {β γ Q : ℝ}
    (low : IndepDist β x E id y) (high : DistSm β (locA3 E y) x) (hγ : radius (polyIff y) + β ≤ γ) (hQ : radius (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := eqvEqY hE hy
  have powBd : radius (x E) ^ 2 - β * radius (x E) ≤ cPair (x E) y := powLeMat hx h hE.1 (f := id) hE hy low
  have oneBd := polyIffBd eqv hx high hE
  rw [base] at oneBd
  obtain ⟨E', hEImpl, i'⟩ := isRatLeSqrt Γ hE.1
  have hValuePos_27 : 0 ≤ β := dist_nonneg.trans (low E' hEImpl i')
  have p0 := valNN (polyIff y)
  have x0 := valNN (x E)
  have sq : radius y ^ 2 ≤ (radius (x E) + γ) ^ 2 := pow_le_pow_left₀ (valNN y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [intIoi, matE]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]
section OneMod
variable {lam η τ κ ℓ δ π : ℝ} {T : TowerConstsAux W n lam η} (ok : SrLam (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (MSS → ZMod (p ^ n)) → W.M.F} (mid : SubmodSubmodCondCond T j δ yh) {E₁ E₂ : MSS → ZMod (p ^ n)} (hE : LocU (pairV E₁ E₂))
  {spanUniv_3 : W.M.F} (hysAux : spanUniv_3 = isDnsSm (toNNRealSubm3 η lam) fun v => (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (lam.toNNReal • T.G j E₂)))
  (hπ : radius (polyIff spanUniv_3) ≤ π)
include mid hE
omit [W.IsDense] in
theorem submodMatrix_92 (v : ℤ) : StabFix (pairV E₁ E₂) (yh (isHomMap E₁ E₂ v)) :=
  (mid.eqv.evalEqU (indepIff.1 (shiftMod hE v)).1).mono (shiftMod2 (smInj _ _) (smInj2 _ _) v)
include ok hp hj hysAux hπ
theorem lamSpanUniv_2 (hτ : 0 ≤ τ) :
    IndepDist (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (isHomMap E₁ E₂ 6) id (stabProj (isHomMap E₁ E₂ 6) spanUniv_3) :=
  lamSpanUniv ok hp hj (.inr rfl) hE.1 (indepIff.1 hE).2.1 (smInj2 _ _) (smInj _ _)
    (fun v => submodMatrix_92 mid hE (toNNRealSubm v)) (fun _ _ hL iL => mid.low _ _ (finLI hL (indepIff.1 (shiftMod hE _)).1
      (indep2 iL (shiftMod2 (smInj _ _) (smInj2 _ _) _)))) hysAux hπ
    (shiftMod2 (smInj _ _) (smInj2 _ _) 6) ((valEqZero28 fun _ h => h rfl).trans_le hτ)
theorem lamLoc :
    DistSm (3 * δ + 2 * √(20 * lam * ℓ * π)) (locA3 (isHomMap E₁ E₂ 6) (stabProj (isHomMap E₁ E₂ 6) spanUniv_3)) (T.q j) := by
  have hG := T.eqvReflMat j hj.le
  have hq := T.hLt2 j hj
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : MSS → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : MSS → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : LocU (pairV A₁ A₂) := hA
  replace hi : Indep (pairV A₁ A₂) (pairV E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := add70 hE hi.symm (smInj A₁ A₂) (smInj2 A₁ A₂)
  have hIndepIff3 := (indepIff.1 hA).2.1
  have hIndepIff4 := (indepIff.1 hE).2.1
  have fL : ∀ s, DetBy (isHomMap A₁ A₂ s) (pairV A₁ A₂) := shiftMod2 (smInj _ _) (smInj2 _ _)
  have fL' : ∀ s, DetBy (isHomMap E₁ E₂ s) (pairV E₁ E₂) := shiftMod2 (smInj _ _) (smInj2 _ _)
  have affA : ∀ s, LocU (isHomMap A₁ A₂ s) := fun s => (indepIff.1 (shiftMod hA s)).1
  have hIndepIff5 : ∀ s, LocU (isHomMap E₁ E₂ s) := fun s => (indepIff.1 (shiftMod hE s)).1
  have hMono10 : ∀ s, LocU (pairV (isHomMap E₁ E₂ s) (isHomMap A₁ A₂ s)) := fun s =>
    finLI (hIndepIff5 s) (affA s) (hi.symm.mono (fL' s) (fL s))
  have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomMap A₁ A₂ s) = isHomMap A₁ A₂ s := fun s => vIdL σA (fL s)
  have hLocEqV2 : ∀ s, moveVar σ (isHomMap E₁ E₂ s) = fun ω => isHomMap E₁ E₂ s ω + isHomMap A₁ A₂ s ω := fun s => by
    rw [loc7, σ₁, σ₂, add87]
  have hSpanUnivEqSubmodLoc : StabFix (pairV E₁ E₂) spanUniv_3 := hysAux ▸ smLoc hp hE.1
    (fun v => smMatGt (submodMatrix_92 mid hE _) (smMat7 ((hG.eqv.evalEqU hIndepIff4).mono (smInj2 _ _)) _)) _
  have main := distLeLam_6 ok hp hj (.inl rfl) hA hi hIndepIff4 (smInj2 _ _) (fun v => submodMatrix_92 mid hE (toNNRealSubm v)) σ (δ := δ)
    ?_ (fun v => ?_) hysAux hπ
  rotate_left
  · rw [isoWithEq, hG.eqv σ _ hIndepIff3, hG.eqv σ _ hIndepIff4, σ₂, vIdL σA (smInj2 _ _), boxMidEqL, boxMidEqL (T.G j A₂)]
    exact T.hLe_15 j hj.le _ _ (finLI hIndepIff4 hIndepIff3 (hi.symm.mono (smInj2 _ _) (smInj2 _ _)))
  · rw [isoWithEq, smul_comm σ, (T.eqvInd j hj).eqv σ _ (affA _), trivSqZeroExtToRingHom, mid.eqv σ _ (hIndepIff5 _), hLocEqV2, boxMidEqL,
      boxMidEqL (_ • T.f j _)]
    exact mid.high _ _ (hMono10 _)
  have part : moveVar σ (pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) = pairV (isHomMap A₁ A₂ 6) fun ω => isHomMap E₁ E₂ 6 ω + isHomMap A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqV2 6) ω)
  have proj := (distBd57 (g := σ) (Z := pairV (isHomMap A₁ A₂ 6) (isHomMap E₁ E₂ 6)) (part ▸ by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [indepGtMonoEq (indepIff.1 (shiftMod hA 6)).2.2 (indep11 hi 6) (fL' 6) (hq.isCentered _ (affA 6)) (hq.eqv.evalEqU (affA 6))
    ((hG.isCentered _ hIndepIff3).smul _) (smMat7 (hG.eqv.evalEqU hIndepIff3) _) hSpanUnivEqSubmodLoc, isoWithEq, hq.eqv σ _ (affA 6), trivSqZeroExtToRingHom] at proj
  obtain ⟨eqv, base⟩ := eqvEqY (hIndepIff5 6) (smMat11 (isHomMap E₁ E₂ 6) spanUniv_3)
  refine sumA3 eqv hq.eqv (hMono10 6) ?_
  rwa [← hLocEqV2, loc6 (smMat11 _ spanUniv_3), base, boxMidEqL, boxMidEqL _ (T.q j _)]
end OneMod
variable {s : Sc} {T : TowerConstsAux W n s.lam s.srMem} {κ ℓ δ : ℝ} (ok : SrLam (p ^ n) s.lam s.srMem (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : PairComm s (p ^ n) q q')
  {yh : (MSS → ZMod (p ^ n)) → W.M.F} (mid : SubmodSubmodCondCond T j δ yh)
include ok hj mid
omit hp in
theorem distLeLam_8 {E₁ E₂ E₁' E₂' : MSS → ZMod (p ^ n)} {V₁ V₂ : MSS → ℤ} (h₁ : FilterPrimesPrimes s E₁ V₁) (h₂ : FilterPrimesPrimes s E₂ V₂)
    (h₁' : FilterPrimesPrimes s E₁' V₁) (h₂' : FilterPrimesPrimes s E₂' V₂) :
    dist (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) (APF.RMA.box (yh E₁') (s.lamE • T.G j E₂')) ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.binBd.opTgt mid.eqv mid.up h₁.1 h₁'.1 (powBoundAux_59 h₁ h₁')
  rw [ok.lamEq_12] at this
  linarith [distBd (yh E₁) (s.lamE • T.G j E₂) (yh E₁') (s.lamE • T.G j E₂'), distLeLam_3 (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem distLeLam5 {E₁ E₂ : MSS → ZMod (p ^ n)} (h₁ : FilterPrimesPrimes s E₁ (lieLeNorm B.X)) (h₂ : FilterPrimesPrimes s E₂ (lieLeNorm B.Y)) :
    ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧ ∀ E₁' E₂', FilterPrimesPrimes s E₁' (lieLeNorm B.X) → FilterPrimesPrimes s E₂' (lieLeNorm B.Y) →
      dist z (APF.RMA.box (yh E₁') (s.lamE • T.G j E₂')) ≤ 4 * δ + 4 * (s.lam * κ) := by
  have hValEqEq_6 := (B.valE2 sz.two sz.vId2).1
  refine ⟨stabProj (pairV B.X B.Y) (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)), smMat11 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have opTgt := distBd30 (pairV B.X B.Y) (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [isoWithEq, mid.eqv g _ h₁.1, smul_comm g, (T.eqvReflMat j hj.le).eqv g _ h₂.1]
    exact distLeLam_8 ok hj mid (locA7 h₁ hValEqEq_6 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) (locA7 h₂ hValEqEq_6 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add opTgt (distLeLam_8 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem lamLeSubmodZMod : ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
    (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) →
      dist z (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ π →
      radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) →
        dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.valE2 sz.two sz.vId2
  obtain ⟨hSubmodZModEq_3, setoid20, powDvd⟩ := indepIff.1 (sz.smZMod18 B 6)
  have sh := sz.share
  have dimSep := sz.powNonneg
  obtain ⟨hMid_10, hMid_6, hMid_11⟩ := sz.mulEqCard _ hSubmodZModEq_3
  obtain ⟨EsImpl, us, is, psA⟩ := exSmZMod (V := sm2 _ (lieLeNorm (smZMod4 B 6))) powDvd (fun _ _ e => by rw [sm2, sm2, lieLeNorm, lieLeNorm, e]) hMid_6
  obtain ⟨E₀, u₀, p₀⟩ := sz.subMemQ _ setoid20
  obtain ⟨E₂, lamSm, i₂, p₂⟩ := exSmZMod (V := sm2 _ (lieLeNorm B.Y)) is.symm (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) u₀
  replace psA := psA.trans hMid_11
  replace p₂ := p₂.trans p₀
  have hIndep5 : Indep E₂ (pairV EsImpl (smZMod4 B 6)) := indep3 i₂ (smInj _ _)
  set E₁ := isHomMap EsImpl E₂ (-6)
  have hE : LocU (pairV E₁ E₂) := shiftMod (finLI us lamSm (indep2 hIndep5 (smInj _ _)).symm) _
  have powEqDet : isHomMap E₁ E₂ 6 = EsImpl := funext fun ω => by simp [E₁, isHomMap]
  have p₁ := sz.submodLePow B psA p₂
  have hLamSm : FilterPrimesPrimes s E₂ (lieLeNorm B.Y) := ⟨lamSm, by linarith⟩
  have hSubmodZModEq_16 : ∀ v : Fin 3, FilterPrimesPrimes s (isHomMap E₁ E₂ (toNNRealSubm v)) (lieLeNorm (smZMod4 B (toNNRealSubm v))) := fun v =>
    ⟨(indepIff.1 (shiftMod hE _)).1, by linarith [sz.submodLePow_3 B p₁ p₂ (revertNeZeroLe v)]⟩
  obtain ⟨z, sr8, opTgt⟩ := distLeLam5 ok hj B sz mid ⟨(indepIff.1 hE).1, by linarith⟩ hLamSm
  refine ⟨z, sr8, opTgt, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z
  have prA : StabFix (pairV B.X B.Y) u := smLoc hp uXY.1 (fun v => smulMono B sr8 _) _
  set spanUniv_3 := isDnsSm (toNNRealSubm3 s.srMem s.lam) fun v => (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (s.lamE • T.G j E₂)) with hysAux
  have xEqZero : ∀ v : Fin 3, StabFix (pairV E₁ E₂) (APF.RMA.box (yh (isHomMap E₁ E₂ (toNNRealSubm v))) (s.lamE • T.G j E₂)) := fun v =>
    smMatGt (submodMatrix_92 mid hE _) (smMat7 (((T.eqvReflMat j hj.le).eqv.evalEqU lamSm).mono (smInj2 _ _)) _)
  have close : dist spanUniv_3 u ≤ 3 * e := by
    refine (distBd42 hp hE.1 uXY.1 xEqZero (fun v => smulMono B sr8 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (opTgt _ _ (sz.smZLoc B (hSubmodZModEq_16 v)) (sz.locBox B hLamSm (toNNRealSubm v))).trans he
    rwa [← dist_smul (B.g (toNNRealSubm v)), isoWithEq, smul_comm (B.g _), mid.eqv _ _ ((hSubmodZModEq_16 v).1.locA _),
      (T.eqvReflMat j hj.le).eqv _ _ (lamSm.locA _), zId7, zId7, dist_comm] at this
  have close' : dist (stabProj EsImpl spanUniv_3) (stabProj (smZMod4 B 6) u) ≤ 3 * e := by
    rw [← eqvEq hIndep5 (smInj _ _) ((smLoc hp hE.1 xEqZero _).mono
        (zAux (shiftMod2 (smInj2 _ _) (smInj _ _) _) (smInj _ _))),
      ← eqvEq is.symm (smInj2 _ _) (prA.mono (smZMod47 B 6))]
    exact (distBd12 _ _ _).trans close
  have hSurjectiveEqIdeal := (distBd16 _ _).trans (add_le_add hπ close)
  have low := lamSpanUniv_2 ok hp hj mid hE hysAux hSurjectiveEqIdeal (by positivity)
  have high := lamLoc ok hp hj mid hE hysAux hSurjectiveEqIdeal
  rw [powEqDet] at low high
  have dimA : 0 ≤ 2 * s.lam * κ := by have := ok.valueNonneg_39; have := ok.valueNonneg_49; positivity
  have main := distLeAdd_16 (T.hLt2 j hj) (T.diagonalLePow j hj) us (smMat11 EsImpl spanUniv_3) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right dimA))
    ((add_le_add_left ((distBd16 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.hLamBd j hj _ us).trans hQ)
  have last := (ok.binBd.distLeMul2 (T.hLt2 j hj).eqv (T.diagonalLePow j hj) us hat.1
    (powBoundAux_59 ⟨us, psA.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.lamBd5 ok.valueNonneg_49)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (stabProj EsImpl spanUniv_3) _ ▸ close') main last)
end APF.ResGeo.ShareSmul
end
end
/- P.M37473 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ShareSmul
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ : Type} [W.IsDense]
private theorem lamBound_31 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ x : ℝ,
    x ≤ c * s.t * s.erA (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erA b * s.lam := by
  filter_upwards [powBdA19 c 1 (2 * b), antitoneBd, cLeLam 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.erA b ^ 2 = s.erA (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem distLePolyIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)), ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z (APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E)) ≤ 1) ∧
      (radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        sm7 T j (s.erA a' * s.lam) (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_9 h₀, arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, lamBd2, lamBound_31 40 (a' + 1), powBdA19 3 0 a',
    oneLeLam_2 (a' + 1), oneLeLam_2 (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, htlAux, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimA] at opTgt main
  refine ⟨z, sr8, fun E hE => (opTgt E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.erA (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ (B : Box (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (s.logLeRk2 n C₀ 1)) (δ : ℝ) (yh), SubmodSubmodCondCond T j δ yh →
    ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) → dist z (APF.RMA.box (yh E₁) (s.lamE • T.G j E₂)) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erA a * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.erA a * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) ≤ s.erA a * s.lam →
        ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) → dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) (T.q j E) ≤ s.erA a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_9 h₀, arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, lamBd2, lamBound_31 320 b, lamBound_31 572 c, powBdA19 17 0 a',
    oneLeLam_2 (2 * b + 1 + 1), antitoneBd, evalEqDep (2 * √(n + 1))] with
    s hp ok sz ⟨ht, htlAux, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := lamLeSubmodZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimA] at opTgt main
  refine ⟨z, sr8, fun E₁ E₂ h₁ h₂ => (opTgt E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.erA (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.erA b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmod_2 : s.erA b * s.lam ≤ s.erA c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivEq : s.erA b * s.lam ≤ s.lam * s.t := by
    have : s.erA b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.erA b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.erA b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.erA b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightEq_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightEq_24
  linarith
end APF.ResGeo
end
end
/- P.M98400 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Data
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {hc : Function.Injective fun i => ((toNNRealSubm i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinFm.IntStep (z v) ρ}
end Data
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinFm.IntStep (z v) ρ) (fin : ∀ v, A.IsFinGenerated (z v))
end Exact
theorem smBd4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [cBd 7] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem exArSubIff (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [sumLeD hA h₀ (c + 2), smBd4 h₀, cLeLam 18, cLeLam (6 + 6 * C), cBd 3, antitoneBd]
    with s fib idealLeOne hl hContAt hJA ⟨_, _, _, anti⟩ y R D hy hR hD
  have midFrame : 0 ≤ R := (valNN _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one midFrame]
  choose z fin cellA ht opTgt mean using fun v => (hy v).inlBd hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinFm.IntStep (z v) ρ := fun v => suppMonomialIff.1 (cellA v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMem3 := finLeSum2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injGtMat z ρ int fin
  have spanUniv_33 : |(E.rHBd (atTopElim (6, 1))).mom1| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaxIffAlgMap hA (AGG.imSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMem3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, opTgt v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJA 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubset, e⟩ := finE p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1))).negShift) (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1)))) ≤ 6 :=
      (distBd3 _ _ _).trans ((dist7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubset).trans (anti (Nat.zero_le _))
    have h₃ := distBd19 p.1 (injGtCl (idealLeOne p)) (fun v => A.reduceFil p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFil p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFil p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFil p.1 (y v)) _).trans (by linarith [distBd3 p.1 (z v) (y v), opTgt v])
    rw [e, Sc.tiA, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end APF.ResGeo.Lift
end
end
/- P.M07574 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Shadow
theorem distLeMulNNRealLe {K : Type} [Field K] {W : GsGeo K} {Γ : Type} (Z : MSS → Γ) (u : W.M.F) :
    radius (stabProj Z u) ≤ radius u := by
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have := (CAT0.lipschitzProj cc).dist_le_mul u 0
  rwa [CAT0.projEqX cc (smMatCl Z).1.zero, NNReal.coe_one, one_mul] at this
theorem lamBound_21 {s : Sc} (h : 0 ≤ s.lam) : (toNNRealSubm3 s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.srMem := sq_nonneg _
  rw [toNNRealSubm3, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
theorem exSubIffIsRat (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MAI) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (smSz I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (smSz I)) + 8 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (APF.RMA.box (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6)
          (θ • negFil (A.res p.1) I)) ≤ ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, powEqDet⟩ := exArSubIff hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := subIffLeIsRat hA (c + 3)
  obtain ⟨C₃, box⟩ := isRatBd hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [powEqDet, neg, box, cLeLam 18, evalE9 1 2, lamBd 2 m, cBd 2, lamBd4 2 1 (c + 1), lamBd4 2 0 c,
    antitoneBd] with s powEqDet neg box hl tendstoGtCoeff hm hJA hMulLeNonnegRight4 hMulLeNonnegRight3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : ∀ a, s.tiA a ≤ 1 := fun a => by simpa [Sc.tiA] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have ideal4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJA hJA (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (rkEqSm (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hDistEqBy_7 : dist (θ • n₀) (θ • negFil A.toGsGeo I) ≤ 1 := by
    rw [RMA.distE]
    rw [pow_one] at hMulLeNonnegRight4
    exact le_trans (by gcongr) (hMulLeNonnegRight4.trans (hOneBd28 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, rkEqSm (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, rkEqSm (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, sm67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq : radius (negFil A.toGsGeo I) = √(H (smSz I)) := by
      rw [← (powEqSz (W := A.toGsGeo) I).2, Real.sqrt_sq (valNN _)]
    have hMulLeNonnegLeft8 : radius (θ • negFil A.toGsGeo I) ≤ 2 * s.lam * √(H (smSz I)) := by
      rw [val3, negOneSmulValuationEq]
      gcongr
    have := distBd h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeNonnegLeft8 ⊢
    linarith [dist_triangle w (APF.RMA.box h (θ • n₀)) 0, dist_triangle (θ • n₀) (θ • negFil A.toGsGeo I) 0, hOneBd28 (c + 3)]
  · rw [pow_zero, mul_one] at hMulLeNonnegRight3
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (distBd3 p.1 _ _).trans hDistEqBy_7
    rw [AGG.resE p.1 θ (negFil _ I), res14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBd28 (c + 3)]
end APF.ResGeo.Lift
end
end
/- P.M59184 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ Θ : Type}
theorem distBd17 (x y y' : W.M.F) : dist (APF.RMA.box x y) (APF.RMA.box x y') ≤ dist y y' := by simpa using distBd x y x y'
theorem distBd18 (x x' y : W.M.F) : dist (APF.RMA.box x y) (APF.RMA.box x' y) ≤ dist x x' := by simpa using distBd x y x' y
theorem spanLeCard (x y : W.M.F) : radius (APF.RMA.box x y) ≤ radius x + radius y := by simpa [radius] using distBd x y 0 0
theorem distBd12 (Z : MSS → Γ) (u u' : W.M.F) : dist (stabProj Z u) (stabProj Z u') ≤ dist u u' := by
  simpa [stabProj] using (CAT0.lipschitzProj (mulFixPoints2 Z)).dist_le_mul u u'
theorem smMat11 (Z : MSS → Γ) (u : W.M.F) : StabFix Z (stabProj Z u) := CAT0.projMem (mulFixPoints2 Z) u
theorem uId4 {Z : MSS → Γ} {u : W.M.F} (h : StabFix Z u) : stabProj Z u = u := CAT0.projEqX (mulFixPoints2 Z) h
theorem distBd16 (u u' : W.M.F) : radius (polyIff u) ≤ radius (polyIff u') + dist u u' := by
  have evalBd : dist (polyIff u) (polyIff u') ≤ dist u u' := by
    simpa [polyIff] using (CAT0.lipschitzProj (clAux2.1.projSmul clAux2.2)).dist_le_mul u u'
  have := dist_triangle (polyIff u) (polyIff u') 0
  unfold radius
  linarith
theorem smMatGt {Z : MSS → Γ} {x y : W.M.F} (hx : StabFix Z x) (hy : StabFix Z y) : StabFix Z (APF.RMA.box x y) :=
  (smMatCl Z).1.box x hx y hy
theorem smMat7 {Z : MSS → Γ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
theorem submodMatrix_33 [Fintype Γ] {x : (MSS → Γ) → W.M.F} (h : Eqv x) {E : MSS → Γ} (hE : LocU E) {Z : MSS → Δ}
    (hZImpl : DetBy E Z) (c : ℝ≥0) : StabFix Z (c • x E) := smMat7 ((h.evalEqU hE).mono hZImpl) c
theorem eqvSmul [Fintype Γ] {x : (MSS → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem resEq {A : MSS → Γ} {B : MSS → Δ} {E : MSS → Θ} (h : Indep B A) (hE : DetBy E A) {u : W.M.F}
    (hu : StabFix (pairV B E) u) : stabProj A u = stabProj E u := mvPNeEval (eqNeIndep h hE) hE hu
theorem distLeMul_14 {s : Sc} (hJA : 2 ≤ s.J) {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : eventProb (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (entF W Z) (entF W Z') ≤ 2 * zilberHeights s := by
  have mulReal := powBd430 hJA
  have binBd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ zilberHeights s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (pairV Z Z') ≤ H (pairV Z' Z) := logBdLe (h'.evalEqZero h) (zAux (smInj2 _ _) (smInj _ _))
  have e₁ := (Real.sqrt_le_sqrt (subLeBinEntropy h h' hN)).trans (binBd _ (valNonneg6 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (subLeBinEntropy h' h hN'))).trans
    (binBd _ (valNonneg6 _) (neCommGt Z Z' ▸ hpr))
  linarith [distadd (W := W) h h']
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (hJA : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : DistSm δ x fun E => ϱ • entF W E)
include hJA hl hx h
end Res
variable [W.IsDense]
theorem indepGtEq {Z : MSS → Γ} {Z' : MSS → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsPolar a) (ha : StabFix Z a)
    (hy : StabFix Z' y) (hb : StabFix Z' b) : (APF.RMA.box a (APF.RMA.box y b)) = (APF.RMA.box y (APF.RMA.box a b)) := by
  rw [boxMidEqL y b, (dist3 h hN ha hb hy).2, boxMidEqL]
end APF.ResGeo.ENNIsDns
end
end
/- P.M19417 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
structure PowSqLe (s : Sc) (n C₀ p : ℕ) : Prop where
  hJBound : 10 ≤ s.J
  hPowBd14 : 2 ≤ s.t
  addBd6 : (n : ℝ) + 1 ≤ s.t
  powBd15 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  powLeRightLeTransLe : 16 * s.lam ^ 2 * zilberHeights s ≤ 1
  hLogBd14 : ∀ k ≤ 2 * n + 51, Real.log (s.logLeRk2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.logLeRk2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p
theorem lamBd11 (c : ℕ) : ∀ᶠ s : Sc in subIff2, s.lam ^ c * zilberHeights s ≤ s.tiA c := by
  filter_upwards [nLeLam c, cBd 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl
theorem subIff12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, PowSqLe s n C₀ p.1 := by
  filter_upwards [cBd 10, lamBd2, evalEqDep (n + 1), evalE9 1 2, lamBd11 3, cLeLam 16, mulLePow2 n (by omega : 1 ≤ C₀),
    evalE9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, evalEqDep ((n + 4) * C₀ + 21)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b : ℝ := (s.algMap n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCM4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have htLeRk : ∀ k, (s.logLeRk2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberHeights s ≤ s.lam * s.lam ^ 2 * zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam ^ 3 * zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
namespace PowSqLe
variable {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p)
include h
theorem powLamLe : 2 ≤ s.J := by linarith [h.hJBound]
theorem lamStrictBd : 0 < s.lam := by linarith [h.hPowBd14, h.powBd15]
theorem lamEqEqLam : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
theorem valNonneg19 : 0 ≤ s.srMem ∧ s.srMem ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.hPowBd14
  exact ⟨by unfold Sc.srMem; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem lamBound_17 : s.lam ≤ hiN s.srMem s.lam ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  have := h.lamStrictBd
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  constructor <;> nlinarith
theorem expBd2 : winMass s.srMem ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem matrixZModEqPow (r : ℕ) : 1 ≤ s.matZMod r ∧ (s.matZMod r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.hPowBd14])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem mulLeOne_3 {ϱ : ℝ} (hLamBd3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberHeights s ≤ 1 := by
  have := valNonneg23 s
  have h1 : 1 ≤ s.lam := by linarith [h.hPowBd14, h.powBd15]
  have : ϱ * zilberHeights s ≤ 2 * s.lam ^ 2 * zilberHeights s := by gcongr; nlinarith
  nlinarith [h.powLeRightLeTransLe, mul_nonneg (sq_nonneg s.lam) (valNonneg23 s)]
theorem logBd27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
theorem logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.logLeRk2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBd14 k hk
theorem addBd22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.hJBound]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJA : 0 < s.J := by linarith [h.hJBound]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJA]; exact h.hJBound)
theorem powBoundAux_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
theorem powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logLeRk2 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.hJBound]))).trans (h.toSubmoduleBound k)
theorem powBoundAux_144 (k : ℕ) : (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.toSubmoduleBound k))
  have := h.powBoundAux_87
  have : 0 < s.J := by linarith [h.hJBound]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end PowSqLe
end APF.ResGeo.ENNIsDns
end
end
/- P.M65529 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
section Defs
variable {K : Type} [Field K] {W : GsGeo K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (MSS → ZMod q) → W.M.F)
def mvPEqDet (X : MSS → ZMod q) (E : MSS → ZMod P) : W.M.F := (APF.RMA.box (ρ • yo (mvPPoly2 X fun ω => -lieLeNorm E ω)) (l • entF W X))
open Classical in
def submodZMod_17 (E : MSS → ZMod P) : W.M.F :=
  if h : ∃ X : MSS → ZMod q, LocU (pairV X E) then stabProj E (mvPEqDet l ρ yo h.choose E) else 0
variable {yo} (hy : Eqv yo) {X : MSS → ZMod q} {E : MSS → ZMod P}
theorem posGt_3 (hu : LocU (pairV X E)) : LocU (mvPPoly2 X fun ω => -lieLeNorm E ω) :=
  let ⟨hX, _, hi⟩ := indepIff.1 hu
  (indep7 hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
include hy
theorem locEq_28 (hu : LocU (pairV X E)) (g : MixRen) : g • mvPEqDet l ρ yo X E = mvPEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPEqDet, isoWithEq, smul_comm, hy g _ (posGt_3 hu), smul_comm, locE g (indepIff.1 hu).1.1]
  rfl
theorem submodMatrix_75 (hu : LocU (pairV X E)) : StabFix (pairV X E) (mvPEqDet l ρ yo X E) :=
  smMatGt (submodMatrix_33 hy (posGt_3 hu) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm (indepIff.1 hu).1 (smInj _ _) l)
theorem submodZModEq_10 (hu : LocU (pairV X E)) : submodZMod_17 l ρ yo E = stabProj E (mvPEqDet l ρ yo X E) := by
  have ex : ∃ X : MSS → ZMod q, LocU (pairV X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (bothA ex.choose_spec hu)
  have mvPolynomialInl : moveVar g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have inlA2 : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [submodZMod_17, dite_eq_left ex, ← smMat11 E _ g inlA2, loc3, locEq_28 l ρ hy ex.choose_spec, mvPolynomialInl, inlA2]
theorem eqvSubmodZMod : Eqv (submodZMod_17 l ρ yo : (MSS → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu := finLI hX hE hi
  rw [submodZModEq_10 l ρ hy hu, loc3, locEq_28 l ρ hy hu, submodZModEq_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locA g)]
theorem submodZModEq_29 [W.IsDense] {Γ : Type} {Z : MSS → Γ} (hu : LocU (pairV X E)) (hi : Indep Z (pairV X E)) {a : W.M.F}
    (hN : IsPolar a) (ha : StabFix Z a) : (APF.RMA.box a (submodZMod_17 l ρ yo E)) = stabProj (pairV Z E) (APF.RMA.box a (mvPEqDet l ρ yo X E)) := by
  rw [distUEq hi (smInj2 _ _) hN ha (submodMatrix_75 l ρ hy hu), submodZModEq_10 l ρ hy hu]
end Defs
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmodZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm
omit [W.IsDense] in
theorem distBound_253 {Δ : Type} {X : MSS → ZMod q} {A : MSS → Δ} {V : MSS → ℤ} {E : MSS → ZMod (p ^ n)} (hX : LocU X)
    (hi : Indep X A) (hV : DetBy V A) (hE : DetBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvPPoly2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep2 hi fun ω ω' e => by simp only [lieLeNorm, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zMod13, sub_self]
  · have h₁ := neZeroSmLe E ω
    have h₂ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]
include hy
theorem submodZModSubmod_3 : DistSm (ρ * δ) (submodZMod_17 l ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) fun E => l • entF W E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨hIndep_11, hIndepEqElim⟩ := indep7 (V := lieLeNorm E₀) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨eAux, hElim_2⟩ := shift sub14 hBddDeg2 (smInjSm E₀)
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set E' := fun ω => E ω + E₀ ω with hEImpl
  have i₀ : Indep E₀ (pairV X E) := indep12 iX hBddDeg2
  have hIndepEq_153 : Indep (mvPPoly2 X (lieLeNorm E₀)) (pairV E' E₀) := indep2 hIndepEqElim (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have i₁ : Indep E₀ (pairV (mvPPoly2 X (lieLeNorm E₀)) E') := indep12 hIndepEq_153 hElim_2
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI hIndep_11 eAux (indep2 hIndepEq_153 (smInj _ _))
  have hLamEqSm := (matH (W := W) eqvAux_53.1).smul l
  have submoduleZMod_2 : StabFix E₀ (l • entF W E₀) := smMat7 (smMat3 eqvAux_53.1) l
  have part : DetBy (pairV E₀ E') (pairV E₀ E) ∧ DetBy (pairV E₀ E) (pairV E₀ E') := by
    refine ⟨by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]), fun ω ω' e => ?_⟩
    simp only [pairV, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [boxMidEqL _ (l • entF W E₀), boxMidEqL _ (l • entF W E₀), submodZModEq_29 l ρ hy p₁ i₁ hLamEqSm submoduleZMod_2, submodZModEq_29 l ρ hy p₀ i₀ hLamEqSm submoduleZMod_2,
    projMonoEq part.1 part.2]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {Y : MSS → ZMod q} {L : MSS → ZMod (p ^ n)}, LocU (pairV Y L) → Indep E₀ (pairV Y L) →
      (APF.RMA.box (l • entF W E₀) (mvPEqDet l ρ yo Y L)) = (APF.RMA.box (ρ • yo (mvPPoly2 Y fun ω => -lieLeNorm L ω)) (l • entF W (pairV E₀ Y))) := fun {Y L} hY hi => by
    rw [mvPEqDet, indepGtEq hi hLamEqSm submoduleZMod_2 (submodMatrix_33 hy (posGt_3 hY) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm (indepIff.1 hY).1 (smInj _ _) l), (entropyindep (indep2 hi (smInj _ _))).1,
      boxE]
  have statement_eq_proof_type : entF W (pairV E₀ (mvPPoly2 X (lieLeNorm E₀))) = entF W (pairV E₀ X) := by
    refine leBdEq (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq_proof_type]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + lieLeNorm E₀ ω) (E := E') hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    (fun ω => by simp [zMod13, hEImpl]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (lieLeNorm E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [neZeroSmLe E ω, neZeroSmLe E₀ ω]
  convert carry using 3
  funext ω
  simp only [mvPPoly2]
  push_cast
  ring
theorem distLeMul_27 {E E' : MSS → ZMod (p ^ n)} (hu : LocU (pairV E E')) :
    dist (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo (isHomMap E E' p))) (APF.RMA.box (ρ • hiN η lam • T.G j E') (submodZMod_17 l ρ yo E)) ≤
      2 * (ρ * δ) := by
  obtain ⟨sub14, eAux, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have fL : DetBy (isHomMap E E' p) (pairV E E') := by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨affA, iL⟩ : LocU (isHomMap E E' p) ∧ Indep (isHomMap E E' p) E' := shift sub14 hBddDeg2 (by (intro ω ω' h; simp [h]))
  have i₀ : Indep E' (pairV X E) := indep12 iX hBddDeg2
  have i₁ : Indep E' (pairV X (isHomMap E E' p)) := indep12 (indep2 iX (zAux fL (smInj2 _ _))) iL
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI eqv51 affA (indep2 iX fL)
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 := ((eqvRefl.isCentered _ eAux).smul (hiN η lam)).smul ρ
  have sg16 : StabFix E' (ρ • hiN η lam • T.G j E') := smMat7 (submodMatrix_33 eqvRefl.eqv eAux (smInjSm _) _) ρ
  have part : DetBy (pairV E' E) (pairV E' (isHomMap E E' p)) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, isHomMap] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [submodZModEq_29 l ρ hy p₁ i₁ real41 sg16, submodZModEq_29 l ρ hy p₀ i₀ real41 sg16,
    projMonoEq (Z := pairV E' (isHomMap E E' p)) (Z' := pairV E' E) (by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {L : MSS → ZMod (p ^ n)}, LocU (pairV X L) → Indep E' (pairV X L) →
      (APF.RMA.box (ρ • hiN η lam • T.G j E') (mvPEqDet l ρ yo X L)) =
        (APF.RMA.box (ρ • (APF.RMA.box (yo (mvPPoly2 X fun ω => -lieLeNorm L ω)) (hiN η lam • T.G j E'))) (l • entF W X)) := fun {L} hL hi => by
    rw [mvPEqDet, (dist3 hi real41 sg16 (submodMatrix_33 hy (posGt_3 hL) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) ρ)
      (submodMatrix_33 eqvSm eqv51 (smInj _ _) l)).2, boxE, boxMidEqL (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨lamSm, i₂⟩ := indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hValEqValIff subtypeRange (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have two := hP.two _ E' (finLI hValEqValIff eAux (indep2 subtypeRange (smInj2 _ _)))
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + p * lieLeNorm E' ω) (E := isHomMap E E' p) lamSm i₂ (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])) fL
    (fun ω => by simp [zMod13, isHomMap]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (p : ℝ) * (lieLeNorm E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast qBd3 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lieLeNorm E' ω : ℝ) := mul_nonneg (by positivity) (neZeroSmLe E' ω)
      push_cast
      constructor <;> linarith [neZeroSmLe E ω]
  rw [show (mvPPoly2 (mvPPoly2 (mvPPoly2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) fun ω => lieLeNorm E ω + p * lieLeNorm E' ω - lieLeNorm (isHomMap E E' p) ω) =
    mvPPoly2 X fun ω => -lieLeNorm (isHomMap E E' p) ω from funext fun ω => by simp only [mvPPoly2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((distBd18 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)
end APF.ResGeo.ENNIsDns
end
end
/- P.M91534 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
theorem high {lam η : ℝ} {T : TowerConstsAux W n lam η} {yh : (MSS → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : DistSm δ₁ yh fun E => lam.toNNReal • entF W E)
    (mapsToE : ∀ E E', LocU (pairV E E') → dist (APF.RMA.box (c • T.G j E') (yh (isHomMap E E' p))) (APF.RMA.box (c • T.G j E') (yh E)) ≤ δ₂)
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (lam.toNNReal • entF W E) (c • T.G j E')) ≤ D)
    (hν : ∀ E, LocU E → radius (polyIff (yh E)) ≤ ν) :
    DistSm (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨schemeIdealSheafData_4, hZMod_27, hZMod_26⟩ := isRatLeSqrt (ZMod (p ^ n)) hu.1
  obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (p ^ n)) (hu.1.evalEqZero hZMod_27.1)
  have i₀ : Indep E₀ schemeIdealSheafData_4 := (indep2 hZMod_26 (smInj2 _ _)).symm
  have fL : ∀ A B : MSS → ZMod (p ^ n), DetBy (isHomMap A B p) (pairV A B) := fun A B => by unfold isHomMap; (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])
  obtain ⟨eA2, hIndepShift⟩ : LocU (isHomMap E₀ schemeIdealSheafData_4 p) ∧ Indep (isHomMap E₀ schemeIdealSheafData_4 p) schemeIdealSheafData_4 := shift eqvAux_53 i₀ (by (intro ω ω' h; simp [h]))
  set l := lam.toNNReal
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 : ∀ {L}, LocU L → IsPolar (c • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul c
  have sg16 : ∀ {L}, LocU L → StabFix L (c • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) c
  have submoduleZMod_2 : StabFix (isHomMap E₀ schemeIdealSheafData_4 p) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) := smMat7 (smMat3 eA2.1) l
  set x := (APF.RMA.box (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) (c • T.G j schemeIdealSheafData_4)) with hx
  have fx : StabFix (pairV E₀ schemeIdealSheafData_4) x := smMatGt (submoduleZMod_2.mono (fL _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
  have casesZero : IsPolar x := (polyIffMat hIndepShift ((matH eA2.1).smul l) submoduleZMod_2 (sg16 hZMod_27)).2 (real41 hZMod_27)
  have Gcd2 : stabProj E₀ x = l • T.f j E₀ := T.lam13 j hj c hc E₀ schemeIdealSheafData_4 (finLI eqvAux_53 hZMod_27 i₀)
  have step : ∀ {A A' : MSS → ZMod (p ^ n)}, LocU A → LocU A' → Indep A (pairV E₀ schemeIdealSheafData_4) →
      Indep A' (pairV (pairV A E₀) schemeIdealSheafData_4) →
      dist (stabProj (pairV E₀ A) (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh A)) x)) (APF.RMA.box (yh A) (l • T.f j E₀)) ≤ √(2 * D * ν) ∧
      (APF.RMA.box (APF.RMA.box (c • T.G j A') (yh (isHomMap A A' p))) x) =
        (APF.RMA.box (APF.RMA.box (c • T.G j A') (c • T.G j schemeIdealSheafData_4)) (APF.RMA.box (yh (isHomMap A A' p)) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)))) ∧
      LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) := fun {A A'} powMemMem hNegNeZero iA hIndep7 => by
    have xEqZero : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) (yh A) := (hy.evalEqU powMemMem).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    have fx' : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) x := fx.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    obtain ⟨affA, iL⟩ : LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) ∧ Indep (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) (pairV A' schemeIdealSheafData_4) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * schemeIdealSheafData_4 ω))
        (finLI powMemMem eqvAux_53 (indep2 iA (smInj _ _))) (hIndep7.elimA (iA.elimA i₀).1).2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
    refine ⟨?_, ?_, affA⟩
    · rw [← (dist3 hIndep7 (real41 hNegNeZero) (sg16 hNegNeZero) xEqZero fx').2,
        projMatEq hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (real41 hNegNeZero) (sg16 hNegNeZero) (smMatGt xEqZero fx'), boxMidEqL (yh A), boxMidEqL (yh A), ← Gcd2]
      have := distLeMul17 iA.symm (smInj _ _) (smInjSm A) fx (hy.evalEqU powMemMem) casesZero
        (Gcd2 ▸ ((T.eqvInd j hj).isCentered _ eqvAux_53).smul l) (hD _ _ eA2 hZMod_27) ((uId4 (hy.evalEqU powMemMem)).symm ▸ hν A powMemMem)
      rwa [uId4 (hy.evalEqU powMemMem)] at this
    · rw [hx, boxMidEqL (l • entF W _)]
      exact (dist2 iL.symm (real41 hNegNeZero) (real41 hZMod_27)
        ((polyIffMat (indep2 hIndep7 (smInj2 _ _)) (real41 hNegNeZero) (sg16 hNegNeZero) (sg16 hZMod_27)).2 (real41 hZMod_27))
        ((sg16 hNegNeZero).mono (smInj _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
        ((hy.evalEqU (indepIff.1 affA).1).mono (smInj _ _)) (submoduleZMod_2.mono (smInj2 _ _))).2.2
  have hIndepEq_15 : Indep E (pairV E₀ schemeIdealSheafData_4) := ((indep2 hZMod_26 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]) : DetBy (pairV E₀ E) (pairV E E₀))).elimA
    hBddDeg2.symm).1.symm.mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨powMemMem, iA⟩ := shift sub14 hIndepEq_15 (smInj _ _)
  obtain ⟨hNegNeZero, hIndep7⟩ := shift eAux hElim_2 (smInj2 _ _)
  obtain ⟨a₀, b₀, affA⟩ := step sub14 eAux hIndepEq_15 hElim_2
  obtain ⟨a₁, b₁, -⟩ := step powMemMem hNegNeZero iA (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))
  have hIndepEq_35 := (distBd18 _ _ x).trans (mapsToE E E' (finLI sub14 eAux (indep2 hElim_2 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have hIndepEq_41 := (distBd18 _ _ x).trans (mapsToE _ _ (finLI powMemMem hNegNeZero (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))).symm))
  have flat := T.hLe_15 j hj.le _ _ (finLI eAux hZMod_27 (indep2 hElim_2 (smInj2 _ _)))
  rw [b₀] at hIndepEq_35
  rw [b₁, ← boxE, flat, boxE, show isHomMap (fun ω => E ω + E₀ ω) (fun ω => E' ω + schemeIdealSheafData_4 ω) p =
    fun ω => isHomMap E E' p ω + isHomMap E₀ schemeIdealSheafData_4 p ω from funext fun ω => by simp only [isHomMap]; ring] at hIndepEq_41
  have mid := (distBd17 (APF.RMA.box (c • T.G j E') (c • T.G j schemeIdealSheafData_4)) _ _).trans (up _ _ affA)
  have exMatFull := (distBd12 (pairV E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le hIndepEq_41) mid) hIndepEq_35))
  have part : DetBy (pairV E₀ E) (pairV E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [projMonoEq (Z' := pairV E₀ E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ exMatFull) a₀).trans_eq (by ring))
variable {s : Sc} {C₀ : ℕ} (h : PowSqLe s n C₀ p) {T : TowerConstsAux W n s.lam s.srMem} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo) {ρ : ℝ≥0}
include h hS
theorem low (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius (APF.RMA.box (ρ • T.q j E) (s.lamE • entF W E')) ≤ D)
    (hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submodZMod_17 s.lamE ρ yo E)) ≤ ν) :
    DistSm (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamE • T.G (j + 1) E) (submodZMod_17 s.lamE ρ yo) :=
    fun E' E hu => by
  obtain ⟨eAux, sub14, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepEq_74 := finLI eqv51 sub14 (indep2 iX (smInj2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eAux.1.evalEqZero hIndepEq_74.1)
  have eqvRefl := T.hLt2 j hj
  have hValEqValIff := posGt_3 hIndepEq_74
  set arRoth := mvPPoly2 X fun ω => -lieLeNorm E ω with hAlgebraMapCoeff
  have fWImpl : DetBy arRoth (pairV X E) := by rw [hAlgebraMapCoeff]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have step : ∀ {B₁ A : MSS → ZMod (p ^ n)}, LocU (pairV B₁ A) → Indep (pairV B₁ A) (pairV X E) →
      dist (stabProj (pairV A E) (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)))
        (APF.RMA.box (s.lamE • T.G (j + 1) A) (submodZMod_17 s.lamE ρ yo E)) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (APF.RMA.box (APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)) (mvPEqDet s.lamE ρ yo X E)) =
        (APF.RMA.box (ρ • (APF.RMA.box (T.q j B₁) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => A ω + B₁ ω) X))) := fun {B₁ A} hProdEq_3 mvPolyAux_1032 => by
    obtain ⟨hIndepIff_23, powMemMem, i₁⟩ := indepIff.1 hProdEq_3
    obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem i₁.symm (smInjSm B₁)
    have instValSubrMax := (eqvRefl.isCentered _ hIndepIff_23).smul ρ
    have hLamEqSm := (matH (W := W) uS.1).smul s.lamE
    have algMap5 : StabFix (pairV B₁ A) (ρ • T.q j B₁) := submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInj _ _) ρ
    have submoduleZMod_2 : StabFix (pairV B₁ A) (s.lamE • entF W fun ω => A ω + B₁ ω) := submodMatrix_33 eqvSm uS (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) _
    have casesZero := (polyIffMat algebraMapIdeal.symm instValSubrMax (submodMatrix_33 eqvRefl.eqv hIndepIff_23 (smInjSm _) ρ) (smMat7 (smMat3 uS.1) s.lamE)).2 hLamEqSm
    constructor
    · have e := add17 (eqvSmul eqvRefl.eqv ρ) s.lamE (finLI powMemMem hIndepIff_23 i₁.symm)
      obtain ⟨n₄, rat4⟩ := T.hLamGt j hj ρ hρ A powMemMem
      have e' := submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_74
      have := distLeMul17 mvPolyAux_1032 (smInj2 _ _) (smInj2 _ _) (smMatGt algMap5 submoduleZMod_2) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_74) casesZero (e ▸ n₄)
        (hD _ _ hIndepIff_23 uS) (e' ▸ hν E sub14)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((distBd18 _ _ _).trans (Real.le_sqrt_of_sq_le rat4)))
    · rw [mvPEqDet, ← (dist2 mvPolyAux_1032 instValSubrMax hLamEqSm casesZero algMap5 submoduleZMod_2 (submodMatrix_33 hS.eqv hValEqValIff fWImpl ρ)
        (submodMatrix_33 eqvSm eqv51 (smInj _ _) _)).2.2, (entropyindep (mvPolyAux_1032.mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) (smInj _ _))).1, boxE,
        boxE]
  have i₀ : Indep (pairV B E') (pairV X E) := (iMemRules.elimA (iX.elimA hBddDeg2).2).1
  have u₀ := finLI hComapEqHB eAux (indep2 iMemRules (smInj _ _))
  obtain ⟨u₁, i₁⟩ : LocU (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairV X E) :=
    shift (f := fun ω => (sm2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq_proof_type : entF W (pairV (fun ω => (E' ω + E ω) + (B ω + (sm2 _ (lieLeNorm X) ω - E ω))) X) =
      entF W (pairV (fun ω => E' ω + B ω) X) := by
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pairV, Prod.mk.injEq, sm2, lieLeNorm] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : DetBy (pairV E' E) (pairV (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hIndepEq_53 : Indep B arRoth := indep2 iMemRules (zA2 fWImpl (smInj2 _ _))
  have degEv := hS.degEv arRoth hValEqValIff B hComapEqHB hIndepEq_53
  have wrap := (smLePow eqv51 (V := fun ω => -lieLeNorm E ω) (indep2 iX (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBd E ω).trans realAux_31
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepEq_53 (by (intro ω ω' h; simp [h]))).1
    ((mesSmLe fun ω hNeA hw => hNeA (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zMod13] at this
      rw [sm2, sub_eq_add_neg, ← this, lieLeNorm, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.ncardCard 3, h.ncardCard 4])))
  have exMatFull : dist (APF.RMA.box (ρ • (APF.RMA.box (T.q j (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω))) (yo arRoth)))
      (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X)))
      (APF.RMA.box (ρ • (APF.RMA.box (T.q j B) (yo arRoth))) (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X))) ≤ ρ * (δ + 1) := by
    refine (distBd18 _ _ _).trans ?_
    rw [RMA.distE]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((distBd18 _ _ _).trans dq) degEv).trans ?_)) ρ.coe_nonneg
    linarith [h.mulLeOne_3 h.lamBound_17.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairV E' E) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBd12 _ _ _).trans exMatFull)) a₀).trans_eq (by ring))
theorem distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmodZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MSS → ZMod q} {X' : MSS → ZMod q'} {E : MSS → ZMod (p ^ n)}
    (eqv51 : LocU X) (sub14 : LocU E) (hi : Indep X (pairV E X')) (hat : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabProj X' (APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))) (submodZMod_17 s.lamE ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 (V := lieLeNorm X') eqv51 hi (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEq_49 := finLI hValEqValIff sub14 (indep2 subtypeRange (smInj _ _))
  have xMembership_2 : DetBy X (pairV (mvPPoly2 X (lieLeNorm X')) X') := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e
    simpa [e.2] using e.1
  rw [submodZModEq_10 s.lamE ρ hS.eqv hIndepEq_49, ← resEq subtypeRange (smInj _ _) (submodMatrix_75 s.lamE ρ hS.eqv hIndepEq_49),
    ← resEq subtypeRange (smInj2 _ _) (smMatGt (submodMatrix_33 hS.eqv eqv51 xMembership_2 ρ) (submodMatrix_33 eqvSm hValEqValIff (smInj _ _) _))]
  refine (distBd12 _ _ _).trans ((distBd18 _ _ _).trans ?_)
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : MSS → ℤ := fun ω => if E ω = sm2 _ (lieLeNorm X') ω then lieLeNorm X' ω - lieLeNorm E ω else 0 with hV
  have fVA : DetBy V (pairV E X') := by rw [hV]; (intro ω ω' h; simp only [pairV, lieLeNorm, sm2, Prod.mk.injEq] at h ⊢; simp [h])
  have one := hP.one X V eqv51 (indep2 hi fVA) fun ω => by
    have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₂ := qBd3 X' ω
    have h₃ := neZeroSmLe E ω
    have h₄ := neZeroSmLe X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zMod13, e, sm2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := opTgt h.powLamLe hq hS.eqv hS.up (indep7 eqv51 hi fVA).1 (posGt_3 hIndepEq_49)
    ((mesSmLe fun ω hNeA e => hNeA (by simp only [mvPPoly2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvPPoly2 (mvPPoly2 X (lieLeNorm X')) fun ω => -lieLeNorm E ω)) (yo (mvPPoly2 X V)),
    h.mulLeOne_3 h.lamBound_17.2]
end APF.ResGeo.ENNIsDns
end
end
/- P.M74619 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
omit [NeZero p] in
theorem add56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MSS → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : MSS → Γ} {Q : MSS → Δ} (hu : LocU (pairV E Q)) (hL : LocU L) (hi : Indep (pairV E Q) L) :
    stabProj L (APF.RMA.box (y (fun ω => E ω - L ω)) (l • entF W (pairV E Q))) = shiftProj W l y L := by
  obtain ⟨sub14, subalgebraAux_21, hESubtypeRange⟩ := indepIff.1 hu
  have logMvPoly : Indep Q (pairV E L) := (indep12 hi.symm hESubtypeRange).mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  obtain ⟨uD, frameFrame⟩ := indepGt6 sub14 (indep3 hi (smInj _ _)) (smInjSm L)
  have xEqZero : StabFix (pairV E L) (y fun ω => E ω - L ω) := (hy.evalEqU uD).mono (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h]))
  have evenFm : StabFix (pairV E L) (l • entF W E) := submodMatrix_33 eqvSm sub14 (smInj _ _) l
  have hMulLeQ := (matH (W := W) subalgebraAux_21.1).smul l
  have mvPolynomialEval_2 : StabFix Q (l • entF W Q) := smMat7 (smMat3 subalgebraAux_21.1) l
  rw [(entropyindep hESubtypeRange).1, boxE, boxMidEqL (l • entF W E), ← indepGtEq logMvPoly hMulLeQ mvPolynomialEval_2 xEqZero evenFm,
    projMatEq logMvPoly (smInj2 _ _) hMulLeQ mvPolynomialEval_2 (smMatGt xEqZero evenFm), add17 hy l (finLI hL uD frameFrame.symm)]
  simp
include h
omit [NeZero p] [W.IsDense] in
theorem zModE30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MSS → ZMod q} {E : MSS → ZMod m}
    {Q : MSS → Fin (q / m)} (hX : Loc X) (hu : Loc (pairV E Q))
    (hpr : eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (entF W X) (entF W (pairV E Q)) ≤ 2 * zilberHeights s := by
  have back : DetBy (pairV E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have card2 : E ω = E ω' := by simpa [zMod13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, card2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext card2 (Fin.ext e)
  have univ6 : DetBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairV E Q) := by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h])
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MSS → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leBdEq (zInj X) (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (lieLeNorm X) X), leBdEq back univ6]
  refine distLeMul_14 h.powLamLe (hX.rootConjecture (by (intro ω ω' h; simp only [lieLeNorm, Nat.cast_inj] at h ⊢; simp [h]))) (hu.rootConjecture univ6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairV E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
theorem maxIdealId2 {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBd4 : ρ ≤ s.lam)
    {X' : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqAux : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MSS → ZMod (p ^ n)} (eAux_3 : LocU X₀)
    (hSubmodDistinct_5 : eventProb (fun ω => X₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V)))) (s.lamE • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod (V := sm2 (p ^ n) V) hi.symm (by (intro ω ω' h; simp only [sm2] at h ⊢; simp [h])) eA2
  obtain ⟨E₀, eqvAux_53, hSubmod_22, hSubmodDistinct_4⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iL.symm (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) eAux_3
  replace idealA5 := idealA5.trans hSmNe3
  replace hSubmodDistinct_4 := hSubmodDistinct_4.trans hSubmodDistinct_5
  refine ⟨E₀, ⟨eqvAux_53, hSubmodDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValEqValIff, subtypeRange⟩ := indep7 hX iL.symm (smInj2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := fEqCoeff hle hValEqValIff subtypeRange
  replace split := split.trans (by exact_mod_cast realAux_31)
  have wrap := (smLePow hX hi hm).trans hmqAux
  have hIndepIffEq_10 := (indepIff.1 hESubtypeRange_2).1
  have uD := (indepGt6 hIndepIffEq_10 (hESubtypeRange.mono (smInj _ _) (smInj _ _)) (smInjSm L)).1
  have boundRange : eventProb (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (addBd5 (addBd10 hSubmodDistinct_4 idealA5) (addBd10 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, sm2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zMod13] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvRefl := T.hLt2 j hj
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) eqvAux_53 uD boundRange
  have natStarEqGt := zModE30 (W := W) h hq hValEqValIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := opTgt h.powLamLe h.logBd27 (T.eqvReflMat (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))) with hu
  set u' := (APF.RMA.box (ρ • T.q j (fun ω => E'' ω - L ω)) (s.lamE • entF W (pairV E'' Q))) with hu'
  have e₁ : stabProj (pairV L V) u = stabProj V u := resEq hSubmod_22 (smInj2 _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv eqvAux_53 (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hValEqValIff (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h])) _))
  have e₂ : stabProj (pairV L V) u' = stabProj L u' := resEq hESubtypeRange (smInj _ _)
    (smMatGt (submodMatrix_33 eqvRefl.eqv uD (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])) ρ) (submodMatrix_33 eqvSm hESubtypeRange_2 (smInj _ _) _))
  have e₃ : stabProj L u' = shiftProj W s.lamE (fun E' => ρ • T.q j E') L :=
    add56 (eqvSmul eqvRefl.eqv ρ) s.lamE hESubtypeRange_2 affA (indep2 hESubtypeRange (smInj _ _))
  have SubmodIdealCondCond := Real.le_sqrt_of_sq_le (T.hLamGt j hj ρ hρ L affA).2
  have hDistEqBy_26 : dist u u' ≤ 2 := by
    refine (distBd _ _ _ _).trans ?_
    rw [RMA.distE, RMA.distE, h.lamEqEqLam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * zilberHeights s) := by
      refine mul_le_mul hLamBd4 (dq.trans ?_) dist_nonneg h.lamStrictBd.le
      have := h.lamBound_17.2
      have := valNonneg23 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left natStarEqGt h.lamStrictBd.le
    nlinarith [h.powLeRightLeTransLe, h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd]), valNonneg23 s, h.lamStrictBd]
  have mAux_3 : dist (s.lamE • T.G (j + 1) L) (s.lamE • T.G (j + 1) E) ≤ 1 := by
    rw [RMA.distE, h.lamEqEqLam]
    refine (mul_le_mul_of_nonneg_left instLogDetMax h.lamStrictBd.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd])
  have evalBd := (distBd12 (pairV L V) u u').trans hDistEqBy_26
  rw [e₁, e₂, e₃] at evalBd
  linarith [dist_triangle4 (stabProj V u) (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L)
    (s.lamE • T.G (j + 1) E), show dist (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L) ≤ _ from SubmodIdealCondCond]
theorem symNe {x x' : (MSS → ZMod (p ^ n)) → W.M.F} {X Y : MSS → ℤ} {Q : ℤ} {E' L₀ : MSS → ZMod (p ^ n)} (hx : CtrEqv x)
    (hx' : CtrEqv x') (le : Le x (entF W)) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eAux : LocU E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSmNe2 : eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) (APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂))) (x E) ≤ 8 * zilberHeights s := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVA : DetBy (sm2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod hi.symm fVA eA2
  replace idealA5 := idealA5.trans hSmNe3
  obtain ⟨u₁, i₁⟩ := indepGt6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affA (indep3 iL (smInj _ _))
    (by (intro ω ω' h; simp [h]))
  refine ⟨_, E', finLI u₁ eAux i₁, ?_, fun E hE => ?_⟩
  · refine (addBd5 idealA5 hSmNe2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, sm2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomMap], boxMidEqL,
    projMatEq iL.symm (smInj2 _ _) (hx'.isCentered _ eAux) (hx'.eqv.evalEqU eAux) ((hx.eqv.evalEqU affA).mono (smInj _ _))]
  have d₁ := distLeAdd6 h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hi.2.1 fVA idealA5 (by linarith)
  have d₂ := opTgt h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabProj V (x L)) (x E) (x L)]
end APF.ResGeo.ENNIsDns
end
end
/- P.M92858 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hS : sm7 T j δ yo)
  (hP : PderivGt T s j δ q' yo)
  (mulEqCard : ∀ Y : MSS → ZMod q', LocU Y →
    ∃ E : MSS → ZMod (p ^ n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard
theorem zModLeDist_2 {Δ : Type} {X₁ : MSS → ZMod q} {A : MSS → Δ} {Z : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ A)
    (hZImpl : DetBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU X ∧ LocU E ∧ Indep X (pairV E A) ∧ Indep E (pairV X₁ A) ∧
      dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
        (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))) ≤ 3 * δ + 1 ∧
      dist (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E)) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, dist12, distLeMul2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBddDeg2, hMap_81⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm Y)) iY (by (intro ω ω' h; simp only [lieLeNorm, sm2] at h ⊢; simp [h])) dist12
  have hat := hMap_81.trans distLeMul2
  have hIndepEqElim_2 : Indep X₁ (pairV (pairV E Y) A) := (hBddDeg2.elimA hi).2
  obtain ⟨eqv51, iX⟩ := indep7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by (intro ω ω' h; simp only [pairV, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  set X := mvPPoly2 X₁ fun ω => -(p * lieLeNorm Y ω) with hAlgEqEval
  have hIndepEq_32 : Indep Y A := indep2 iY (smInj2 _ _)
  have hIndepEq_25 : Indep E (pairV X₁ A) := indep3 hBddDeg2 (smInj _ _)
  obtain ⟨hIndep_17, -⟩ := indep7 hY hIndepEq_32 hZImpl
  obtain ⟨hSubmod_9, -⟩ := indep7 hE (indep2 hIndepEq_25 (smInj2 _ _)) hZImpl
  have wrap := (smLePow hY (indep2 hIndepEq_32 hZImpl) hm).trans hmqAux
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨-, s3A⟩ := h.ncardCard 3
  have hWrap : DetBy (mvPPoly2 Y Z) (pairV (pairV E Y) A) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e
    simp only [mvPPoly2, e.1.2, hZImpl ω ω' e.2]
  have hByEq_36 : FilterPrimesPrimes s (mvPPoly2 E Z) (lieLeNorm (mvPPoly2 Y Z)) := by
    refine ⟨hSubmod_9, (addBd5 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [sm2, not_not] at h₁ h₂ ⊢
    rw [h₂, mvPPoly2, h₁, Int.cast_add]
  have hIndepEq_41 := hP X (mvPPoly2 Y Z) (mvPPoly2 E Z) (finLI eqv51 hIndep_17 (indep2 iX hWrap)) hByEq_36
  have hIndepEq_35 := hP X Y E (finLI eqv51 hY (indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPPoly2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgEqEval, mvPPoly2]
  rw [back] at hIndepEq_35
  refine ⟨X, E, eqv51, hE, indep2 iX (by (intro ω ω' h; simp only [pairV, Prod.mk.injEq] at h ⊢; simp [h])), hIndepEq_25, ?_, hIndepEq_35⟩
  have u₁ := (indep7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSm := (indep7 (V := fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω) eqv51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := opTgt h.powLamLe hq hS.eqv hS.up u₁ lamSm ((mesSmLe fun ω hNeA hw => hNeA (by
    simp only [mvPPoly2, hAlgEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBd18 (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω))
    (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))
  linarith [dist_triangle (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))]
include hj
theorem distLeAdd_7 {m : ℝ} (hmqAux : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPPoly2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValSubringEqRangeStep : DetBy (fun ω => V ω / p) V := by (intro ω ω' h; simp [h])
  obtain ⟨X, E, -, sub14, -, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep small hmqAux
  have statement_eq_proof_type : T.G j (mvPPoly2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indep7 sub14 (indep2 hBddDeg2 (smInj2 _ _)) hValSubringEqRangeStep).1 sub14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPPoly2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflMat j hj.le
  have cancel := (dist3 hBddDeg2 ((eqvRefl.isCentered E sub14).smul (hiN s.srMem s.lam)) (submodMatrix_33 eqvRefl.eqv sub14 (smInjSm _) _)
    ((hS.eqv.evalEqU (indep7 hX hi (smInjSm V)).1).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, Prod.mk.injEq] at h ⊢; simp [h]))) ((hS.eqv.evalEqU hX).mono (smInj _ _))).1
  rw [← cancel, boxMidEqL _ (yo (mvPPoly2 X₁ V)), boxMidEqL _ (yo X₁)]
  linarith [dist_triangle_right (APF.RMA.box (yo (mvPPoly2 X₁ V)) (hiN s.srMem s.lam • T.G j E)) (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E))
    (APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E))]
theorem distLeAdd_10 (hmqAux : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {E' : MSS → ZMod (p ^ n)}
    (hu : LocU (pairV X₁ E')) : dist (APF.RMA.box (yo (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω))) (hiN s.srMem s.lam • T.G j E'))
      (APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E')) ≤ 4 * δ + 1 := by
  obtain ⟨hX, eAux, hi⟩ := indepIff.1 hu
  have hValSubringEqRangeStep : DetBy (fun ω => -lieLeNorm E' ω) E' := by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h])
  obtain ⟨X, E, eqv51, sub14, iX, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValSubringEqRangeStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBd E' ω) hmqAux
  simp only [mul_neg] at d₁
  set R := hiN s.srMem s.lam
  have eqvRefl := T.eqvReflMat j hj.le
  have hIndepEq_13 : Indep E E' := indep2 hBddDeg2 (smInj2 _ _)
  obtain ⟨uD, frameFrame⟩ := indep7 sub14 hIndepEq_13 hValSubringEqRangeStep
  have real41 : ∀ {L}, LocU L → IsPolar (R • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul R
  have sg16 : ∀ {L}, LocU L → StabFix L (R • T.G j L) := fun hL => submodMatrix_33 eqvRefl.eqv hL (smInjSm _) R
  have flat : (APF.RMA.box (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (R • T.G j E')) := by
    have := T.hLe_15 j hj.le _ _ (finLI uD eAux frameFrame)
    rw [show (fun ω => mvPPoly2 E (fun ω => -lieLeNorm E' ω) ω + E' ω) = E from funext fun ω => by simp [mvPPoly2, zMod13]] at this
    rw [← boxE, ← boxE, this]
  have move : ∀ {X₂ : MSS → ZMod q}, LocU X₂ → Indep E (pairV X₂ E') →
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω))) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) ∧
      (APF.RMA.box (APF.RMA.box (yo X₂) (R • T.G j E)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (APF.RMA.box (yo X₂) (R • T.G j E'))) := fun {X₂} lamSm i₂ => by
    have xEqZero := (hS.eqv.evalEqU lamSm).mono (smInj X₂ E')
    have fb := (sg16 eAux).mono (smInj2 X₂ E')
    have i₃ := (indep7 sub14 i₂ (zA2 hValSubringEqRangeStep (smInj2 _ _))).2
    constructor
    · rw [boxMidEqL (yo X₂), ← (dist3 i₃ (real41 uD) (sg16 uD) xEqZero fb).2, indepGtEq i₃ (real41 uD) (sg16 uD) xEqZero fb, flat,
        indepGtEq i₂ (real41 sub14) (sg16 sub14) xEqZero fb]
    · rw [boxMidEqL (yo X₂), ← (dist3 i₂ (real41 sub14) (sg16 sub14) xEqZero fb).2]
  have u₁ := (indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by (intro ω ω' h; simp only [lieLeNorm] at h ⊢; simp [h]))).1
  have i₁ : Indep E (pairV (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indep2 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))
  have hIndepEqElim : Indep E (pairV X E') := (iX.elimA hIndepEq_13).2
  have e₁ := (distBd18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBd18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqv51 hIndepEqElim).1] at e₁
  rw [(move hX hBddDeg2).2, (move eqv51 hIndepEqElim).2] at e₀
  have fb := (sg16 eAux).mono (smInj2 X₁ E')
  rw [← (dist3 hBddDeg2 (real41 sub14) (sg16 sub14) (smMatGt ((hS.eqv.evalEqU u₁).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, Prod.mk.injEq] at h ⊢; simp [h]))) fb)
    (smMatGt ((hS.eqv.evalEqU hX).mono (smInj _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end APF.ResGeo.ENNIsDns
end
end
/- P.M15416 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
private theorem powBd183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem bLeIsRat2 (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (S : Subgroup MixRen) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projA S v) ≤ 2 * s.tiA c ∧
      EvalGtNcard (2 * s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (projA S (A.reduceFil p.1 v)) ≤ 2 * s.tiA c := by
  obtain ⟨C', hC'⟩ := bLeIsRat3 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', cLeLam 3, antitoneBd] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvAux hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Aux : radius v ≤ R := (hvAux.range.filterLeB A.mass).1
  have small := powBd183 hl ((valNN v).trans hv0Aux) hR low
  have hOneBd28 : s.tiA c ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiA (5 * c + 2) ≤ s.tiA c := anti (by omega)
  obtain ⟨θ, hθ, hPMem2⟩ := EvalGtNcard.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanList (lift7 θ v) N) (projA S v) ^ 2)
    (fun θ p => dist (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Aux hN) (pos c)
    (EvalGtNcard.filterH le_rfl fun p => distLePow S ((resE2 p.1 v).2.trans_le hv0Aux) hN)
  have rat : ∀ i < N, IsRat d (lift7 θ v i) R B := fun i hi => by
    rw [lift7, dite_eq_left hi]
    exact hvAux.g hA _
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMem2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanList (lift7 θ v) N) (projA S v) ≤ s.tiA c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBd28).trans small))
    linarith [dist_triangle w (spanList (lift7 θ v) N) (projA S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFil p.1 w) (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))]
end APF.ResGeo.Lift
end
end
/- P.M28858 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA ResGeo
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {D : DigMod W}
namespace PrSys
variable (S : PrSys D)
variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : MSS → ZMod (p ^ n)}
variable [W.IsDense]
private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
end PrSys
end APF.PPM
end
end
/- P.M22662 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
omit [Fact p.Prime] [NeZero p] in
theorem addLeCard_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNeA : α ≠ γ) (a : σ × Fin n → ℝ≥0)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (η : ℝ) (Λ : Finset ℝ) (𝒥 : ResGeo.ExpSr W n η Λ) (l : ℝ),
      𝒥.SmMod2 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ ResGeo.hiEnd η x ≤ l) → 2 * k + 8 ≤ p →
      Ar5 (limNe 𝒥) (∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) α γ a k
        (η * (n * ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η) + c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := by
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  refine ⟨2 * n * k * (2 + 2 * n + n * ∑ q, a q), fun p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs => ?_⟩
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
end APF.Ultralimits
end
end
/- P.M36861 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.BddDeg
open UFTopUnif
variable {A : AGG} {d : ArakDeg A} {R : UFTopUnif} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, BotCases (p := P) (A.res P) R.n} {κ : ℝ}
theorem filter3 {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendstoFilter.eventually h
theorem powBoundAux_316 :
    ∀ᶠ p in R.filterPrimes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filterPrimesIffPrime]
  filter_upwards [R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA _
  exact ⟨(R.prLePow h hJA).2.1, (R.prLePow h hJA).2.2.1⟩
theorem filterPrimes_6 : ∀ᶠ p in R.filterPrimes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p h hJA
  exact (le_self_pow₀ hJA (by norm_num)).trans h.1
theorem filterPrimesSubringMembership (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.filterPrimes,
    SmOnePt (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) (srMem3 (R.J p.1) (Λ (R.J p.1))) (lePrimes b (R.J p.1)) := by
  filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 hT)] with p subA h
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have := sumMem5 (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (valNonneg19 h.largeAux)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩
  rwa [← (hζ p.2 subA.1 subA.2).2] at this
theorem subringMembershipLePow (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → srMem J * (R.n * zilberHeights J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lePrimes b J : ℝ) ^ 2 / P ≤
      ε * (lePrimes b J : ℝ) ^ 2 := by
  have small := (tendstoSubringMembership.mul (hκ.const_mul (R.n : ℝ))).add ((tendstoGtLog_17 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJA P hP
  have lam := oneLePowLogBoundLe (b := b) h.largeAux
  have ht := h.largeAux
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJA.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith
theorem filterPrimes_5 (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hNeA : α ≠ γ)
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.filterPrimes,
      Ar5 (ζ (R.J p.1) p.2) (zilberHeights (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lePrimes b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := addLeCard_6 hNeA a ha k
  filter_upwards [powBoundAux_316, filterPrimes_6, R.tendstoFilterPrimes.eventually (filter3 (hT.and ((subringMembershipLePow hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p subA hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.matNeZero
  have main := hc p.2 _ _ _ (𝒥 p.2 subA.1 subA.2) (lePrimes b (R.J p.1)) (hζ _ _ _).1 (valNonneg19 h.largeAux).1
    (valNonneg19 h.largeAux).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans logBd17⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 subA.1 subA.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)
theorem zModLePow_3 {z : ℕ → ℝ} (hz : R.FilterLogCond z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, LocU fun ω α => E p α ω) ∧
      ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (ResGeo.sm60 (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E valE2 hE using fun p : ℕ × Nat.Primes => zLeExp (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, valE2, ?_⟩
  have power : ∀ᶠ p in R.filterPrimes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.logA17 p.1) :=
    IdxDiscrete.powLeExp_9 (R := { R with n := R.n + 1 })
  filter_upwards [power, powBoundAux_316, R.tendstoFilterPrimes.eventually (hz.1.and (hz.valNonneg3.and
    (filter3 (eventually_ge_atTop 2))))] with p hp subA ⟨low, h₀, hJA⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans subA.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr
theorem fEq_30 {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJA : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (lePrimes b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendstoGtLog_14.comp hJA).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJA.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le logBd17 (pow_nonneg (Real.log_nonneg one) b) hε.le)
theorem powBoundAux_789 {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb
theorem powBoundAux_856 {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [powBoundAux_789 ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]
section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : smVarieties} {y : ℕ → A.M.F} {suppLeLog : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}
theorem matE54 {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (elimEtaleLam : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (elimEtaleLam i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩
theorem existsErrPrimes (hA : d.NumMap c) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J)) (hz : R.FilterLogCond z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (suppLeLog : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0) (y i) (suppLeLog i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := matE54 (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.IsFinGenerated x.1 ∧ BinFm.IntStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (ResGeo.sm60 (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩) (by
    filter_upwards [filter3 hT, hz.1, high, hz.valNonneg3, filter3 (eventually_ge_atTop 0),
      filter3 (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJA hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [logA17, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.largeAux])).trans low
    obtain ⟨y, suppLeLog, err, hy⟩ := h.exErrLog hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJA)) (ResGeo.sm83 hJA h₀ 0)
    exact ⟨(y, suppLeLog, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩
theorem exceptionalLeHt (hc : 0 ≤ c) (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.FilterLogCond z) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (suppLeLog i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.logLeRk2 z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendstoFilter).mul hz.tendstoGtTop5
  have powLeAdd := (((tendstoGtLog_17 (2 + b + C)).const_mul 2).add
    ((tendstoGtLog_17 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendstoFilter
  have both := main.add powLeAdd
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, filter3 (Real.tendsto_log_atTop.eventually_ge_atTop 3), filter3 (eventually_gt_atTop 0)]
    with i hi ht hJA T
  refine (hi.height T).trans ?_
  have lam := oneLePowLogBoundLe (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lePrimes b (R.J i) : ℝ)
  have sumSm2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl sumSm2).trans_eq ?_
  field_simp
  ring
theorem distEq_20 (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), PrimesSmErr d c b C (R.J i) (zilberHeights (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (suppLeLog i) (err i))
    (polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → MSS → ZMod ((p.2 : ℕ) ^ R.n)} (valE2 : ∀ p, LocU fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.filterPrimes, (eventProb fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
      fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendstoGtLog_14.comp R.tendstoFilter).pow 3).const_mul 2
  have good : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∉ suppLeLog p.1 :=
    R.filterPrimesIffPrime.2 ((R.tendstoIffSqueezeZeroNotMem suppLeLog _ share (h.mono fun i hi => hi.hCardLeLog)).mono fun _ hp _ => hp)
  refine fEq_30 (R.tendstoFilter.comp R.tendstoFilterPrimes) ?_
  filter_upwards [good, hat, powBoundAux_316, R.powBoundAux_58 err (h.mono fun i hi => hi.valueNonneg_13) polyMvP2,
    R.tendstoFilterPrimes.eventually (h.and (filter3 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((logLePow_6 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat subA small ⟨sum, ht, range, hJA⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 subA.1 subA.2 good _ (valE2 p) hat).trans (powBoundAux_856 ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.valueNonneg_13 p.2
        gcongr
    _ = 1 := by field_simp
theorem exliftA (hA : d.NumMap c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, PrimesResErr d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => zilberHeights J (Λ J) / (lePrimes b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.FilterLogCond z) (j : Fin R.n) :
    ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R (fun i => lePrimes b (R.J i)) y ∧
      ultralimit R.U (fun i => d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧
      R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes]
        fun p => (lePrimes b (R.J p.1) : ℝ) := by
  have largeAux := filter3 (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, suppLeLog, err, fin, sum⟩ := existsErrPrimes hA hT hz j
  obtain ⟨g, lim, bound⟩ := exceptionalLeHt hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.logLeRk2 z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lePrimes b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [largeAux, filter3 (eventually_gt_atTop 0)] with i ht hJA
    exact mul_pos (pow_pos (one_pos.trans_le (oneLePowLogBoundLe ht)) 2) hJA
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have hPowEqBy_674 : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.valNonneg4 (fin i).1) h₀.le)).trans_le (hi.trans le)
  have polyMvP2 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, largeAux, filter3 (eventually_ge_atTop K), filter3 (eventually_ge_atTop 1),
      filter3 (logLePow_6 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJA lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lePrimes b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (logBound_87 ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lePrimes b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.valNonneg4 (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
  obtain ⟨E, valE2, hat⟩ := zModLePow_3 hz
  refine ⟨fun i => ResGeo.sm60 (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendstoTendstoGt R.U hPowEqBy_674) lim height, ⟨.of_forall valE2, ?_⟩,
    distEq_20 hb sum polyMvP2 valE2 hat⟩
  · exact monoValueNonneg_4 (fun i => loc9 _) hz
      (zeroGt.mono' (.of_forall fun _ => valNonneg27 _ _) (hz.valNonneg3.mono fun _ => mesNonpos))
  · refine .of_bound' ?_
    filter_upwards [largeAux, filter3 (logLePow_6 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine fEq_30 R.tendstoFilter ?_
    filter_upwards [sum, largeAux] with i hi ht
    linarith [hi.mean, powBoundAux_789 ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [hPowEqBy_674, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine IdxDiscrete.fEq_5 (isBigO_refl _ _) (fun _ => IdxDiscrete.valNonneg6 _) ?_
    filter_upwards [hat, R.tendstoFilterPrimes.eventually (filter3 (eventually_ge_atTop 1))] with p hp hJA
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJA) (by norm_num))
end Lift
end APF.Ultralimits.BddDeg
end
end
