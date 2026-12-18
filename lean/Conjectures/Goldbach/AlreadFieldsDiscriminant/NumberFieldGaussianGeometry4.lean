import Conjectures.Goldbach.AlreadFieldsDiscriminant.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbc
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldGaussianGeometry2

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

/- P.M14952 -/
/- 研究高度估计所需的辅助条件。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 逐点验证PrNeZero13。 -/
theorem zModLoc_2 : PrNeZero13 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hUNotMemP, hEvalDistinctEqPull⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : MSS → ZMod (p ^ j) := fun ω => (P ω).1
  set E : MSS → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pairV A E = P := rfl
  rw [← hP] at hUNotMemP hEvalDistinctEqPull
  refine sumA3 hr.eqv hY.1 hUNotMemP ?_
  obtain ⟨powMemMem, sub14, hIndepIff_32⟩ := indepIff.1 hUNotMemP
  have iA : Indep A (pairV E Z) := indepGt2 hIndepIff_32 hEvalDistinctEqPull
  have evenFm : DetBy E (pairV E Z) := ENNIsDns.smInj _ _
  have hValRingEqRangeStep : DetBy Z (pairV E Z) := ENNIsDns.smInj2 _ _
  set X : MSS → ZMod Q := x ∘ Z with hX
  set arRoth : MSS → ZMod Q := mvPPoly2 X (lieLeNorm E) with hAlgebraMapCoeff
  set F : W.M.F := l • entF W arRoth with hF
  have hArithRothEq_3 : DetBy arRoth (pairV E Z) := fun ω ω' h => by
    simp only [pairV, Prod.mk.injEq] at h
    simp [hAlgebraMapCoeff, hX, mvPPoly2, lieLeNorm, h.1, h.2]
  have fa : StabFix (pairV E Z) a := hS.fix.mono hValRingEqRangeStep
  have submoduleZMod_2 : StabFix (pairV E Z) F := smMat7 ((smMat3 ((sub14.1.evalEqZero hS.loc).rootConjecture hArithRothEq_3)).mono hArithRothEq_3) l
  have prA : StabFix (pairV E Z) ((APF.RMA.box (a) (F))) := smMatGt fa submoduleZMod_2
  have hYE : Y E = stabProj E ((APF.RMA.box (a) (F))) := by
    rw [hY.2 E sub14 (ENNIsDns.indep3 hEvalDistinctEqPull (ENNIsDns.smInj2 A E)), eqvIndep]
    refine projMonoEq (fun ω ω' h => by simp [lieLeNorm, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ENNIsDns.zMod13, ENNIsDns.zMod13] at this
  have proj : ∀ S : MSS → ZMod (p ^ j), LocU S → Indep S (pairV E Z) →
      stabProj (pairV S E) ((APF.RMA.box (r S) (((APF.RMA.box (a) (F)))))) = (APF.RMA.box (r S) (Y E)) := fun S uS algebraMapIdeal => by
    rw [hYE]
    exact distUEq algebraMapIdeal evenFm (hr.isCentered S uS) (hr.eqv.evalEqU uS) prA
  obtain ⟨-, -, -, ⟨diffExp, ht, htJ⟩, hCardEqBy⟩ := hN
  have hJA : 16 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hDivPosEq : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Aux.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hDivPosEq (by linarith) (by norm_num)
  have hPowEqPowLePowOfLeOne_3 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hDivPosEq (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hZModEq_28, hShiftSubmZMod⟩ := ENNIsDns.shift powMemMem iA evenFm
  set Rx : MSS → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with castAddAux_7
  obtain ⟨uD, frameFrame⟩ := ENNIsDns.shift (f := fun ω => -Rx ω) powMemMem iA fun ω ω' h => by
    simp only [pairV, Prod.mk.injEq] at h
    simp [castAddAux_7, h.2]
  set D : MSS → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShiftArithRoth_2, hShiftArithRoth⟩ := ENNIsDns.shift (f := fun ω => κ (arRoth ω)) uD frameFrame fun ω ω' h =>
      congrArg κ (hArithRothEq_3 ω ω' h)
  have wrap : eventProb (fun ω => A ω + E ω ≠ D ω + κ (arRoth ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω = lieLeNorm X ω + lieLeNorm E ω → A ω + E ω = D ω + κ (arRoth ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lieLeNorm, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, castAddAux_7, hAlgebraMapCoeff, hX]
      rw [show ((mvPPoly2 (x ∘ Z) (lieLeNorm E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ENNIsDns.mesSmLe (B := fun ω => lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω ≠ lieLeNorm X ω + lieLeNorm E ω)
      fun ω hNeA hw => hNeA (sub ω hw)).trans ?_
    have iX : Indep X (lieLeNorm E) := ENNIsDns.indep2
        (ENNIsDns.indep3 hEvalDistinctEqPull.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pairV, lieLeNorm] at h ⊢; rw [h.2]
    refine (smLePow hS.valE2 iX (m := m) fun ω => (ENNIsDns.qBd E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJ0Aux.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hDivPosEq 5, pow_nonneg hDivPosEq 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (arRoth ω)) ≤ 1 := by
    refine (distLeBinEnt2 hr.eqv (valIffComap.1 hle) hZModEq_28 hShiftArithRoth_2 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := diffExp.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analyticAtA : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have boundRange := hr.isCentered D uD
  have c2 : (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F))))) = (APF.RMA.box (((APF.RMA.box (r D) (a)))) (F)) := by
    calc (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F))))) = (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (F) (a))))) := by
          rw [boxMidEqL a F]
      _ = (APF.RMA.box (((APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (F)))) (a)) :=
          (dist3 hShiftArithRoth (hr.isCentered _ hShiftArithRoth_2) (hr.eqv.evalEqU hShiftArithRoth_2) submoduleZMod_2 fa).2
      _ = (APF.RMA.box (((APF.RMA.box (r D) (F)))) (a)) := by rw [hF, add10 hr.eqv hle uD
                                  (ENNIsDns.indep2 frameFrame hArithRothEq_3) κ]
      _ = (APF.RMA.box (r D) (((APF.RMA.box (a) (F))))) := by rw [← (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) submoduleZMod_2 fa).2, boxMidEqL F a]
      _ = (APF.RMA.box (((APF.RMA.box (r D) (a)))) (F)) := (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) fa submoduleZMod_2).2
  have c3A : dist ((APF.RMA.box (((APF.RMA.box (r D) (a)))) (F))) ((APF.RMA.box (r A) (((APF.RMA.box (a) (F)))))) ≤ d := by
    rw [(dist3 iA (hr.isCentered A powMemMem) (hr.eqv.evalEqU powMemMem) fa submoduleZMod_2).2]
    refine (distBd17 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, castAddAux_7]
    have := hlo D uD (ENNIsDns.indep2 frameFrame hValRingEqRangeStep)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hZModEq_28 hShiftSubmZMod, ← proj _ powMemMem iA, projMonoEq (Z' := pairV A E) (fun ω ω' h => by
      simp only [pairV, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pairV, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (distBd12 _ _ _).trans ((dist_triangle _
      ((APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F)))))) _).trans ?_)
  have hCardEqGcongr := (distBd17 _ _ ((APF.RMA.box (a) (F)))).trans c1
  rw [c2] at hCardEqGcongr ⊢
  linarith
end Arithmetic.E.DnsEstimates
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Arithmetic.E.DnsEstimates
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero9
/-- 用外延性验证所需的E'存在。 -/
theorem zModEq_161 {N n : ℕ} [NeZero N] {Δ : Type} {E : MSS → Fin n → ZMod N} {Z : MSS → Δ}
    (hE : LocU E)
    (hi : Indep E Z) : ∃ E' : MSS → Fin (n + 1) → ZMod N, LocU E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := isRatLeSqrt (ZMod N) (hE.1.evalEqZero hi.2.1)
  have hFE : Indep F E := hFi.mono (ExpDep.smInjSm F) (ExpDep.smInj E Z)
  have hu : LocU (pairV E F) := indepIff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pairV E F) Z := (hFi.elimA hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (ExpDep.smInjSm Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pairV E F ω), ExpDep.smIndep hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (ExpDep.smInjSm Z), fun ω a => ?_⟩
  simp [e, pairV]
end PrNeZero9
end Arithmetic.E.DnsEstimates
end
end
end

/- 剩余几何中的距离与对数界沿用公共证明。本节转向数域的无穷位与分式理想。 -/
/- P.M74569 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
/-- 由WithLp构造withLpEuclidean。 -/
abbrev withLpEuclidean := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)
/-- 由WithLp.toLp构造mvPDvdEval。 -/
def mvPDvdEval (x : mixedSpace F) (ε : ℝ) : F × F →+ withLpEuclidean F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel
/-- 以求和定义infinitePlaceIsReal_3。 -/
def infinitePlaceIsReal_3 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w :
      {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明范数恒等式。 -/
private theorem euclideanEqInfinitePlace (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
set_option maxHeartbeats 650000 in
/-- 分情形证明normAtPlace的上界。 -/
private theorem normAtPlaceLeEuclidean (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [euclideanEqInfinitePlace]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
/-- 改写后证明范数的上界。 -/
private theorem euclideanBound (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, euclideanEqInfinitePlace, euclideanEqInfinitePlace, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
/-- 改写后证明范数的上界。 -/
private theorem normLeWithLp (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ ∧ ‖v‖ ≤
        ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : withLpEuclidean F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)
/-- 逐步推得乘积的上界。 -/
theorem maxLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤
        ‖mvPDvdEval F x ε (a, b)‖ := by
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ :=
          normAtPlaceLeEuclidean _ w
      _ ≤ _ := (normLeWithLp _ _).2
/-- 改写后证明范数的上界。 -/
private theorem withLpBound {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (hvAux : ‖v'‖ ≤ h * ‖v‖) :
    ‖(WithLp.toLp 2 (u', v') : withLpEuclidean F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : withLpEuclidean F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hvAux 2)
/-- 改写后证明范数的上界。 -/
theorem normLeHouse_4 (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖mvPDvdEval F x ε (c * a, c * b)‖ ≤ house c * ‖mvPDvdEval F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [mvPDvdEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine withLpBound (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact euclideanBound _ _ (house_nonneg c) hc
end Arithmetic.AllDegreesForm
end
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明Algebra.trace恒等式。 -/
private theorem traceEqInfinitePlace (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]
/-- 整理多项式得mixedEmbedding恒等式。 -/
theorem mixedEmbeddingEqTrace (a b : F) :
    infinitePlaceIsReal_3 F (mixedEmbedding F a) (mixedEmbedding F b) =
        ((Algebra.trace ℚ F (a * b) : ℚ) : ℝ) := by
  rw [traceEqInfinitePlace, InfinitePlace.sum_eq_sum_add_sum, infinitePlaceIsReal_3]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
  · rw [InfinitePlace.mult_isReal, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal,
      ← InfinitePlace.embedding_of_isReal_apply w.2 (a * b), map_mul, Complex.ofReal_re]
    push_cast
    ring
  · rw [InfinitePlace.mult_isComplex, mixedEmbedding_apply_isComplex,
        mixedEmbedding_apply_isComplex, map_mul]
    push_cast
    ring
/-- 逐点定义mixedSpaceAux_3。 -/
private def mixedSpaceAux_3 (u : mixedSpace F) : mixedSpace F →ₗ[ℝ] ℝ where
  toFun := infinitePlaceIsReal_3 F u
  map_add' v v' := by
    simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
      Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply,
      Finset.mul_sum, mul_add, Complex.real_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · ring
    · rw [mul_left_comm, Complex.re_ofReal_mul]
      ring
/-- 整理多项式得差恒等式。 -/
private theorem subEq_166 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u - u') v = infinitePlaceIsReal_3 F u v - infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib]
  ring
/-- 逐点验证两项为零。 -/
private theorem zEqZero_5 (z : mixedSpace F) (h : ∀ v, infinitePlaceIsReal_3 F z v = 0) : z = 0 := by
  have hz := h (fun w => z.1 w, fun w => (starRingEnd ℂ) (z.2 w))
  simp only [infinitePlaceIsReal_3, Complex.mul_conj, Complex.ofReal_re] at hz
  have h1 : ∀ w ∈ Finset.univ, 0 ≤ z.1 w * z.1 w := fun w _ => mul_self_nonneg _
  have h2 : ∀ w ∈ Finset.univ, 0 ≤ 2 * Complex.normSq (z.2 w) := fun w _ =>
    mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1) (Finset.sum_nonneg h2)).mp hz
  rw [Finset.sum_eq_zero_iff_of_nonneg h1] at hr
  rw [Finset.sum_eq_zero_iff_of_nonneg h2] at hc
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact mul_self_eq_zero.mp (hr w (Finset.mem_univ w))
  · have := hc w (Finset.mem_univ w)
    rw [mul_eq_zero, Complex.normSq_eq_zero] at this
    exact this.resolve_left two_ne_zero
/-- 用外延性验证所需的α存在。 -/
theorem mixedEmbeddingEqU (u : mixedSpace F)
    (h : ∀ b : 𝓞 F, ∃ m : ℤ, infinitePlaceIsReal_3 F u (mixedEmbedding F (b : F)) = m) :
    ∃ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), mixedEmbedding F α = u := by
  set ω := integralBasis F
  choose m hm using fun i => h (RingOfIntegers.basis F i)
  have hnd := traceForm_nondegenerate ℚ F
  set α : F := ∑ i, (m i : ℚ) • (Algebra.traceForm ℚ F).dualBasis hnd ω i
  have hα : ∀ j, Algebra.trace ℚ F (α * ω j) = m j := by
    intro j
    rw [← Algebra.traceForm_apply, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left]
    rw [Finset.sum_eq_single j (fun x _ hx => by rw [ite_eq_right (Ne.symm hx), smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl, smul_eq_mul, mul_one]
  have hzeroA : mixedSpaceAux_3 (mixedEmbedding F α - u) = 0 := (latticeBasis F).ext fun i => by
    rw [LinearMap.zero_apply, mixedSpaceAux_3, LinearMap.coe_mk, AddHom.coe_mk, subEq_166,
      latticeBasis_apply, mixedEmbeddingEqTrace, hα, integralBasis_apply, hm i]
    push_cast
    exact sub_self _
  have hIsUnitEqMatrix_2 : mixedEmbedding F α = u := sub_eq_zero.mp <| zEqZero_5 _ fun v => by
    simpa [mixedSpaceAux_3] using LinearMap.congr_fun hzeroA v
  refine ⟨α, ?_, hIsUnitEqMatrix_2⟩
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
  obtain ⟨n, hn⟩ := h b
  rw [← hIsUnitEqMatrix_2, mixedEmbeddingEqTrace] at hn
  exact ⟨n, by rw [Algebra.traceForm_apply]; exact_mod_cast hn.symm⟩
end Arithmetic.AllDegreesForm
end
end

/- P.M77580 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 逐点定义mixedSpaceAux_2。 -/
private def mixedSpaceAux_2 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)
/-- 整理多项式得inner恒等式。 -/
private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        infinitePlaceIsReal_3 F (mixedSpaceAux_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceAux_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring
/-- 整理多项式得和式恒等式。 -/
private theorem addEq_440 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u + u') v = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring
/-- 整理多项式得和式恒等式。 -/
private theorem addEq_528 (u v v' : mixedSpace F) :
    infinitePlaceIsReal_3 F u (v + v') = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u v' := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring
/-- 整理多项式得乘积恒等式。 -/
private theorem mulEq_829 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F (c • u) v = c * infinitePlaceIsReal_3 F u v := by
  simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring
/-- 化简后证明乘积恒等式。 -/
private theorem mulEq_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf
omit [NumberField F] in
/-- 逐点验证Function.Injective。 -/
private theorem injectiveMixedSpace : Function.Injective (mixedSpaceAux_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceAux_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this
/-- 化简后证明两项恒等式。 -/
private theorem mulCommEq (u v : mixedSpace F) : infinitePlaceIsReal_3 F u v = infinitePlaceIsReal_3 F v u := by
  simp only [infinitePlaceIsReal_3, mul_comm]
/-- 化简后证明两项为零。 -/
private theorem valueEqZero_698 (u : mixedSpace F) : infinitePlaceIsReal_3 F u 0 = 0 := by
  simp [infinitePlaceIsReal_3]
/-- 改写后证明范数恒等式。 -/
private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 由多项式不等式推出范数的上界。 -/
private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceAux_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [normEqInfinitePlace_4, normEqInfinitePlace_4 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceAux_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
/-- 改写后证明乘积恒等式。 -/
private theorem mulEq_660 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (c • v) = c * infinitePlaceIsReal_3 F u v := by
  rw [mulCommEq, mulEq_829, mulCommEq]
/-- 用反证法证明所需的a存在。 -/
theorem fractionalIdealLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : withLpEuclidean F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖mvPDvdEval F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixedSpaceAux_2 (e y₁)
  set q := mixedSpaceAux_2 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (mvPDvdEval F x ε (a, b)) =
      infinitePlaceIsReal_3 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infinitePlaceIsReal_3 F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : mvPDvdEval F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, innerEqMixedSpace, innerEqMixedSpace]
    change infinitePlaceIsReal_3 F p _ + infinitePlaceIsReal_3 F q _ = _
    simp only [addEq_440, addEq_528, mulEq_829, mulEq_660]
    rw [mulEq_427 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, mvPDvdEval F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixedEmbeddingEqU (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  obtain ⟨β, hβ, integerAux_18⟩ := mixedEmbeddingEqU (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [integerAux_18, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hsizeAux_3 : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0Aux : q = mixedSpaceAux_2 (e 0) := by simp [hq, hα0, mixedSpaceAux_2]; rfl
    have hp0 : p = mixedSpaceAux_2 (e 0) := by simp [hp, hα0, h2, mixedSpaceAux_2]; rfl
    have hy1 : y₁ = 0 := e.injective (injectiveMixedSpace hp0)
    have hy2 : y₂ = 0 := e.injective (injectiveMixedSpace hq0Aux)
    apply hy
    have hyyAux : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyyAux, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsizeAux_3, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := euclideanLeNorm y₁
    have h2 := euclideanLeNorm y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]
end Arithmetic.AllDegreesForm
end
end

/- P.M15145 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由WithLp.toLp构造mixedSpaceAux_4。 -/
private def mixedSpaceAux_4 (x : mixedSpace F) (ε : ℝ) :
    mixedSpace F × mixedSpace F →ₗ[ℝ] withLpEuclidean F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]
/-- 用外延性验证Function.Injective。 -/
private theorem injectiveMixedSpace_2 (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (mixedSpaceAux_4 x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [mixedSpaceAux_4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1Core : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h1Core] at h2'
  exact Prod.ext h1Core (add_right_cancel h2')
/-- 改写后证明属于Submodule.span。 -/
private theorem submIff_53 {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) :
    z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl
/-- 由AddMonoidHom.prodMap构造addMonoidHomProdMap。 -/
private def addMonoidHomProdMap : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom
/-- 改写后证明LinearIndependent。 -/
theorem linearIndependentEqBot (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type}
    (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom
        (mixedEmbedding F).toAddMonoidHom |>.comp addMonoidHomProdMap
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have hZImpl : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((submIff_53 v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod,
        RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (mixedSpaceAux_4 x ε) (LinearMap.ker_eq_bot.mpr (injectiveMixedSpace_2 x hε))
/-- 由submIff_53推出属于Submodule.span。 -/
theorem submIff_33 (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F))
    (z : withLpEuclidean F) :
    z ∈ Submodule.span ℤ (Set.range fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))) ↔
      ∃ p : 𝓞 F × 𝓞 F, mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) = z :=
  submIff_53 v ((mvPDvdEval F x ε).comp addMonoidHomProdMap) z
end Arithmetic.AllDegreesForm
end
end

/- P.M59846 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出判别式至少为一。 -/
theorem oneLeDiscr {x : mixedSpace F} {ε : ℝ} {I : FractionalIdeal (𝓞 F)⁰ F} (hε : 0 < ε)
    (h : InfinitePlaceDiscrCond x ε I) {a b : F} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ 6 / (√|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)) ^ (finrank ℚ F : ℝ)⁻¹ * ‖mvPDvdEval F x
        ε (a, b)‖ := by
  have hI : I ≠ 0 := by
    rintro rfl
    rcases hab with h0 | h0
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 ha)
    · exact h0 ((FractionalIdeal.mem_zero_iff _).1 hb)
  have hN : (0 : ℝ) < (FractionalIdeal.absNorm I : ℚ) := by
    have h1 : (FractionalIdeal.absNorm I : ℚ) ≠ 0 :=
        fun h0 => hI (FractionalIdeal.absNorm_eq_zero_iff.1 h0)
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h1)
  have hD : (0 : ℝ) < √|(discr F : ℝ)| :=
      Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero F))
  set s := √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) with hs_defCore
  have hs : 0 < s := mul_pos hD hN
  obtain ⟨w, hw⟩ := h a ha b hb hab
  set M := max (ε * w a) (mixedEmbedding.normAtPlace w
      (mixedEmbedding F b + x * mixedEmbedding F a) / ε)
  have hM : M ≤ ‖mvPDvdEval F x ε (a, b)‖ := maxLeNorm x hε a b w
  have hM0Aux : 0 ≤ M := le_max_of_le_left (mul_nonneg hε.le (apply_nonneg _ _))
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  have oneLeExpExp : s ^ (finrank ℚ F : ℝ)⁻¹ ≤ 6 * M := by
    calc s ^ (finrank ℚ F : ℝ)⁻¹ ≤ ((6 * M) ^ finrank ℚ F) ^ (finrank ℚ F : ℝ)⁻¹ :=
          Real.rpow_le_rpow hs.le hw (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = 6 * M := Real.pow_rpow_inv_natCast (by positivity) hd
  have hpos : 0 < s ^ (finrank ℚ F : ℝ)⁻¹ := Real.rpow_pos_of_pos hs _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
  linarith
end Arithmetic.AllDegreesForm
end
end

/- P.M34801 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
namespace Arithmetic.AllDegreesForm
open NumberField
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明classNumber。 -/
private theorem classNumberIsPrincipal {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    (I ^ classNumber 𝔽).IsPrincipal := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 𝔽)) := mem_nonZeroDivisors_of_ne_zero hI
  have hpowA : (⟨I ^ classNumber 𝔽, pow_mem hI' _⟩ : nonZeroDivisors (Ideal (𝓞 𝔽))) =
      ⟨I, hI'⟩ ^ classNumber 𝔽 := rfl
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _), hpowA, map_pow]
  exact pow_card_eq_one
/-- 改写后证明所需的h存在。 -/
theorem powEq_101 (ℓ : ℕ) (hℓ : ℓ.Prime) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    ∃ (h M : ℕ) (α β : 𝓞 𝔽) (m : ℤ), 0 < h ∧ a ^ h = α * β ∧ α ∣ (ℓ : 𝓞 𝔽) ^ M ∧ m ≠ 0 ∧
      ¬ (ℓ : ℤ) ∣ m ∧ β ∣ (m : 𝓞 𝔽) := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨k, m, hm, injRingHom⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [injRingHom, mul_zero])
  have hcop : IsCoprime ((ℓ ^ k : ℕ) : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (((hℓ.coprime_iff_not_dvd).mpr hm).pow_left k)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 𝔽) * (ℓ : 𝓞 𝔽) ^ k + (v : 𝓞 𝔽) * (m : 𝓞 𝔽) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 𝔽) huv
    push_cast at this
    exact this
  have hmem : ((ℓ : 𝓞 𝔽) ^ k * (m : 𝓞 𝔽)) ∈ Ideal.span {a} := by
    have := Ideal.absNorm_mem (Ideal.span {a})
    rw [injRingHom] at this
    push_cast at this
    exact this
  set A : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(ℓ : 𝓞 𝔽) ^ k} with hA
  set B : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(m : 𝓞 𝔽)} with hB
  have hAB : A * B = Ideal.span {a} := by
    apply le_antisymm
    · rw [hA, hB, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (ℓ : 𝓞 𝔽) ^ k * a ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h2 : a * (m : 𝓞 𝔽) ∈ A * B :=
        Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have h3 : a = (u : 𝓞 𝔽) * ((ℓ : 𝓞 𝔽) ^ k * a) + (v : 𝓞 𝔽) * (a * (m : 𝓞 𝔽)) := by
        linear_combination (-a) * huv'
      rw [h3]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hADistinct_2 : A ≠ ⊥ := by
    intro h0
    have : a ∈ A := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  have hBDistinct : B ≠ ⊥ := by
    intro h0
    have : a ∈ B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  set h := classNumber 𝔽
  have := classNumberIsPrincipal hADistinct_2
  have := classNumberIsPrincipal hBDistinct
  set α := Submodule.IsPrincipal.generator (A ^ h)
  set β' := Submodule.IsPrincipal.generator (B ^ h)
  have hα : Ideal.span {α} = A ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hβ' : Ideal.span {β'} = B ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hspanA : Ideal.span {α * β'} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hα, hβ', ← mul_pow, hAB,
      Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanA
  refine ⟨h, k * h, α, β' * w, ((m ^ h : ℕ) : ℤ), classNumber_pos 𝔽, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, mul_assoc]
  · rw [← Ideal.mem_span_singleton, hα, pow_mul]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
  · exact_mod_cast pow_ne_zero h hm0
  · rw [Int.natCast_dvd_natCast]
    exact fun hd => hm (hℓ.dvd_of_dvd_pow hd)
  · rw [Units.mul_right_dvd, ← Ideal.mem_span_singleton, hβ']
    push_cast
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
end Arithmetic.AllDegreesForm
end

/- P.M08717 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ S t) = matZ R (matrixAux_109 n t) := by
  ext k i
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp
/-- 用外延性验证乘积恒等式。 -/
theorem mulEq_348 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ]
    (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : funcGtCardEq b (t * s) = funcGtCardEq b t * funcGtCardEq b s := by
  ext k i
  simp only [funcGtCardEq, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]
/-- 用外延性验证和式恒等式。 -/
theorem addEq_293 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S)
    (t t' : Matrix κ ι S) :
    funcGtCardEq b (t + t') = funcGtCardEq b t + funcGtCardEq b t' := by
  ext k i
  simp [funcGtCardEq]
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem selAux (f : κ → ι) : matrixAux_109 n (selA ℤ f) = selA ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, selA, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]
omit [Fintype n] in
/-- 分情形证明matrixAux_109恒等式。 -/
theorem matrixEq_357 [DecidableEq ι] (q : ℤ) : matrixAux_109 n (q • (1 : Matrix ι ι ℤ)) =
    q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixAux_109, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']
/-- 改写后证明b.repr恒等式。 -/
private theorem reprEq_25 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
/-- 用外延性验证funcGtCardEq恒等式。 -/
theorem matrixOfApplyEq {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    funcGtCardEq b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext k i
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← reprEq_25 b_eq]
  rfl
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section mapInf
variable {n ι κ : Type} [Fintype n] [DecidableEq n]
/-- 分情形证明funcGtCardEq恒等式。 -/
private theorem selAux_5 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [funcGtCardEq, selA, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]
end mapInf
namespace ClosedSubMatrixActData
variable {T T' : CSys} {n : Type} [Fintype n] [DecidableEq n] (h : ClosedSubMatrixActData T T' n) {ι κ : Type}
  [Fintype ι] [Fintype κ]
/-- 改写后证明T'.IsPure的等价刻画。 -/
theorem iffUnfoldClosed (S : T'.Sub ι) : T'.IsPure S ↔ T.IsPure (h.e ι S) := by
  unfold CSys.IsPure
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.scale, ← h.scale, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]
/-- 改写后证明T.locRank恒等式。 -/
theorem cardEq_69 (S : T'.Sub ι) : T.locRank (h.e ι S) = Fintype.card n * T'.locRank S := by
  unfold CSys.locRank
  rw [← h.o ι, ← h.scale, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]
include h in
/-- 改写后证明T'.SMSSub。 -/
theorem sgProd {ℓ : ℕ} (hT : T.SMSSub ℓ) : T'.SMSSub ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, matrixEq_357, h.scale]
  exact hT _ ((h.mem S).1 hS) q hq
/-- 改写后证明h.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.directSum S') = (h.e ι S).comap (selA ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').comap (selA ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, (h.e _).map_inf, h.comap, h.comap, selAux, selAux]
/-- 化简后证明h.e恒等式。 -/
theorem submSystemSubEq_3 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [SMS.Sub.nId] using h.o Unit
end ClosedSubMatrixActData
namespace BasisBoundedLatticeHomSubActData
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : FMS.{0} ℚ}
  {N : FMS.{0} 𝔽} (st : BasisBoundedLatticeHomSubActData b M N) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明st.e恒等式。 -/
theorem directSumSubmsEqEquiv (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.directSum S') = (st.e ι S).comap (selA ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').comap (selA ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [SMS.Sub.dirEqComap, map_inf, st.comap, st.comap, selAux_5, selAux_5]
/-- 改写后证明st.e恒等式。 -/
theorem evalDistinctEq_9 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matZ 𝔽 t)) = (st.e ι S).map (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.map, matrixOfApplyEq_2]
/-- 改写后证明st.e恒等式。 -/
theorem comapSubmEq_49 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.comap (matZ 𝔽 t)) = (st.e κ S).comap (matZ ℚ (matrixAux_109 n t)) := by
  rw [st.comap, matrixOfApplyEq_2]
end BasisBoundedLatticeHomSubActData
/-- 用外延性验证S.map恒等式。 -/
theorem matrixEqS_2 {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
    [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [SMS.Sub.arAct14, arAct22, arActEqMap, Submodule.map_smul _ _ _ ha, Submodule.map_id]
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 由h.e构造subAux_84。 -/
def NumberFieldBasisFinrankActData.subAux_84 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.realize ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.realize ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))
namespace NumberFieldBasisFinrankActData
/-- 由h.e推出h.e恒等式。 -/
@[simp] theorem grpOverEq_10 (S : E.B.M.Sub ι) : h.e ι (E.subAux_84 ℓ h ι S) = A.realize ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _
/-- 改写后证明T'.IsPure等条件同时成立。 -/
theorem keyCardEq (S : E.B.M.Sub ι) : T'.IsPure (E.subAux_84 ℓ h ι S) ∧ T'.locRank (E.subAux_84 ℓ h ι S) =
    FMS.rank S := by
  refine ⟨(h.iffUnfoldClosed _).2 (by rw [grpOverEq_10]; exact (A.isPurerank ℓ _).1), ?_⟩
  have key := h.cardEq_69 (E.subAux_84 ℓ h ι S)
  rw [grpOverEq_10, (A.isPurerank ℓ _).2, E.st.logAbs] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm
/-- 改写后证明E.subAux_84恒等式。 -/
theorem directSumSubmsEq_10 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h (ι ⊕ κ) (S.directSum S') = (E.subAux_84 ℓ h ι S).directSum (E.subAux_84 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.directSumSubmsEqEquiv, grpOverEq_10, grpOverEq_10, grpOverEq_10, E.st.directSumSubmsEqEquiv, ← top_inf_eq ((E.st.e ι S).comap _),
    ← InfRows.sel2 (R := ℚ), ← InfRows.sel2 (R := ℚ), A.realize_inf_comap, A.realize_inf_comap,
    show A.realize ℓ ⊤ = _ from (A.grpPrimes2 ℓ).subE2 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [SMS.Sub.iffIffConst]
  intro x hx
  have h1 := (SMS.Sub.comapSmIff2.1 hx.1)
  have h2 := (SMS.Sub.comapSmIff2.1 hx.2)
  rw [SMS.Sub.evalSm3]
  rintro ⟨j | j, m⟩
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact SMS.Sub.evalSm3.1 ((A.isPurerank ℓ (E.st.e κ S')).1.2.1 h2) (j, m)
/-- 改写后证明交恒等式。 -/
theorem comapSubmEq_26 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subAux_84 ℓ h ι (S ⊓ S'.comap (matZ 𝔽 t)) =
        E.subAux_84 ℓ h ι S ⊓ (E.subAux_84 ℓ h κ S').comap t := by
  apply (h.e ι).injective
  rw [grpOverEq_10, map_inf, E.st.comapSubmEq_49, A.realize_inf_comap, map_inf, h.comap, grpOverEq_10, grpOverEq_10]
/-- 改写后证明a.app恒等式。 -/
theorem appEqAct (a : T'.Action (renamingGroup MAI))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.localAct ℓ).app g (h.e ι S))
    (g : renamingGroup MAI) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.subAux_84 ℓ h ι S) =
        E.subAux_84 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, grpOverEq_10, grpOverEq_10, A.localAct_realize, E.act]
/-- 改写后证明维数恒等式。 -/
theorem finrankEq_15 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t)))
        ((E.subAux_84 ℓ h ι S).map t) =
      A.localReal ℓ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.subAux_84 ℓ h κ (S.map (matZ 𝔽 t))) ((E.subAux_84 ℓ h ι S).map t)
  rw [Fintype.card_fin, grpOverEq_10, h.map, grpOverEq_10, E.st.evalDistinctEq_9] at key
  exact key
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : CSys} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 由h.e构造subAux_88。 -/
def subAux_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ :=
  (h.e κ).symm ((h.e ι X).map (funcGtCardEq ω t))
/-- 用外延性验证h.subAux_88恒等式。 -/
theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subAux_88 ω (matZ (𝓞 𝔽) t) X =
    X.map t := by
  have hc : matZ ℤ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) = matrixAux_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subAux_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]
/-- 改写后证明乘积恒等式。 -/
theorem mulEq_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t * s) X = h.subAux_88 ω t (h.subAux_88 ω s X) := by
  rw [subAux_88, subAux_88, subAux_88, OrderIso.apply_symm_apply, SMS.Sub.hIdL, mulEq_348]
/-- 改写后证明并恒等式。 -/
theorem mapSupSubmSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subAux_88 ω t (X ⊔ X') = h.subAux_88 ω t X ⊔ h.subAux_88 ω t X' := by
  rw [subAux_88, subAux_88, subAux_88, (h.e ι).map_sup, SMS.Sub.subSubmodules, (h.e κ).symm.map_sup]
/-- 改写后证明和式的上界。 -/
theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subAux_88 ω (t + t') X ≤ h.subAux_88 ω t X ⊔ h.subAux_88 ω t' X := by
  rw [subAux_88, subAux_88, subAux_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addEq_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SMS.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arAct5]
  exact add_mem (SMS.Sub.iffIffConst.1 le_sup_left (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SMS.Sub.iffIffConst.1 le_sup_right (SMS.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
end ClosedSubMatrixActData
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明h.subAux_88的上界。 -/
theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subAux_88 ω t (E.subAux_84 ℓ h ι S) ≤ E.subAux_84 ℓ h κ (S.map (mvPolyFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subAux_84 ℓ h ι S)).map (funcGtCardEq ω t)) ≤
    (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolyFractionRing t))))
  rw [grpOverEq_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
namespace NumberFieldBasisFinrankActData
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (ℓ : Nat.Primes) {T' : CSys}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))
/-- 用外延性验证E.st.e恒等式。 -/
private theorem matrixEq_519 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matZ ℚ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : mvPolyFractionRing (Matrix.of fun _ _ : Unit => c) =
      (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [mvPolyFractionRing]
  rw [← matrixOfApplyEq E.b_eq, ← E.st.map, ht, matrixEqS_2 hc']
/-- 由key推出A.realize的上界。 -/
private theorem grpOverBound_15 (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) ≤
        A.realize ℓ (E.st.e Unit S) := by
  have key := A.map_realize_le ℓ (funcGtCardEq ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [matrixEq_519 E c hc S] at key
/-- 用外延性验证维数恒等式。 -/
private theorem grpOverEq_23 (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.realize ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
        (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) =
      (A.realize ℓ (E.st.e Unit S)).map (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set CoeffZero := A.realize ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.isPurerank ℓ (E.st.e Unit S)).1
  have hC : CoeffZero ∈ T.C _ := hpure.1
  have hordBound_2 : O ∈ T.C _ := CSys.hSSIdMem
  refine le_antisymm ?_ (le_inf (grpOverBound_15 E ℓ a ha S) (SMS.Sub.monoE _ hpure.2.1))
  set Y := CoeffZero ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_mem_C R O hordBound_2)
  set Z := O ⊓ Y.comap R
  have hZImpl : Z ∈ T.C _ := T.inf_comap_mem_C R O hordBound_2 Y hY
  have algMap154 : Z.map R = Y := by
    rw [SMS.Sub.comapSm2]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := funcGtCardEq ω (Matrix.of fun _ _ : Unit => a')
  have hCardLeR : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matZ (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matZ,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show funcGtCardEq ω _ * funcGtCardEq ω _ = _
    rw [← mulEq_348, e1, matrixOfApplyEq_2, matrixEq_357]
    exact Matrix.ext fun i j => by simp only [matZ, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.scale (padicValInt ℓ q) Z := A.sgProd ℓ Z hZImpl q hq
  have h2 : CoeffZero ⊓ O.map (q • 1) = T.scale (padicValInt ℓ q) CoeffZero := by
    rw [A.sgProd ℓ O hordBound_2 q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ CoeffZero ⊓ O.map (q • 1) := by
    rw [← hCardLeR, ← SMS.Sub.hIdL, ← SMS.Sub.hIdL, algMap154]
    exact le_inf ((SMS.Sub.monoE _ inf_le_left).trans (grpOverBound_15 E ℓ a' hSubtypeDistinct S))
      (SMS.Sub.monoE _ inf_le_right)
  rw [h1, h2] at h3
  rw [← algMap154]
  exact SMS.Sub.monoE _ ((CSys.monotoneA _ hZImpl hC).1 h3)
/-- 用外延性验证T'.rel恒等式。 -/
theorem relEqENNReal_15 (hs : E.PrimesSubCond_9 fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit)
    (ha : a ≠ 0) :
    T'.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [AGG.localReal] at hidx
  rw [matrixEq_519 E a ha S] at hidx
  have hrel := h.rel (E.subAux_84 ℓ h Unit S) (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have hopAux : h.e Unit (h.subAux_88 ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map
          (funcGtCardEq ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [ClosedSubMatrixActData.subAux_88, OrderIso.apply_symm_apply, h.submSystemSubEq_3]
  rw [E.grpOverEq_10, hopAux, ← (A.pl ℓ).T.rel_inf,
    grpOverEq_23 E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * FMS.rank S =
      padicValInt ℓ (Algebra.norm ℤ a) * FMS.rank S / finrank ℚ 𝔽 by
        ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne')
        (ENNReal.natCast_ne_top _)]
  exact hrel
end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
end
end
end

/- P.M92272 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由多项式不等式推出对数的上界。 -/
theorem clogLeExp_2 (d : ℕ) (hd : 2 ≤ d) :
    36 * (((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 1) * Real.exp
        (Real.log (d + d : ℕ) * (1 + Real.log (d + d : ℕ) / 2))) *
      ((d + d : ℕ) : ℝ) ^ (Nat.clog 2 (d + d) + 2) ≤ Real.exp (8 * (1 + Real.log d) ^ 2) := by
  set c := Nat.clog 2 (d + d)
  set L := Real.log ((d + d : ℕ) : ℝ)
  set l := Real.log (d : ℝ)
  set t := Real.log 2
  have hN : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  have hL : L = t + l := by
    simp only [L, t, l]
    rw [← Real.log_mul (by norm_num) hdR.ne']
    congr 1
    push_cast
    ring
  have ht1Aux := Real.log_two_gt_d9
  have ht2Aux := Real.log_two_lt_d9
  have hl : t ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hc : (c : ℝ) * t ≤ t + L := by
    have h1 : 1 < d + d := by omega
    have h : ((2 : ℝ) ^ c.pred) < ((d + d : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
    have h' := Real.log_lt_log (by positivity) h
    rw [Real.log_pow] at h'
    have h3 : (c : ℝ) ≤ (c.pred : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : c ≤ c.pred + 1)
    nlinarith
  have pointsAux_13 : Real.log 36 ≤ 6 * t := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hpowA : ∀ k : ℕ, ((d + d : ℕ) : ℝ) ^ k = Real.exp (k * L) := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log hN]
  rw [hpowA, hpowA, ← Real.exp_log (by norm_num : (0 : ℝ) < 36), ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add,
    Real.exp_le_exp]
  push_cast
  have hL0Aux : 0 ≤ L := by rw [hL]; linarith
  have key : t * (2 * c * L) ≤ 2 * L * (t + L) := by nlinarith [mul_le_mul_of_nonneg_right hc hL0Aux]
  rw [hL] at key ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ t), sq_nonneg (l - t),
      mul_pos (by linarith : (0 : ℝ) < t) (by linarith : (0 : ℝ) < l)]
end Arithmetic.AllDegreesForm
end
end

/- P.M46470 -/
/- 用整数基把高斯几何与素数处的数据转到数域。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 由整数约束推出所需的c存在。 -/
private theorem aEq_78 (h : finrank ℚ F = 1) (a : 𝓞 F) : ∃ c : ℤ, (c : 𝓞 F) = a := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have : Subsingleton (Fin (finrank ℚ F)) := by rw [h]; infer_instance
  let k : Fin (finrank ℚ F) := ⟨0, by omega⟩
  refine ⟨ω.repr (a * ω k) k, ?_⟩
  have hs := ω.sum_repr (a * ω k)
  rw [Fintype.sum_subsingleton _ k] at hs
  have h0 : ((ω.repr (a * ω k) k : ℤ) : 𝓞 F) * ω k = a * ω k := by rw [← zsmul_eq_mul]; exact hs
  exact mul_right_cancel₀ (ω.ne_zero k) h0
/-- 由多项式不等式推出所需的e存在。 -/
theorem existsBasisFinrank_2 (h : finrank ℚ F = 1) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  refine ⟨ω.prod ω, fun a i j => ?_⟩
  obtain ⟨c, rfl⟩ := aEq_78 h a
  have hsmulA : ((c : 𝓞 F)) • (ω.prod ω) j = c • (ω.prod ω) j := Int.cast_smul_eq_zsmul (𝓞 F) c _
  rw [hsmulA, map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply]
  have hl : Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) = Real.exp 8 := by
    rw [h, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one]
  rw [hl]
  have hc : house (((c : 𝓞 F) : F)) = |(c : ℝ)| := by
    have : (((c : 𝓞 F)) : F) = (c : F) := rfl
    rw [this, house_intCast, Int.cast_abs]
  rw [hc]
  have he : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have ha : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  split_ifs
  · simp only [smul_eq_mul, mul_one]
    nlinarith
  · simp only [smul_eq_mul, mul_zero, Int.cast_zero, abs_zero]
    positivity
end Arithmetic.AllDegreesForm
end
end
