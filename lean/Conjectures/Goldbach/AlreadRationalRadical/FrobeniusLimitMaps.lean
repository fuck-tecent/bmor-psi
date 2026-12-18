import Conjectures.Goldbach.AlreadRationalRadical.GeodesicRankLimits
import Conjectures.Goldbach.AlreadRationalRadical.OrderedFiltrationExtensions
import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusFiltrations

/-! 研究保秩映射如何传递射影点上的滤过及其弗罗贝尼乌斯极限。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M78807 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ}
/-- 改写证行列式非零 -/
theorem matNeZero4 (v:OnePoint K):(toZeroMat v).det ≠ 0 := by
  rw [matEqOne2]
  exact one_ne_zero
/-- 由absurd推得mulNe5 -/
theorem mulNe5 {v w:OnePoint K} (h:v ≠ w) :
    toZeroMat v 0 0*toZeroMat w 0 1 ≠ toZeroMat v 0 1*toZeroMat w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [toZeroMat]
  · simp [toZeroMat]
  · simpa [toZeroMat] using fun e => h (congrArg _ e.symm)
/-- 要求OneInj含inj及mem -/
structure OneInj (N:Finset (OnePoint K)) (nd:Fin k → OnePoint K):Prop where
  inj:Function.Injective nd
  mem: ∀ v, v ∈ N ↔ v ∈ Set.range nd
omit [Field K] in
/-- 构造OneInj所需见证 -/
theorem cardGtFin (N:Finset (OnePoint K)):OneInj N fun i:Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩
omit [Field K] in
/-- 双射换元核对两个和式 -/
theorem OneInj.suppEqHt {N:Finset (OnePoint K)} {nd:Fin k → OnePoint K} (h:OneInj N nd) (F:OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v hvAux => by simpa using (h.mem v).1 hvAux) fun _ _ => rfl).symm
/-- 由v和h构造dAux -/
def dAux {nd:Fin k → OnePoint K} (inj:Function.Injective nd) (z:Fin k → M.F) (R:Fin k → ℕ)
    (int: ∀ v, IntStep (z v) (R v)):Data M k where
  g v := toZeroMat (nd v)
  det _ := matNeZero4 _
  pairwise_point_ne _ _ h := mulNe5 (inj.ne h)
  z := z
  R := R
  int := int
/-- 用求和定义mat240 -/
def mat240 (nd:Fin k → OnePoint K) (z:Fin k → M.F) (𝔟:SatF M):ℝ :=
  ∑ v, 𝔟.intSubr (toZeroMat (nd v)) (z v)-𝔟.degree
/-- 按定义，将mat240写作mat240值 -/
theorem dEqMat {nd:Fin k → OnePoint K} (inj:Function.Injective nd) (z:Fin k → M.F) (R:Fin k → ℕ)
    (int: ∀ v, IntStep (z v) (R v)) (𝔟:SatF M):(dAux inj z R int).mat240 𝔟 = mat240 nd z 𝔟 := by
  simp only [mat240, 𝔟.natAbsInlBdEq (matNeZero4 _) (int _)]
  rfl
/-- 用discretize定义natAbsInlBd -/
def natAbsInlBd (θ:ℝ) (z:M.F):M.F := (z.shift θ).discretize 1 0 one_pos
/-- 将阶梯值写作z.step值 -/
theorem step20 (θ:ℝ) (z:M.F) (a:ℝ):(natAbsInlBd θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [natAbsInlBd]
/-- 构造IntStep所需见证 -/
theorem stepCast {z:M.F} {R:ℝ} (h:z.LowS R) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) :
    IntStep (natAbsInlBd θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [step20, Int.ceil_intCast], ?_, ?_⟩ <;> rw [step20]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1:ℕ):ℝ)+1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]
/-- 由step20推得intervalGtMat2 -/
theorem intervalGtMat2 (𝔟:SatF M) (v:OnePoint K) (z:M.F) :
    IntervalIntegrable (fun θ => 𝔟.intSubr (toZeroMat v) (natAbsInlBd θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.stepLeTendstoLe (matNeZero4 v) fun a => ?_
  rw [step20, step20]
  exact z.anti (sub_le_sub_left h _)
/-- 由sum_fn推得intervalGtMat4 -/
theorem intervalGtMat4 (nd:Fin k → OnePoint K) (z:Fin k → M.F) (𝔟:SatF M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.intSubr (toZeroMat (nd v)) (natAbsInlBd θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => intervalGtMat2 𝔟 (nd v) (z v)
/-- 验证intervalGtMat5 -/
theorem intervalGtMat5 (nd:Fin k → OnePoint K) (z:Fin k → M.F) (𝔟:SatF M) :
    IntervalIntegrable (fun θ => mat240 nd (fun v => natAbsInlBd θ (z v)) 𝔟) volume 0 1 :=
  (intervalGtMat4 nd z 𝔟).sub intervalIntegrable_const
/-- 将mat240 nd z 𝔟展开为积分 -/
theorem mat775 (nd:Fin k → OnePoint K) (z:Fin k → M.F) (𝔟:SatF M) :
    mat240 nd z 𝔟 = ∫ θ in (0:ℝ)..1, mat240 nd (fun v => natAbsInlBd θ (z v)) 𝔟 := by
  simp only [mat240]
  rw [intervalIntegral.integral_sub (intervalGtMat4 nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => intervalGtMat2 𝔟 (nd v) (z v)]
  simp only [𝔟.natAbs8 (matNeZero4 _) (z _), natAbsInlBd, intervalIntegral.integral_const, sub_zero, one_smul]
variable [Infinite K] {nd:Fin k → OnePoint K} {z:Fin k → M.F} {R:ℝ} {𝔟 lim3:SatF M}
/-- 化简估计和的上界 -/
theorem addBd203 (inj:Function.Injective nd) (hz: ∀ v, (z v).LowS R) (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    mat240 nd z 𝔟+mat240 nd z lim3 ≤ mat240 nd z (𝔟.algIndepAlg lim3)+mat240 nd z (𝔟.degLeN lim3) := by
  simp only [mat775 nd z,
    ← intervalIntegral.integral_add (intervalGtMat5 nd z _) (intervalGtMat5 nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalGtMat5 nd z _).add (intervalGtMat5 nd z _))
    ((intervalGtMat5 nd z _).add (intervalGtMat5 nd z _)) fun θ hθ => ?_
  simpa only [dEqMat] using
    (dAux inj _ _ fun v => stepCast (hz v) hθ).addBd203 h h'
/-- 用mat240控制mat240 nd z 𝔟 -/
theorem finLeTendstoLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (inj:Function.Injective nd) (hz: ∀ v, (z v).LowS R)
    (hz': ∀ v, (d.mapF (z v)).LowS R) (h:𝔟.HasDeg) :
    mat240 nd z 𝔟 ≤ mat240 nd (fun v => d.mapF (z v)) (𝔟.valPolyLe d) := by
  rw [mat775, mat775 nd fun v => d.mapF (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalGtMat5 nd z _)
    (intervalGtMat5 nd _ _) fun θ hθ => ?_
  simpa only [dEqMat] using (dAux inj _ _ fun v => stepCast (hz v) hθ).finLeTendstoLe d
    (dAux inj _ _ fun v => stepCast (hz' v) hθ) rfl rfl (fun _ => rfl) h
variable (Λ:Frobenius K)
omit [Infinite K] in
/-- 化简得Λ.Q 0=1 -/
theorem one54:Λ.Q 0 = 1 := by simp [Frobenius.Q]
omit [Infinite K] in
/-- 用幂律得Λ.Q (f+1)=Λ.q*Λ.Q f -/
theorem addEqMul6 (f:ℕ):Λ.Q (f+1) = Λ.q*Λ.Q f := by simp [Frobenius.Q, pow_succ']
omit [Infinite K] in
/-- 二元型滤过中Λ.down f为单射 -/
theorem inj24 (f:ℕ):Function.Injective (Λ.down f) := Function.LeftInverse.injective (Λ.sId5 f)
/-- 用有限和定义onePt -/
def onePt (N:Finset (OnePoint K)) (z:OnePoint K → M.F) (f:ℕ) (𝔟:SatF M):ℝ :=
  ∑ v ∈ N, 𝔟.sMonMonomial Λ f v (z v)-𝔟.degree/Λ.Q f
variable {N:Finset (OnePoint K)} {z:OnePoint K → M.F}
omit [Infinite K] in
/-- 按定义，将onePt化为商 -/
theorem OneInj.mat690 (hN:OneInj N nd) (z:OnePoint K → M.F) (f:ℕ) (𝔟:SatF M) :
    onePt Λ N z f 𝔟 = mat240 (Λ.down f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟/Λ.Q f := by
  rw [onePt, mat240, hN.suppEqHt, sub_div, Finset.sum_div]
  rfl
/-- 化简估计和的上界 -/
theorem addBd137 (hz: ∀ v, (z v).LowS R) (f:ℕ) (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    onePt Λ N z f 𝔟+onePt Λ N z f lim3 ≤ onePt Λ N z f (𝔟.algIndepAlg lim3)+onePt Λ N z f (𝔟.degLeN lim3) := by
  simp only [(cardGtFin N).mat690, ← add_div]
  exact div_le_div_of_nonneg_right (addBd203 ((inj24 Λ f).comp (cardGtFin N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg
omit [Infinite K] in
/-- 由同余性得(d.mapF y).LowS R -/
theorem lowBot {M':FMS.{0} K} (d:FMS.LaxHom M M') {y:M.F} (h:y.LowS R):(d.mapF y).LowS R where
  low a ha := (congrArg (d.app Unit) (h.low a ha)).trans (d.app_top Unit)
  high a ha := (congrArg (d.app Unit) (h.high a ha)).trans (L2F.bot2 _ (d.rank_app Unit))
/-- 化简比较onePt的取值 -/
theorem matLeNonnegLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (hz: ∀ v, (z v).LowS R) (f:ℕ) (h:𝔟.HasDeg) :
    onePt Λ N z f 𝔟 ≤ onePt Λ N (fun v => d.mapF (z v)) f (𝔟.valPolyLe d) := by
  simp only [(cardGtFin N).mat690, FMS.LaxHom.mapF, ← L2F.lipschitzOneEq]
  exact div_le_div_of_nonneg_right (finLeTendstoLe d ((inj24 Λ f).comp (cardGtFin N).inj)
    (fun _ => (hz _).smul _) (fun _ => lowBot d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg
end OfLeInf
end BinFm
end APF
end
end

/- P.M57396 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 RLat
namespace BinFm
namespace OfLeInf
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
variable (N:Finset (OnePoint K)) (z:OnePoint K → M.F) {x y:monEnd2 Λ M} {ε δ:ℝ}
/-- 用有限和定义sMonReal -/
def sMonReal (x:monEnd2 Λ M):ℝ := ∑ v ∈ N, monEnd2.intSubr v (z v) x-x.rHEqSupp.toReal
/-- 改写证monEnd2.intSubr为零 -/
theorem sMonEqZero (s:OnePoint K) (y:M.F):monEnd2.intSubr s y (⊥ : monEnd2 Λ M) = 0 := by
  rw [← monEnd2.subEqBot7, monEnd2.mat50, L2F.botEqZero, matEqZero2]
/-- 将intSubr的顶元值化为mom1 -/
theorem sMonEnd2 (s:OnePoint K) (y:M.F):monEnd2.intSubr s y (⊤ : monEnd2 Λ M) = y.mom1 := by
  rw [← monEnd2.subEqTop4, monEnd2.mat50, L2F.top3]
/-- 改写证monEnd2.rHEqSupp为零 -/
theorem bot7:monEnd2.rHEqSupp (⊥ : monEnd2 Λ M) = 0 := by rw [← monEnd2.subEqBot7, monEnd2.valEqZero43]
/-- 改写证monEnd2.rHEqSupp为零 -/
theorem sMonEqZero2:monEnd2.rHEqSupp (⊤ : monEnd2 Λ M) = 0 := by rw [← monEnd2.subEqTop4, monEnd2.valEqZero43]
/-- 化简证sMonReal为零 -/
theorem sMonEqZero3:sMonReal N z (⊥ : monEnd2 Λ M) = 0 := by simp [sMonReal, sMonEqZero, bot7]
/-- 将sMonReal展开为有限和 -/
theorem sMonEqSum:sMonReal N z (⊤ : monEnd2 Λ M) = ∑ v ∈ N, (z v).mom1 := by simp [sMonReal, sMonEnd2, sMonEqZero2]
/-- rHEqSupp与∞不等 -/
theorem sMonEndNe (f:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg):(monEnd2.gen Λ f 𝔟 h).rHEqSupp ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (monEnd2.genLeReal f 𝔟 h)
/-- 核验二元型滤过中的x -/
theorem eNNRealAddNeTopNe (hx:x.rHEqSupp ≠ ∞) (hy:y.rHEqSupp ≠ ∞):(x ⊔ y).rHEqSupp ≠ ∞ ∧ (x ⊓ y).rHEqSupp ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (monEnd2.addBd63 x y))
/-- 用sMonReal控制onePt -/
theorem sMonBd20 (f:ℕ) {𝔟:SatF M} (h:𝔟.HasDeg):onePt Λ N z f 𝔟 ≤ sMonReal N z (monEnd2.gen Λ f 𝔟 h) := by
  simp only [onePt, sMonReal, monEnd2.gen4]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.valNonneg33 (Λ.Q f).coe_nonneg)
    (monEnd2.genLeReal f 𝔟 h)) _
/-- 在二元型滤过中选取δ -/
theorem sMonBd21 (hε:0 < ε) :
    ∃ δ > 0, ∀ x y:monEnd2 Λ M, rkDist x y ≤ δ → ∑ v ∈ N, monEnd2.intSubr v (z v) x ≤ ∑ v ∈ N, monEnd2.intSubr v (z v) y+ε := by
  have hC:0 ≤ ∑ v ∈ N, radius (z v) := Finset.sum_nonneg fun v _ => valNN _
  refine ⟨(ε/(∑ v ∈ N, radius (z v)+1))^2, by positivity, fun x y h => ?_⟩
  have h₁: ∑ v ∈ N, (monEnd2.intSubr v (z v) x-monEnd2.intSubr v (z v) y) ≤ ∑ v ∈ N, radius (z v) * √(rkDist x y) :=
    Finset.sum_le_sum fun v _ => monEnd2.subLeMat v (z v) x y
  have h₂: √(rkDist x y) ≤ ε/(∑ v ∈ N, radius (z v)+1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (rkDist x y)]
/-- 选取δ控制实数值 -/
theorem toRealBd4 (y:monEnd2 Λ M) (hε:0 < ε) :
    ∃ δ > 0, ∀ x:monEnd2 Λ M, x.rHEqSupp ≠ ∞ → rkDist x y ≤ δ → y.rHEqSupp.toReal ≤ x.rHEqSupp.toReal+ε := by
  by_contra! suppLeLog
  choose x fin opTgt lt using fun n:ℕ => suppLeLog (1/(n+1)) Nat.one_div_pos_of_nat
  have le:y.rHEqSupp ≤ ENNReal.ofReal (y.rHEqSupp.toReal-ε) :=
    monEnd2.cBd2 x y _ (squeeze_zero (fun _ => valNonneg8 _ _) opTgt tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).rHEqSupp)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).rHEqSupp)]) le
  linarith
/-- 选取δ控制sMonReal -/
theorem addBd366 (y:monEnd2 Λ M) (hε:0 < ε) :
    ∃ δ > 0, ∀ x:monEnd2 Λ M, x.rHEqSupp ≠ ∞ → rkDist x y ≤ δ → sMonReal N z x ≤ sMonReal N z y+ε := by
  obtain ⟨δ₁, h₁, con⟩ := sMonBd21 (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := toRealBd4 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [sMonReal]
  linarith
/-- 改写证最终满足和条件 -/
theorem sMonLeReal (hx:x.rHEqSupp ≠ ∞) (hε:0 < ε): ∀ᶠ f in atTop, ∃ (𝔟:SatF M) (h:𝔟.HasDeg),
    rkDist (monEnd2.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.degree/Λ.Q f ≤ x.rHEqSupp.toReal+ε := by
  obtain ⟨f₀, -, 𝔟, opTgt, torsionPoints⟩ := x.genEqEval hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, opTgt.1, supInfCommEq x _ ▸ (monEnd2.iffMonotone _ _ ε).2 opTgt.2, torsionPoints⟩ ?_⟩
  rintro f-⟨𝔠, h, opTgt, torsionPoints⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull2 Λ).2.1.2 h, by rwa [monEnd2.sfEqMap], torsionPoints.trans_eq' ?_⟩
  have hq:(Λ.q:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull2 Λ).2.2, addEqMul6, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]
set_option maxHeartbeats 1100000 in
/-- 化简证最终满足和条件 -/
theorem sMonLeAdd (hx:x.rHEqSupp ≠ ∞) (hε:0 < ε) (hδ:0 < δ): ∀ᶠ f in atTop, ∃ (𝔟:SatF M) (h:𝔟.HasDeg),
    rkDist (monEnd2.gen Λ f 𝔟 h) x ≤ δ ∧ sMonReal N z x ≤ onePt Λ N z f 𝔟+ε := by
  obtain ⟨δ₁, h₁, con⟩ := sMonBd21 (Λ := Λ) N z (half_pos hε)
  filter_upwards [sMonLeReal hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, opTgt, torsionPoints⟩
  refine ⟨𝔟, h, opTgt.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have hx' : rkDist x (monEnd2.gen Λ f 𝔟 h) ≤ δ₁ := by
    rw [supInfCommEq]
    exact opTgt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have := con x (monEnd2.gen Λ f 𝔟 h) hx'
  simp only [monEnd2.gen4] at this
  simp only [sMonReal, onePt]
  linarith only [this, torsionPoints, min_le_right (min δ δ₁) (ε/2)]
section Bounded
variable {z} {R:ℝ} (hz: ∀ v, (z v).LowS R)
include hz
/-- 线性组合估计和的上界 -/
theorem addBd420 (hx:x.rHEqSupp ≠ ∞) (hy:y.rHEqSupp ≠ ∞) :
    sMonReal N z x+sMonReal N z y ≤ sMonReal N z (x ⊔ y)+sMonReal N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε':0 < ε/4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := addBd366 N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := addBd366 N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, opTgt, low⟩, lim3, h', valuationIff_2, optionEquivLeftNeAeval⟩ :=
    ((sMonLeAdd N z hx hε' hδ).and (sMonLeAdd N z hy hε' hδ)).exists
  have evalBd := addBd35 (monEnd2.gen Λ f 𝔟 h) x (monEnd2.gen Λ f lim3 h') y
  rw [← monEnd2.gen8, ← monEnd2.gen2] at evalBd
  have := sup _ (sMonEndNe f _ (h.algIndepAlg h'))
    (by linarith [min_le_left δ₁ δ₂, valNonneg8 (monEnd2.gen Λ f _ (h.degLeN h')) (x ⊓ y)])
  have := inf _ (sMonEndNe f _ (h.degLeN h'))
    (by linarith [min_le_right δ₁ δ₂, valNonneg8 (monEnd2.gen Λ f _ (h.algIndepAlg h')) (x ⊔ y)])
  linarith [addBd137 Λ (N := N) hz f h h', sMonBd20 (Λ := Λ) N z f (h.algIndepAlg h'),
    sMonBd20 (Λ := Λ) N z f (h.degLeN h')]
/-- 用sMonReal控制sMonReal N z x -/
theorem sMonBd13 {M':FMS.{0} K} (d:FMS.LaxHom M M') (hx:x.rHEqSupp ≠ ∞) :
    sMonReal N z x ≤ sMonReal N (fun v => d.mapF (z v)) (monEnd2.valPolyLe d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, existsIdealWellFoundedGt⟩ := addBd366 N (fun v => d.mapF (z v)) (monEnd2.valPolyLe d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, opTgt, low⟩ := (sMonLeAdd N z hx (half_pos hε) hδ).exists
  have evalBd := subBd4 (monEnd2.valPolyLe (Λ := Λ) d).monotone (monEnd2.clsEndEq d) (monEnd2.gen Λ f 𝔟 h) x
  rw [monEnd2.gen15] at evalBd
  linarith [existsIdealWellFoundedGt _ (sMonEndNe f _ _) (evalBd.trans opTgt), matLeNonnegLe Λ (N := N) d hz f h,
    sMonBd20 (Λ := Λ) N (fun v => d.mapF (z v)) f (𝔟.tendsto2 d h).1]
end Bounded
/-- 核验二元型滤过中的intSubr -/
theorem sMonEnd (s:OnePoint K) (y:M.F) (x:monEnd2 Λ M):monEnd.intSubr s y (L2F.ofLatEl x) = monEnd2.intSubr s y x :=
  L2F.stepIocEq (sMonEqZero s y) x
/-- 改写证线性组合证函数连续 -/
theorem cont8 (s:OnePoint K) (x:monEnd2 Λ M):Continuous fun y:M.F => monEnd2.intSubr s y x := by
  refine (LipschitzWith.of_le_add_mul' (radius (L2F.ofLatEl x)) fun y y' => ?_).continuous
  have := monEnd.subLeDist (L2F.ofLatEl x) s y y'
  rw [sMonEnd, sMonEnd] at this
  linarith
/-- 验证tendstoGeTop3 -/
theorem tendstoGeTop3 (x:monEnd2 Λ M) :
    Tendsto (fun A:ℝ≥0 => sMonReal N (fun v => (z v).truncate A) x) atTop (𝓝 (sMonReal N z x)) :=
  (tendsto_finsetSum N fun v _ => ((cont8 v x).tendsto _).comp (z v).tendstoGeTop).sub_const _
/-- 二元型滤过中和的上界 -/
theorem addBd212 (hx:x.rHEqSupp ≠ ∞) (hy:y.rHEqSupp ≠ ∞) :
    sMonReal N z x+sMonReal N z y ≤ sMonReal N z (x ⊔ y)+sMonReal N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendstoGeTop3 N z x).add (tendstoGeTop3 N z y))
    ((tendstoGeTop3 N z _).add (tendstoGeTop3 N z _))
    fun A => addBd420 N (fun v => (z v).lowEqLeft A) hx hy
/-- 化简比较sMonReal的取值 -/
theorem sMonBd5 {M':FMS.{0} K} (d:FMS.LaxHom M M') (hx:x.rHEqSupp ≠ ∞) :
    sMonReal N z x ≤ sMonReal N (fun v => d.mapF (z v)) (monEnd2.valPolyLe d x) := by
  refine le_of_tendsto_of_tendsto' (tendstoGeTop3 N z x) (tendstoGeTop3 N _ _) fun A => ?_
  simpa only [FMS.LaxHom.mapF, L2F.stepIteEq2] using
    sMonBd13 N (fun v => (z v).lowEqLeft A) d hx
end OfLeInf
end BinFm
end APF
end
end

/- P.M74204 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
open monEnd
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
variable (N:Finset (OnePoint K)) (z:OnePoint K → M.F) {ξ η:monEnd Λ M}
/-- 要求SmCol含fin及dg -/
structure SmCol (ξ:monEnd Λ M):Prop where
  fin:(Set.range ξ.step).Finite
  dg: ∀ a, (ξ.step a).rHEqSupp ≠ ∞
/-- 把ξ.mat16化为积分 -/
theorem SmCol.matEqReal2 (h:SmCol ξ):ξ.mat16 = ENNReal.ofReal (∫ a, (ξ.step a).rHEqSupp.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (L2F.intgGtStep3 h.fin (fun x => x.rHEqSupp.toReal) (by simp [bot7]) (by simp [sMonEqZero2]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), mat16]
/-- 验证二元型滤过的ξ.MatEnd -/
theorem SmCol.transNeReal (h:SmCol ξ):ξ.MatEnd := h.matEqReal2.trans_ne ENNReal.ofReal_ne_top
/-- 按定义求TotalTop的值 -/
theorem SmCol.ioiDeg5 (h:SmCol ξ):TotalTop N z ξ = L2F.integratedDeg (sMonReal N z) ξ := by
  have bot:(monEnd2.rHEqSupp (⊥ : monEnd2 Λ M)).toReal = 0 := by simp [bot7]
  have top:(monEnd2.rHEqSupp (⊤ : monEnd2 Λ M)).toReal = 0 := by simp [sMonEqZero2]
  unfold sMonReal
  rw [L2F.ioiDeg2 h.fin (by simp [sMonEqZero]) bot, L2F.ioiDeg3 h.fin N fun v => sMonEqZero v (z v),
    L2F.ioiDegEqStep h.fin bot top, TotalTop, monEnd.rHEqSupp, h.matEqReal2,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl
/-- 按定义得SmCol (c.sMonEnd3 Λ f) -/
theorem finIm (c:SaturatedFil M) (f:ℕ):SmCol (c.sMonEnd3 Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := sMonEndNe f _ (c.deg a)
/-- 由carrier和hy构造sublatticeEnd -/
def sublatticeEnd (Λ:Frobenius K) (M:FMS.{0} K):Sublattice (monEnd2 Λ M) where
  carrier := {x | x.rHEqSupp ≠ ∞}
  supClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).1
  infClosed' _ hx _ hy := (eNNRealAddNeTopNe hx hy).2
/-- 改写证SmCol对和的封闭性 -/
theorem SmCol.box (h:SmCol ξ) (h':SmCol η) :
    SmCol (APF.RMA.box ξ η) ∧ TotalTop N z ξ+TotalTop N z η ≤ TotalTop N z (APF.RMA.box ξ η) := by
  obtain ⟨le, mem⟩ := L2F.ioiDegBd (sMonReal N z) (sublatticeEnd Λ M) (sMonEqZero3 N z)
    (fun _ hx _ hy => addBd212 N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple:SmCol (APF.RMA.box ξ η) := ⟨L2F.rangeStep4 h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.ioiDeg5, h'.ioiDeg5, simple.ioiDeg5]⟩
/-- 化简传递SmCol条件 -/
theorem SmCol.valPolyLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (h:SmCol ξ) :
    SmCol (ξ.valPolyLe d) ∧ TotalTop N z ξ ≤ TotalTop N (fun v => d.mapF (z v)) (ξ.valPolyLe d) := by
  have simple:SmCol (ξ.valPolyLe d) :=
    ⟨L2F.rangeStep6 _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (monEnd2.finGenLe d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.ioiDeg5, simple.ioiDeg5, monEnd.valPolyLe, L2F.ioiDeg]
  refine L2F.ioiBd2 h.fin (sMonEqZero3 N z) ?_ ?_ fun a => sMonBd5 N z d (h.dg a)
  · rw [L2F.bot2 _ (monEnd2.clsEndEq d), sMonEqZero3]
  · simp only [monEnd2.sMonEqTop3, sMonEqSum, FMS.LaxHom.mapF, L2F.msSndEq]
/-- 证明z v连续 -/
theorem contGtSum:Continuous fun ξ:monEnd Λ M => ∑ v ∈ N, intSubr v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (radius (z v))
    fun ξ η => sub_le_iff_le_add'.1 (subLeDist5 ξ η v (z v))).continuous
/-- 推出ξ.MatEnd∧c≤TotalTop N z ξ -/
theorem limTendstoLe {x:ℕ → monEnd Λ M} {low:ℕ → ℝ} {c:ℝ} (hx:Tendsto x atTop (𝓝 ξ))
    (fin: ∀ n, (x n).MatEnd) (hc:Tendsto low atTop (𝓝 c)) (le: ∀ n, low n ≤ TotalTop N z (x n)) :
    ξ.MatEnd ∧ c ≤ TotalTop N z ξ := by
  have lim := (((contGtSum N z).tendsto ξ).comp hx).sub hc
  have curBd: ∀ n, (x n).mat16.toReal ≤ ∑ v ∈ N, intSubr v (z v) (x n)-low n := fun n => le_sub_comm.1 (le n)
  have nonneg: ∀ n, 0 ≤ ∑ v ∈ N, intSubr v (z v) (x n)-low n := fun n => ENNReal.toReal_nonneg.trans (curBd n)
  have bound:ξ.mat16 ≤ ENNReal.ofReal (∑ v ∈ N, intSubr v (z v) ξ-c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.matLeLiminf x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (curBd n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩
/-- 用有限和定义submonEnd5 -/
def submonEnd5 (Λ:Frobenius K) (N:Finset (OnePoint K)) (z:OnePoint K → M.F) (f:ℕ) (c:SaturatedFil M):ℝ :=
  ∑ v ∈ N, intSubr v (z v) (c.sMonEnd3 Λ f)-c.rHEqSupp/Λ.Q f
/-- 用TotalTop控制submonEnd5 -/
theorem subLeLeftLe (f:ℕ) (c:SaturatedFil M):submonEnd5 Λ N z f c ≤ TotalTop N z (c.sMonEnd3 Λ f) :=
  sub_le_sub_left (c.matRealLe f).2 _
/-- 选取函数f满足Tendsto -/
theorem tendstoBd9 (h:ξ.MatEnd): ∃ (f:ℕ → ℕ) (c:ℕ → SaturatedFil M) (low:ℕ → ℝ),
    Tendsto (fun n => (c n).sMonEnd3 Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (TotalTop N z ξ)) ∧
      ∀ n, low n ≤ submonEnd5 Λ N z (f n) (c n) := by
  choose f _ c opTgt torsionPoints using fun n:ℕ => ξ.distLeAdd15 h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim:Tendsto (fun n => (c n).sMonEnd3 Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ opTgt n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (torsionPoints n) _⟩
  simpa only [add_zero, Function.comp_apply, TotalTop] using (((contGtSum N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.rHEqSupp)
/-- 用limTendstoLe推出MatEnd -/
theorem addBd18 (h:ξ.MatEnd) (h':η.MatEnd):MatEnd (APF.RMA.box ξ η) ∧ TotalTop N z ξ+TotalTop N z η ≤ TotalTop N z (APF.RMA.box ξ η) := by
  obtain ⟨f, c, low, lim, hlowAux, le⟩ := tendstoBd9 N z h
  obtain ⟨f', c', optionEquivLeftNeAeval, lim', hLow3, le'⟩ := tendstoBd9 N z h'
  have box := fun n => (finIm (Λ := Λ) (c n) (f n)).box N z (finIm (c' n) (f' n))
  exact limTendstoLe N z ((contGt.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.transNeReal) (hlowAux.add hLow3) fun n =>
      (add_le_add ((le n).trans (subLeLeftLe N z _ _)) ((le' n).trans (subLeLeftLe N z _ _))).trans (box n).2
/-- 由limTendstoLe推得lowLimLe -/
theorem lowLimLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (h:ξ.MatEnd) :
    (ξ.valPolyLe d).MatEnd ∧ TotalTop N z ξ ≤ TotalTop N (fun v => d.mapF (z v)) (ξ.valPolyLe d) := by
  obtain ⟨f, c, low, lim, hlowAux, le⟩ := tendstoBd9 N z h
  have grA := fun n => (finIm (Λ := Λ) (c n) (f n)).valPolyLe N z d
  exact limTendstoLe N _ (((L2F.lipschitzWithA _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (grA n).1.transNeReal) hlowAux fun n => ((le n).trans (subLeLeftLe N z _ _)).trans (grA n).2
end OfLeInf
end BinFm
end APF
end
end

/- P.M52771 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace OfLeInf
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} (D:Data M k) (Λ:Frobenius K)
variable {nd:Fin k → OnePoint K}
/-- 选取c实现D.g v 0等式 -/
theorem phaseEqMul {v:Fin k} {s:OnePoint K} (h:D.degNeEval v (homCoords s) = 0): ∃ c:K, D.g v 0 = c • toZeroMat s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data.degNeEval, homCoords, toZeroMat] using h
    · simp [toZeroMat]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [toZeroMat]
    · simpa [Data.degNeEval, homCoords, toZeroMat, eq_neg_iff_add_eq_zero, add_comm] using h
/-- 反证证nd为单射 -/
theorem inj27 (hg: ∀ v, D.degNeEval v (homCoords (nd v)) = 0):Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := phaseEqMul D (hg v)
  obtain ⟨c', hc'⟩ := phaseEqMul D (hg w)
  refine D.pairwise_point_ne ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
/-- 归纳，把toZeroMat化为Λ.φ -/
theorem finCasesEq2 (s:OnePoint K) (a:Fin 2):toZeroMat (Λ.up 1 s) 0 a = Λ.φ (toZeroMat s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [toZeroMat, Frobenius.up]
/-- 以映射复合构造dIm -/
def dIm (inj:Function.Injective nd) (f:ℕ):Data M k :=
  dAux ((inj24 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q^f*D.R v)
    fun v => (D.int v).smul (Λ.q^f)
variable [Infinite K] (inj:Function.Injective nd) (hg: ∀ v, D.degNeEval v (homCoords (nd v)) = 0)
include hg in
/-- 归纳，把saturatedFil化为数乘 -/
theorem dIm3 (f:ℕ) (s:OnePoint K) :
    (dIm D Λ inj f).saturatedFil.fiber (homCoords (Λ.down f s)) = Λ.Q f • D.saturatedFil.fiber (homCoords s) := by
  induction f with
  | zero =>
    have := natAbs4 (dIm D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [dIm, dAux] using phaseEqMul D (hg v))
      (fun v => by simp [dIm, dAux, one54]) (fun w hw => absurd ⟨w, rfl⟩ hw) (homCoords s) 1 one_ne_zero
    simpa [one54] using this.symm
  | succ f ih =>
    rw [smPowGe Λ (dIm D Λ inj f) (dIm D Λ inj (f+1))
      (fun v a => (congrArg (toZeroMat · 0 a) (Λ.add84 f (nd v)).symm).trans (finCasesEq2 Λ _ a))
      (fun v => (congrArg (· • D.z v) (addEqMul6 Λ f)).trans (mul_smul _ _ _)) _ (valNeZero4 _),
      ← Λ.suppMonomialEq2, Λ.add84, ih, addEqMul6, mul_smul]
include hg in
/-- 把saturatedFil化为数乘 -/
theorem dImE (f:ℕ):(dIm D Λ inj f).saturatedFil.sMonEnd3 Λ f = Λ.Q f • D.saturatedFil.sMonEnd3 Λ 0 :=
  monEnd.sMonStepEq _ _ fun s => by
    rw [SaturatedFil.matUniqueEq, dIm3 D Λ inj hg, monEnd.matMatIdEq, SaturatedFil.matUniqueEq, Λ.sId9]
variable {N:Finset (OnePoint K)} {z:OnePoint K → M.F} (hN:OneInj N nd) (hz: ∀ v, D.z v = z (nd v))
include hN hz
/-- 逐项，将submonEnd5化为商 -/
theorem dIm2 (f:ℕ) (c:SaturatedFil M):submonEnd5 Λ N z f c = (dIm D Λ hN.inj f).TotalTop c/Λ.Q f := by
  rw [submonEnd5, hN.suppEqHt, Data.TotalTop, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [SaturatedFil.constEndEq, ← hz, ← c.natAbsInlBdEq ((dIm D Λ hN.inj f).det v) ((dIm D Λ hN.inj f).int v)]
  rfl
include hg
/-- 用cPair控制submonEnd5 -/
theorem matBd183 (f:ℕ) (c:SaturatedFil M):submonEnd5 Λ N z f c ≤ cPair (c.sMonEnd3 Λ f) (D.saturatedFil.sMonEnd3 Λ 0) := by
  rw [dIm2 D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.starPos f)), ← matE2,
    ← dImE D Λ hN.inj hg, SaturatedFil.mat123]
  exact Data.rkPos _ c
/-- 用cPair控制monEnd.TotalTop -/
theorem matBd85 {ξ:monEnd Λ M} (h:ξ.MatEnd):monEnd.TotalTop N z ξ ≤ cPair ξ (D.saturatedFil.sMonEnd3 Λ 0) := by
  obtain ⟨f, c, low, lim, hlowAux, le⟩ := tendstoBd9 N z h
  exact le_of_tendsto_of_tendsto' hlowAux ((contGtMat.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (matBd183 D Λ hg hN hz _ _)
/-- 用monEnd.TotalTop控制幂 -/
theorem powBd308:radius (D.saturatedFil.sMonEnd3 Λ 0)^2 ≤ monEnd.TotalTop N z (D.saturatedFil.sMonEnd3 Λ 0) := by
  have e:D.saturatedFil.sMonEnd3 Λ 0 = (dIm D Λ hN.inj 0).saturatedFil.sMonEnd3 Λ 0 := by
    rw [dImE D Λ hN.inj hg, one54, one_smul]
  rw [e, ← matEqPow, SaturatedFil.mat123, ← Data.oneInftyEq]
  simpa [dIm2 D Λ hN hz, one54] using subLeLeftLe (Λ := Λ) N z 0 (dIm D Λ hN.inj 0).saturatedFil
end OfLeInf
end BinFm
end APF
end
end

/- P.M99573 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 SMS SMS.Sub
namespace BinFm.OneHz
section cont2
variable {L:Type*} [CRL L]
/-- 分类时用integratedDeg控制差 -/
theorem ioiBd4 {f g k:L → ℝ} (pairIdentity:f ⊥ = 0) (g0A:g ⊥ = 0) (mvPA:k ⊥ = 0) (top:f ⊤ - g ⊤ = k ⊤)
    (le: ∀ S, f S-g S ≤ k S) {x:L2F L} (hx:(Set.range x.step).Finite) :
    L2F.integratedDeg f x-L2F.integratedDeg g x ≤ L2F.integratedDeg k x := by
  have hf := ValBotLiminfLe.intgGtStep10 pairIdentity hx
  have hg := ValBotLiminfLe.intgGtStep10 g0A hx
  have hk := ValBotLiminfLe.intgGtStep10 mvPA hx
  rw [ValBotLiminfLe.deg2 hf, ValBotLiminfLe.deg2 hg, ValBotLiminfLe.deg2 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end cont2
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace OneGen
variable {j:ℕ} {s:OnePoint K} {c:TSmul M} {F:monEnd2 Λ M →o M.Sub Unit} (hF:OneGen j s c F)
include hF
/-- 用cPair控制差 -/
private theorem sMonLeMat5 (y:M.F) (i:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg) :
    monEnd2.intSubr s y (monEnd2.gen Λ (j+i) 𝔟 h)-monEnd2.intSubr s ((Λ.Q j)⁻¹ • c.z) (monEnd2.gen Λ (j+i) 𝔟 h) ≤
      cPair (L2F.ofLatEl (F (monEnd2.gen Λ (j+i) 𝔟 h))) (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z')) := by
  have scale: ∀ w:M.F, ((Λ.q^i:ℕ):ℝ≥0) • w = Λ.Q (j+i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.starPos j).ne'
    rw [← mul_smul]
    congr 1
    simp only [Frobenius.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have valPolyLe: ∀ w, (c.smul (Λ.q^i)).valPolyLe.mapF w = c.valPolyLe.mapF w := fun w =>
    L2F.ext (funext fun a => hF.smul7 i _)
  have count := 𝔟.subLeMat2 (matNeZero3 (Λ.down (j+i) s)) (c.smul (Λ.q^i)) (Λ.Q (j+i) • y)
  rw [valPolyLe, smul3, smul2, scale, scale, FMS.LaxHom.mapF, L2F.lipschitzOneEq, ← boxE, matE2] at count
  rw [monEnd2.gen4, monEnd2.gen4, hF.gen, SatF.sMonMonomial, SatF.sMonMonomial, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.starPos _))]
  exact count
/-- 用cPair控制差 -/
theorem sMonLeMat (y:M.F) (x:monEnd2 Λ M):monEnd2.intSubr s y x-monEnd2.intSubr s ((Λ.Q j)⁻¹ • c.z) x ≤
    cPair (L2F.ofLatEl (F x)) (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z')) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z'))
  refine sub_nonpos.1 (RLat.cBd5 (xMem9 j)
    (f := fun x => monEnd2.intSubr s y x-monEnd2.intSubr s z x-cPair (L2F.ofLatEl (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos:0 < radius y+radius z+radius w+1 := by linarith [valNN y, valNN z, valNN w]
    refine ⟨(ε/(radius y+radius z+radius w+1))^2, by positivity, fun x' opTgt => ?_⟩
    have root: √(RLat.rkDist x x') ≤ ε/(radius y+radius z+radius w+1) := Real.sqrt_le_iff.2 ⟨by positivity, opTgt.le⟩
    have h₁ := monEnd2.subLeMat s y x x'
    have h₂ := monEnd2.subLeMat s z x' x
    have h₃ := (abs_le.1 (L2F.matTop (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.rankBdL x x')) (valNN w)
    rw [RLat.supInfCommEq] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (RLat.rkDist x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.sMonLeMat5 y i 𝔟 h)
set_option maxHeartbeats 1100000 in
/-- 用cPair控制差 -/
theorem subLeMat (y:M.F) (ξ:monEnd Λ M):monEnd.intSubr s y ξ-monEnd.intSubr s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    cPair (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z')) (L2F.mapRank F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z')) with hw
  have cont: ∀ u:M.F, Continuous (monEnd.intSubr s u:monEnd Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨radius u, valNN u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (monEnd.subLeDist5 ξ η s u)).continuous
  refine L2F.dnsfinRange.induction (P := fun ξ => monEnd.intSubr s y ξ-monEnd.intSubr s z ξ ≤
    cPair w (L2F.mapRank F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (contGtMat.comp (continuous_const.prodMk (L2F.lipschitzWithA F hF.val hF.top).continuous))) ξ
  have top: ∀ u:M.F, monEnd2.intSubr s u (⊤ : monEnd2 Λ M) = u.mom1 := fun u => by rw [← monEnd2.subEqTop4, monEnd2.mat50, L2F.top3]
  have bot: ∀ u:M.F, monEnd2.intSubr s u (⊥ : monEnd2 Λ M) = 0 := fun u => by
    rw [← monEnd2.subEqBot7, monEnd2.mat50, L2F.botEqZero, matEqZero2]
  have meanA:y.mom1 = z.mom1+w.mom1 := by
    have law:(c.valPolyLe.mapF y).mom1 = y.mom1 := by rw [L2F.mom1, FMS.LaxHom.matEq2, L2F.mom1]
    rw [hw, L2F.addE, (c.topA.smul _).eNNRealLeBall, law]
    ring
  have le := ioiBd4 (k := fun x => cPair (L2F.ofLatEl (F x)) w) (bot y) (bot z)
    (by rw [hF.numEqOne, L2F.botEqZero, matEqZero2]) (by rw [top, top, hF.top, L2F.top3, meanA, add_sub_cancel_left])
    (hF.sMonLeMat y) hξ
  rw [matE, L2F.degTopGt]
  simpa only [monEnd.intSubr, L2F.integratedDeg, L2F.stepE2, hF.top] using le
end OneGen
end BinFm.OneHz
end APF
end
end

/- P.M83111 -/
section
open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace APF.ResGeo.RatOnePt
open BinFm RMA
variable {K:Type} [Field K] {M:FMS.{0} K} {m:ℕ}
/-- 用analyticAtE刻画Stab f T -/
theorem stabIff3 {f:M.toSMS.saEnd} {T:M.Sub Unit}:Stab f T ↔ ∀ x ∈ analyticAtE T, f.1 x ∈ analyticAtE T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
/-- 逐点证属于analyticAtE的判据 -/
theorem iffEndIff {f:M.toSMS.saEnd} {T:M.Sub Unit} {y:M.W} :
    y ∈ analyticAtE (T.sub3 f) ↔ ∃ x ∈ analyticAtE T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩
section Cells
variable {G:SASupp2 M}
/-- 改写证整数运算得G.π i=0 -/
theorem valEqZero751 (hG:G.lam5 m) {i:ℤ} (hi:i ∉ Finset.Ico (-(m:ℤ)) m):G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
/-- 将instMulIdCard展开为有限和 -/
theorem ico3 (hG:G.lam5 m) (f:ℤ → K):G.instMulIdCard f = ∑ i ∈ Finset.Ico (-(m:ℤ)) m, f i • G.π i := by
  refine G.fEqG fun j => ?_
  rw [G.mul39, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.suppE i j hi, smul_zero]
  · intro hj
    rw [valEqZero751 hG hj, mul_zero]
/-- 将有限和化为x -/
theorem suppEqOne2 (hG:G.lam5 m) (x:M.W): ∑ i ∈ Finset.Ico (-(m:ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f:M.toSMS.saEnd => f.1 x) ((ico3 hG 1).symm.trans G.one22)
  simpa [LinearMap.sum_apply] using h
/-- (G.π i).1 x属于analyticAtE -/
theorem leRflMem (i:ℤ) (x:M.W):(G.π i).1 x ∈ analyticAtE (G.oneLeRk i) :=
  hALe (le_iSup₂ (f := fun l (_:l ≥ i) => intgGtNorm (G.π l)) i le_rfl) (iffEndIff.2 ⟨x, trivial, rfl⟩)
/-- 整数运算得(G.π i).1 x=0 -/
theorem valEqZero679 {i j:ℤ} (h:i < j) {x:M.W} (hx:x ∈ analyticAtE (G.oneLeRk j)):(G.π i).1 x = 0 := by
  have:(G.oneLeRk j).sub3 (G.π i) ≤ ⊥ := by
    rw [G.mul142]
    refine iSup₂_le fun l hl => uLeV fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := iffEndIff.1 hy
    rw [G.suppE i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _:Unit => (G.π i).1 x) = 0 from hALe this (iffEndIff.2 ⟨x, hx, rfl⟩)) ()
/-- 把阶梯值化为G.oneLeRk -/
theorem valEqMul {n:ℕ} (hn:n ≠ 0) (a:ℝ) :
    (((2*n:ℕ):ℝ≥0) • G.valA2).step a = G.oneLeRk ⌈a/(2*n)-1/2⌉ := by
  rw [L2F.stepBd (by positivity)]
  push_cast
  rfl
/-- (G.π i).1 x属于analyticAtE -/
theorem valMem5 (n:ℕ) (i:ℤ) (x:M.W) :
    (G.π i).1 x ∈ analyticAtE ((((2*n:ℕ):ℝ≥0) • G.valA2).step (n*(2*i+1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [L2F.stepEqBot, iffIffSub4]
  · have:(n:ℝ)*(2*i+1)/(2*n)-1/2 = i := by field_simp; ring
    rw [valEqMul hn, this, Int.ceil_intCast]
    exact leRflMem i x
/-- 反证得a≤n*(2*i+1) -/
theorem aLeAdd {n:ℕ} {a:ℝ} {x:M.W} (hx:x ∈ analyticAtE ((((2*n:ℕ):ℝ≥0) • G.valA2).step a)) {i:ℤ}
    (hi:(G.π i).1 x ≠ 0):a ≤ n*(2*i+1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, RMA.valEqZero3] at ha hx
    rw [L2F.stepEqBot, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _:Unit => x) = 0 from hx) (), map_zero])
  · rw [valEqMul hn] at hx
    refine hi (valEqZero679 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells
section Pre
variable {S:SAZeroStab M} (hS:S.toSASupp2.lam5 m)
include hS
/-- 将S.u α展开为有限和 -/
theorem range8 (α:K):S.u α = ∑ l ∈ Finset.range (2*m+1), α^l • S.U l := by
  refine S.toSASupp2.fEqG fun j => S.toSASupp2.fEqG2 fun i => ?_
  have off (l:ℕ) (h:i+l ≠ j):S.π i*(α^l • S.U l*S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.natDegreeLeD, mul_assoc, S.suppE _ _ h, mul_zero, smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.updateMembership α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.natDegreeLeD, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i+l) (.inr (by omega)), mul_zero, mul_zero]
/-- 将S.v β展开为有限和 -/
theorem subtyId (β:K):S.v β = ∑ l ∈ Finset.range (2*m+1), β^l • S.V l := by
  refine S.toSASupp2.fEqG fun j => S.toSASupp2.fEqG2 fun i => ?_
  have off (l:ℕ) (h:i ≠ j+l):S.π i*(β^l • S.V l*S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.hAddEqMul, ← mul_assoc, S.suppE _ _ h, zero_mul, smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.hMulEqZero β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.hAddEqPow_2, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.hAddEqMul,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j+l) (.inr (by omega)), zero_mul]
end Pre
variable (S:SpecOne M)
/-- 以映射复合构造unitsEnd -/
def unitsEnd (hS:S.toSASupp2.lam5 m):EndFunc K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSMS.saEnd.val.toRingHom.toMonoidHom).comp S.ρ
  hRange2 α := (congrArg Subtype.val ((S.hRange2 α).trans (range8 hS α))).trans (by simp)
  hRangeE β := (congrArg Subtype.val ((S.hRangeE β).trans (subtyId hS β))).trans (by simp)
  hIcoE t := (congrArg Subtype.val ((S.hIcoE t).trans (ico3 hS _))).trans (by simp)
/-- 选取R实现R.toEndFunc等式 -/
theorem idealBd2 [Infinite K] (hS:S.toSASupp2.lam5 m): ∃ R:InlH K M.W m, R.toEndFunc = unitsEnd S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (unitsEnd S hS).midEqMap
  exact ⟨⟨unitsEnd S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.suppE i j h),
    fun i hi => congrArg Subtype.val (valEqZero751 hS hi), fun i l => congrArg Subtype.val (S.hAddEqMul i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩
/-- 核验二元型滤过中的S -/
theorem iffSubSubalgEnd (hS:S.toSASupp2.lam5 m) {T:M.Sub Unit} (hT:S.DerMid T):(unitsEnd S hS).DerMid (analyticAtE T) :=
  fun l => ⟨stabIff3.1 (hT.2 l).1, stabIff3.1 (hT.2 l).2⟩
/-- 改写证S.ρ属于analyticAtE -/
theorem valMem3 (g:SpecialLinearGroup (Fin 2) K) (n:ℕ) {y:M.F} {a:ℝ} (hy:S.DerMid (y.step a)) (i:ℤ)
    {x:M.W} (hx:x ∈ analyticAtE (y.step a)):(S.ρ g).1.1 ((S.π i).1 x) ∈
      analyticAtE ((APF.RMA.box (((2*n:ℕ):ℝ≥0) • saStep (S.ρ g) S.toSASupp2.valA2) y).step (n*(2*i+1)+a)) := by
  refine hALe (L2F.stepBd3 _ _ _ _) ⟨?_, stabIff3.1 (S.stab9 hy g) _ (stabIff3.1 (hy.1 i) x hx)⟩
  rw [← saMatEq, stepE6]
  exact iffEndIff.2 ⟨_, valMem5 n i x, rfl⟩
/-- 改写得(saStep u x).mom1=x.mom1 -/
theorem coneOnePtEq (u:M.toSMS.saEndˣ) (x:M.F):(saStep u x).mom1 = x.mom1 := by
  rw [saStep, FMS.mapF, L2F.msSndEq]
/-- 改写得(S.isWtIffFilter s).mom1=0 -/
theorem valEqZero267 (s:OnePoint K):(S.isWtIffFilter s).mom1 = 0 := by
  have h:S.toSASupp2.valA2.mom1+S.toSASupp2.w'.mom1 = 0 := by rw [← L2F.addE, S.toSASupp2.val9, L2F.valEqZero6]
  rw [← S.onePtE13, SpecOne.isWtIffFilter, coneOnePtEq] at h
  rw [SpecOne.isWtIffFilter, coneOnePtEq]
  linarith
end APF.ResGeo.RatOnePt
end
end

/- P.M96181 -/
section
open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace APF.ResGeo.RatOnePt
open BinFm RMA
variable {K:Type} [Field K] [IsAlgClosed K] {M:FMS.{0} K} {m k:ℕ} {S:SpecOne M} (hS:S.toSASupp2.lam5 m)
  {D D':Data M k} {b:Fin k → K} {l:Fin k → OnePoint K} {n:Fin k → ℕ}
  (hg: ∀ v, D.g v = toZeroMat (b v:OnePoint K)) (hg':D'.g = D.g) (hy: ∀ v a, S.DerMid ((D.z v).step a))
  (hz: ∀ v, D'.z v = (APF.RMA.box (((2*n v:ℕ):ℝ≥0) • S.isWtIffFilter (l v)) (D.z v)))
  {G:ℕ} {g:SpecialLinearGroup (Fin 2) (RatFunc K)} (hc:NullH b (fun v => specGroup4 (l v)) n G g)
  {t:(RatFunc K)ˣ} {β:RatFunc K} {g₀:SpecialLinearGroup (Fin 2) K} {s:K}
  (h₀: ∀ i j, ElimDeg (s:OnePoint K) ((g*(specGroup2 t*specGroup β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g*(specGroup2 t*specGroup β)) i j))
include hS hg hg' hy hz hc h₀
/-- 改写证S.ρ属于analyticAtE -/
theorem stepMem3 {c:ℤ} {x:M.W} (hx:x ∈ analyticAtE ((D.saturatedFil.fiber (s, 1)).step c)) (i:ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ analyticAtE ((D'.saturatedFil.fiber (s, 1)).step (c+G*(2*i+1):ℤ)) := by
  obtain ⟨R, hR⟩ := idealBd2 S hS
  obtain ⟨w, hw, hvAux⟩ := appE2 hg hx
  have hv' := R.specialLinearGroupRatFunc s _ g₀ h₀ _ _ (baseFunc (R.π i) hvAux)
  have hw' := R.mulGen (z' := lab D') hc (fun v a => hR ▸ iffSubSubalgEnd S hS (hy v a))
    (fun v a j => hR ▸ stabIff3.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := xStep (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, lab, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact valMem3 S (specGroup4 (l v)) (n v) (hy v a) j hu
/-- 用阶梯值控制交 -/
theorem sgIffMat (a a':ℝ):(((2*G:ℕ):ℝ≥0) • saStep (S.ρ g₀) S.toSASupp2.valA2).step a ⊓ (D.saturatedFil.fiber (s, 1)).step a' ≤
    (D'.saturatedFil.fiber (s, 1)).step (a+a') := by
  have hp:((s, 1):K × K) ≠ 0 := by simp
  refine uLeV fun x ⟨hx, hx'⟩ => ?_
  rw [← saMatEq, stepE6] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := iffEndIff.1 hx
  have back:x₀ ∈ analyticAtE ((D.saturatedFil.fiber (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stabIff3.1 ((stepNe D (S.ρ g₀⁻¹).1 fun v a => S.stab9 (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← mul_apply_eq_comp, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.oneInfty hp).1]
  rw [← suppEqOne2 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine hALe ((D'.saturatedFil.fiber (s, 1)).anti ?_) (stepMem3 hS hg hg' hy hz hc h₀ back i)
    have := aLeAdd hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith
/-- 核对fiber与APF.RMA.box相等 -/
theorem val73:D'.saturatedFil.fiber (s, 1) = (APF.RMA.box (((2*G:ℕ):ℝ≥0) • saStep (S.ρ g₀) S.toSASupp2.valA2) (D.saturatedFil.fiber (s, 1))) := by
  have hp:((s, 1):K × K) ≠ 0 := by simp
  refine (L2F.zId6 (sgIffMat hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.sum3 hp, D.sum3 hp, hz, L2F.addE, L2F.mul2, S.valEqMat, valEqZero267, mul_zero, zero_add]
omit hc h₀ in
/-- 核对fiber与APF.RMA.box相等 -/
theorem onePt19 {x y x' y':K[X]} (hG:G ≤ ∑ v, n v)
    (h:NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l (∑ v, n v-G) x y)
    (h':NatVAdd n Finset.univ (fun v => (b v:OnePoint K)) l (∑ v, n v+G) x' y')
    (hd:x*y'-y*x' = elimSplit n Finset.univ fun v => (b v:OnePoint K)) {f f':K[X]} (hf:IsCoprime f f')
    (hparA:f*y = f'*x) (s:K) :
    D'.saturatedFil.fiber (s, 1) = (APF.RMA.box (((2*G:ℕ):ℝ≥0) • S.isWtIffFilter (onePt4 f f' s)) (D.saturatedFil.fiber (s, 1))) := by
  obtain ⟨g, hc, e₀, e₁⟩ := nullCondId (inj23 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := evalEqEval (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, hparA]) s
  rw [val73 hS hg hg' hy hz hc h₀, S.valEqMat, v₀, v₁]
  rfl
end APF.ResGeo.RatOnePt
end
end

/- P.M14729 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 归纳，把二重和化为有限和 -/
theorem range132 (a:ℕ → ℝ) (q:ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d+1), a j = ∑ j ∈ Finset.range q, (q-j:ℝ)*a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring
/-- 归纳，将有限和化为s*(s-1)/2 -/
theorem rangeEqMul2 (s:ℕ): ∑ j ∈ Finset.range s, (j:ℝ) = s*(s-1)/2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
/-- 二元型滤过中有x.step a=⊤ -/
theorem stepEqTop5 {x:M.F} {R:ℕ} (h:IntStep x R) {a:ℝ} (ha:a ≤ -R):x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)
/-- 将有限和化为onePt11 x c -/
theorem range61 {x:M.F} {c:ℕ} (h:IntStep x c) :
    ∑ j ∈ Finset.range (2*c), (M.mass-rank (x.step (c-j))) = onePt11 x c := by
  rw [Finset.sum_sub_distrib, ← h.addEqRange, onePt11]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring
/-- 将有限和化为onePt10 x c -/
theorem range129 {x:M.F} {c:ℕ} (h:IntStep x c) :
    ∑ j ∈ Finset.range (2*c), (j:ℝ)*(M.mass-rank (x.step (c-j))) = onePt10 x c := by
  have e: ∑ j ∈ Finset.range (2*c), (2*(c-j:ℝ)-1)*rank (x.step (c-j)) =
      (2*c-1)*(x.mom1+c*M.mass)-2 * ∑ j ∈ Finset.range (2*c), (j:ℝ)*rank (x.step (c-j)) := by
    rw [h.addEqRange, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [onePt10, h.powEqRk, e, rangeEqMul2]
  push_cast
  ring
/-- 逐项，把二重和化为差 -/
theorem rangeEqMul {x:M.F} {c:ℕ} (h:IntStep x c) {q:ℕ} (hq:2*c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d+1), (M.mass-rank (x.step (c-j))) =
      q*onePt11 x c-onePt10 x c := by
  rw [range132, ← range61 h, ← range129 h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have:(2*c:ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [stepEqTop5 h (by linarith), FMS.mass, sub_self, mul_zero]
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M13422 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {n:ℕ}
/-- 取值为MvPolynomial (Fin 3) K -/
abbrev MvPCarrier (K:Type) [Field K]:Type := MvPolynomial (Fin 3) K
/-- 用求和定义degNeEval -/
def degNeEval (l:Fin 3 → K):MvPCarrier K := ∑ i, MvPolynomial.C (l i)*MvPolynomial.X i
/-- 用连乘定义mvPMat2 -/
def mvPMat2 (g:Matrix (Fin 3) (Fin 3) K) (m:Fin 3 → ℕ):MvPCarrier K := ∏ r, degNeEval (g r)^m r
/-- 取二元型滤过中的连乘 -/
def optionLeftEqZero (K:Type) [Field K] (m:Fin 3 → ℕ):MvPCarrier K := ∏ r, MvPolynomial.X r^m r
/-- 用系数定义mat305 -/
def mat305 {ι:Type} (f:ι → MvPCarrier K) (n:ℕ):Matrix (ProjH n) ι K := fun m j =>
  (f j).coeff (Finsupp.equivFunOnFinite.symm m.1)
/-- 按定义，把mat210 g n化为mat305 -/
theorem mat376 (g:Matrix (Fin 3) (Fin 3) K) (n:ℕ):mat210 g n = mat305 (fun m:ProjH n => mvPMat2 g m.1) n :=
  rfl
/-- 化简得m.1 0+m.1 1+m.1 2=n -/
theorem pEqRange (m:ProjH n):m.1 0+m.1 1+m.1 2 = n := by
  simpa [Fin.sum_univ_three] using (Finset.mem_piAntidiag.1 m.2).1
/-- 将optionLeftEqZero化为单项式 -/
theorem mvP25 (m:Fin 3 → ℕ):optionLeftEqZero K m = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) 1 := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp [optionLeftEqZero]
/-- 推出(degNeEval l).IsHomogeneous 1 -/
theorem isHom6 (l:Fin 3 → K):(degNeEval l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i
/-- 推出(degNeEval l^j).IsHomogeneous j -/
theorem isHom32 (l:Fin 3 → K) (j:ℕ):(degNeEval l^j).IsHomogeneous j := by
  simpa using (isHom6 l).pow j
/-- 推出(mvPMat2 g m.1).IsHomogeneous n -/
theorem isHomAux12 (g:Matrix (Fin 3) (Fin 3) K) (m:ProjH n):(mvPMat2 g m.1).IsHomogeneous n := by
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun r => degNeEval (g r)^m.1 r) m.1
    fun r _ => isHom32 (g r) _
  rwa [(Finset.mem_piAntidiag.1 m.2).1] at h
/-- 分类，将F展开为系数和 -/
theorem fEqCoeff2 {F:MvPCarrier K} (hF:F.IsHomogeneous n) :
    F = ∑ m:ProjH n, F.coeff (Finsupp.equivFunOnFinite.symm m.1) • optionLeftEqZero K m.1 := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, mvP25, MvPolynomial.coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Equiv.symm_apply_eq]
  by_cases hd:d.degree = n
  · have hm:(d:Fin 3 → ℕ) ∈ Finset.piAntidiag Finset.univ n := by
      simpa [Finsupp.degree_eq_sum] using hd
    rw [Finset.sum_eq_single (⟨d, hm⟩:ProjH n)
      (fun m _ h => ite_eq_right fun e => h (by exact Subtype.ext e)) (by simp)]
    rw [ite_eq_left (by rfl), Finsupp.equivFunOnFinite_symm_coe]
  · rw [hF.coeff_eq_zero hd]
    refine (Finset.sum_eq_zero fun m _ => ite_eq_right fun e => hd ?_).symm
    have := (Finset.mem_piAntidiag.1 m.2).1
    rw [e] at this
    simpa [Finsupp.degree_eq_sum] using this
/-- 将系数和化为T F -/
theorem coeff89 (T:MvPCarrier K →ₗ[K] K) {F:MvPCarrier K} (hF:F.IsHomogeneous n) :
    ∑ m:ProjH n, T (optionLeftEqZero K m.1)*F.coeff (Finsupp.equivFunOnFinite.symm m.1) = T F := by
  conv_rhs => rw [fEqCoeff2 hF]
  simp [mul_comm]
/-- 将代数求值展开为连乘 -/
theorem evalEqMap8 {A:Type} [CommRing A] [Algebra K A] (f:Fin 3 → A) (m:Fin 3 → ℕ) :
    MvPolynomial.aeval f (optionLeftEqZero K m) = ∏ r, f r^m r := by
  simp [optionLeftEqZero]
/-- 把代数求值化为degNeEval -/
theorem mvPEqMat3 (γ:Matrix (Fin 3) (Fin 3) K) (l:Fin 3 → K) :
    MvPolynomial.aeval (fun r => degNeEval (γ r)) (degNeEval l) = degNeEval (Matrix.vecMul l γ) := by
  simp only [degNeEval, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
/-- 逐点证mat210保持乘法 -/
theorem mul107 (g γ:Matrix (Fin 3) (Fin 3) K) (n:ℕ):mat210 (g*γ) n = mat210 γ n*mat210 g n := by
  ext m m'
  have h := coeff89 ((MvPolynomial.lcoeff K (Finsupp.equivFunOnFinite.symm m.1)) ∘ₗ
    (MvPolynomial.aeval fun r => degNeEval (γ r)).toLinearMap) (isHomAux12 g m')
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, evalEqMap8, MvPolynomial.lcoeff_apply] at h
  refine Eq.trans ?_ h.symm
  simp only [mvPMat2, map_prod, map_pow, mvPEqMat3]
  rfl
/-- 用外延性证mat210为一 -/
theorem matEqOne22 (n:ℕ):mat210 (1:Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have:mvPMat2 (1:Matrix (Fin 3) (Fin 3) K) m'.1 = optionLeftEqZero K m'.1 := by
    simp [mvPMat2, optionLeftEqZero, degNeEval, Matrix.one_apply, apply_ite MvPolynomial.C]
  rw [mat376, mat305, this, mvP25, MvPolynomial.coeff_monomial, Matrix.one_apply]
  exact if_congr ((Equiv.injective _).eq_iff.trans (Subtype.ext_iff.symm.trans eq_comm)) rfl rfl
/-- 改写证逆像为底元 -/
theorem comapEqBot10 {g:Matrix (Fin 3) (Fin 3) K} (hg:g.det ≠ 0) (n:ℕ) :
    comap (mat210 g n) (⊥ : M.Sub (ProjH n)) = ⊥ :=
  comapSmEqBot (s := mat210 g⁻¹ n) (by rw [← mul107, Matrix.mul_nonsing_inv g hg.isUnit, matEqOne22])
/-- 双射换元核对两个和式 -/
theorem sumEqRange4 (f:ℕ → ℝ) (n:ℕ) :
    ∑ m:ProjH n, f (m.1 0) = ∑ d ∈ Finset.range (n+1), ∑ j ∈ Finset.range (d+1), f j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun m _ => ⟨m.1 0+m.1 1, m.1 0⟩)
    (fun a ha => ⟨![a.2, a.1-a.2, n-a.1], ?_⟩) (fun m _ => ?_) (by simp) (fun m _ => ?_) (fun a ha => ?_)
    fun _ _ => rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_three, Finset.mem_univ, implies_true, and_true]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  · have := pEqRange m
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · have := pEqRange m
    ext r
    fin_cases r <;> simp
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at ha
    obtain ⟨d, j⟩ := a
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Sigma.mk.injEq, heq_eq_eq, and_true] at ha ⊢
    omega
/-- 环化简求Fintype.card的值 -/
theorem cardEqAdd3 (n:ℕ):(Fintype.card (ProjH n):ℝ) = ((n+2).choose 2:ℕ) := by
  have h := sumEqRange4 (fun _ => 1) n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_choose_two]
  push_cast
  rw [Finset.sum_add_distrib, rangeEqMul2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring
/-- 化简证计算rank在顶元处的值 -/
theorem subEqAdd2 {g:Matrix (Fin 3) (Fin 3) K} (hg:g.det ≠ 0) {z:M.F} {R:ℕ} (hz:IntStep z R)
    (hn:2*R ≤ n+1) :
    rank (⊤ : M.Sub (ProjH n))-rank (sub63 g z R n) = (n+1)*onePt11 z R-onePt10 z R := by
  have h := rangeEqMul hz hn
  rw [← sumEqRange4 fun j => M.mass-rank (z.step (R-j)), Finset.sum_sub_distrib] at h
  rw [sub63, ComapEqTrunc.subInfBotEq (comapEqBot10 hg n), sum7, rankmass]
  simpa using h
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M38815 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {n:ℕ}
/-- 用和定义suppIdeal -/
def suppIdeal (H:Matrix (Fin 3) (Fin 3) K):MvPCarrier K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2))+X*C (C (H r 0)*X+C (H r 1))
/-- 环化简，将suppIdeal化为和 -/
theorem mat159 (H:Matrix (Fin 3) (Fin 3) K) (l:Fin 3 → K):suppIdeal H (degNeEval l) =
    C (C (Matrix.vecMul l H 2))+X*C (C (Matrix.vecMul l H 0)*X+C (Matrix.vecMul l H 1)) := by
  simp only [suppIdeal, degNeEval, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring
/-- 归纳时用d控制次数 -/
theorem coeffLe (H:Matrix (Fin 3) (Fin 3) K) (F:MvPCarrier K) (d:ℕ) :
    ((suppIdeal H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [suppIdeal, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, suppIdeal, MvPolynomial.aeval_X, ← suppIdeal, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)
/-- 给出二元型滤过条件 -/
abbrev MatCoeffCarrier (q:ℕ):Type := Σ d:Fin q, Fin (d+1)
/-- 用系数定义mat371 -/
def mat371 {ι:Type} (H:Matrix (Fin 3) (Fin 3) K) (q:ℕ) (f:ι → MvPCarrier K):Matrix (MatCoeffCarrier q) ι K := fun a j =>
  ((suppIdeal H (f j)).coeff a.1).coeff a.2
/-- 由mat371构造mat276 -/
def mat276 (H:Matrix (Fin 3) (Fin 3) K) (q n:ℕ):Matrix (MatCoeffCarrier q) (ProjH n) K := mat371 H q fun m => optionLeftEqZero K m.1
/-- 用外延性，将积写作mat371值 -/
theorem mat321 {ι:Type} (H:Matrix (Fin 3) (Fin 3) K) (q:ℕ) {f:ι → MvPCarrier K}
    (hf: ∀ j, (f j).IsHomogeneous n):mat276 H q n*mat305 f n = mat371 H q f := by
  ext a j
  exact coeff89 (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (suppIdeal H).toLinearMap) (hf j)
/-- 通过sub55构造smE -/
def smE (q:ℕ) (A: ∀ e, M.Sub (Fin e)):M.Sub (MatCoeffCarrier q) :=
  ComapEqTrunc.sub55 (fun (d:Fin q) (i:Fin (d+1)) => (⟨d, i⟩:MatCoeffCarrier q)) fun d => A (d+1)
/-- 用量化式刻画x∈(smE q A).1 -/
theorem smIffAdd {q:ℕ} {A: ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (smE q A).1 ↔ ∀ d:Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d+1)).1 := ComapEqTrunc.iffApp _
/-- 将sub50展开为有限和 -/
theorem smIdEqRange (q:ℕ) (A: ∀ e, M.Sub (Fin e)) :
    sub50 (smE q A) = ∑ d ∈ Finset.range q, sub50 (A (d+1)) := by
  rw [smE, sum135 Function.bijective_id, Finset.sum_range fun d => sub50 (A (d+1))]
/-- 将下确界写作smE值 -/
theorem smIdId {V:Type} [Fintype V] (q:ℕ) (A:V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, smE q (A v) = smE q fun e => ⨅ v, A v e :=
  aEqB fun _ => by simp only [ComapEqTrunc.iffInf, smIffAdd]; exact forall_comm
/-- 选取f控制f.degree -/
theorem degEqPow2 {H:Matrix (Fin 3) (Fin 3) K} {l:Fin 3 → K} {g:Matrix (Fin 2) (Fin 2) K} {c:K}
    (hl:Matrix.vecMul l H = ![c*g 0 0, c*g 0 1, 0]) (j:ℕ) (F:MvPCarrier K) (d:ℕ) :
    ∃ f:K[X], f.degree < (d+1-j:ℕ) ∧ (suppIdeal H (degNeEval l^j*F)).coeff d = rowPoly g 0^j*f := by
  have e:suppIdeal H (degNeEval l) = C (rowPoly g 0)*C (C c)*X := by
    simp only [mat159, hl, rowPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c^j) _).trans (coeffLe H F (d-j))
    exact sm28.degLtE (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _
/-- 用smE控制映射 -/
theorem matLeSm {H g:Matrix (Fin 3) (Fin 3) K} {g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0) {c:K}
    (hl:Matrix.vecMul (g 0) H = ![c*g' 0 0, c*g' 0 1, 0]) (z:M.F) (R q n:ℕ) :
    (sub63 g z R n).map (mat276 H q n) ≤ smE q (sm28.maxIdealMem g' fun j => z.step (R-j)) := by
  rw [sub63, SMS.Sub.hIdL, mat376, mat321 H q (isHomAux12 g)]
  rintro _ ⟨x, hx, rfl⟩
  refine smIffAdd.2 fun d => ?_
  have e:(fun i => arAct M.W (mat371 H q fun m:ProjH n => mvPMat2 g m.1) x ⟨d, i⟩) =
      ∑ m:ProjH n, sm28.inlE (d+1) ((suppIdeal H (mvPMat2 g m.1)).coeff d) (x m) := by
    funext i
    rw [arEqSum, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := degEqPow2 hl (m.1 0) (degNeEval (g 1)^m.1 1*degNeEval (g 2)^m.1 2) d
  rw [mvPMat2, Fin.prod_univ_three, mul_assoc, e]
  refine sm28.inlMem hg' _ (fun r hr => z.anti ?_ ((iffEquiv _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M07587 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K]
/-- 验证积满足suppIdeal -/
theorem mul620 {H:Matrix (Fin 3) (Fin 3) K} (hH:H.det ≠ 0) :
    suppIdeal H (degNeEval (H⁻¹ 0)) = X*C X ∧ suppIdeal H (degNeEval (H⁻¹ 1)) = X ∧ suppIdeal H (degNeEval (H⁻¹ 2)) = 1 := by
  have h: ∀ r, Matrix.vecMul (H⁻¹ r) H = (1:Matrix (Fin 3) (Fin 3) K) r := fun r =>
    congrFun (Matrix.nonsing_inv_mul H hH.isUnit) r
  simp [mat159, h]
/-- 改写证环化简得t∣a*b-1 -/
theorem tDvdMul {A:Type} [CommRing A] {t a b:A} (ha:t ∣ a-1) (hb:t ∣ b-1):t ∣ a*b-1 := by
  rw [show a*b-1 = a*(b-1)+(a-1) by ring]
  exact dvd_add (hb.mul_left a) ha
/-- 选取u满足u.IsHomogeneous -/
theorem isHomDvdSub {H H':Matrix (Fin 3) (Fin 3) K} (hH:H.det ≠ 0) {l:Fin 3 → K}
    (h₁:Matrix.vecMul l H 2 = 1) (h₀:Matrix.vecMul l H' 2 = 0) (q:ℕ) :
    ∃ u:MvPCarrier K, u.IsHomogeneous q ∧ X^q ∣ suppIdeal H u-1 ∧ X ∣ suppIdeal H' u := by
  refine ⟨degNeEval (H⁻¹ 2)^q-(degNeEval (H⁻¹ 2)-degNeEval l)^q, ?_, ?_, ?_⟩
  · refine (isHom32 _ q).sub ?_
    simpa using ((isHom6 _).sub (isHom6 l)).pow q
  · simp only [map_sub, map_pow, (mul620 hH).2.2, one_pow, sub_sub_cancel_left, mat159 H l, h₁,
      C_1, sub_add_cancel_left]
    have hd : (X:K[X][X]) ∣ -(X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1))) := by
      exact dvd_neg.2 (dvd_mul_right (X:K[X][X]) (C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1))))
    have he := pow_dvd_pow_of_dvd hd q
    exact dvd_neg.2 he
  · have h := map_dvd (suppIdeal H') (sub_dvd_pow_sub_pow (degNeEval (H⁻¹ 2)) (degNeEval (H⁻¹ 2)-degNeEval l) q)
    rw [sub_sub_cancel, mat159, h₀, C_0, C_0, zero_add] at h
    exact (dvd_mul_right _ _).trans h
variable {P:Type} [Fintype P] [DecidableEq P] {H:P → Matrix (Fin 3) (Fin 3) K} (hH: ∀ x, (H x).det ≠ 0)
  (mat15: ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH mat15
/-- 选取u满足u.IsHomogeneous -/
theorem exMonicEval (q:ℕ) (x:P): ∃ u:MvPCarrier K, u.IsHomogeneous ((Fintype.card P-1)*(q*q)) ∧
    ∀ y, X^q ∣ suppIdeal (H y) u-if y = x then 1 else 0 := by
  have h: ∀ y, ∃ u:MvPCarrier K, y ≠ x → u.IsHomogeneous q ∧ X^q ∣ suppIdeal (H x) u-1 ∧ X ∣ suppIdeal (H y) u := fun y => by
    by_cases hy:y = x
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨l, h₁, h₀⟩ := mat15 x y (Ne.symm hy)
      obtain ⟨u, hu⟩ := isHomDvdSub (hH x) h₁ h₀ q
      exact ⟨u, fun _ => hu⟩
  choose u hu using h
  refine ⟨∏ y ∈ Finset.univ.erase x, u y^q, ?_, fun y => ?_⟩
  · have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => u y^q) (fun _ => q*q)
      fun y hy => (hu y (Finset.ne_of_mem_erase hy)).1.pow q
    simpa using this
  rw [map_prod]
  split_ifs with hy
  · subst hy
    refine Finset.prod_induction _ (fun a => X^q ∣ a-1) (fun _ _ => tDvdMul) (by simp) fun w hw => ?_
    rw [map_pow]
    exact (hu w (Finset.ne_of_mem_erase hw)).2.1.trans (sub_one_dvd_pow_sub_one _ q)
  · rw [sub_zero]
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩))
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (hu y hy).2.2 q
/-- 选取矩阵实现积等式 -/
theorem mat353 (q:ℕ) {n:ℕ} (hn:(Fintype.card P-1)*(q*q)+q ≤ n) :
    ∃ S:P → Matrix (ProjH n) (MatCoeffCarrier q) K, ∀ x y, mat276 (H x) q n*S y = if x = y then 1 else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  choose u hu hu' using exMonicEval hH mat15 q
  let F:P → MatCoeffCarrier q → MvPCarrier K := fun y a => u y*mvPMat2 (H y)⁻¹ ![a.2, a.1-a.2, q+s-a.1]
  have hom: ∀ y a, (F y a).IsHomogeneous ((Fintype.card P-1)*(q*q)+q+s) := fun y a => by
    have := a.1.2
    have := a.2.2
    rw [add_assoc]
    refine (hu y).mul (isHomAux12 _ ⟨_, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩⟩)
    rw [Fin.sum_univ_three]
    change (a.2:ℕ)+(a.1-a.2)+(q+s-a.1) = q+s
    omega
  refine ⟨fun y => mat305 (F y) _, fun x y => ?_⟩
  rw [mat321 _ _ (hom y)]
  ext a b
  have h := X_pow_dvd_iff.1 ((hu' y x).mul_right (suppIdeal (H x) (mvPMat2 (H y)⁻¹ ![b.2, b.1-b.2, q+s-b.1]))) a.1 a.1.2
  rw [sub_mul, ← map_mul, coeff_sub, sub_eq_zero] at h
  rw [mat371, h]
  split_ifs with hxy
  · subst hxy
    have e:suppIdeal (H x) (mvPMat2 (H x)⁻¹ ![b.2, b.1-b.2, q+s-b.1]) = C (X^(b.2:ℕ))*X^(b.1:ℕ) := by
      obtain ⟨h₀, h₁, h₂⟩ := mul620 (hH x)
      simp only [mvPMat2, Fin.prod_univ_three, map_mul, map_pow, h₀, h₁, h₂, one_pow, mul_one, mul_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm (X^_), mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 b.2.2)]
    obtain ⟨d, i⟩ := a
    obtain ⟨d', i'⟩ := b
    rw [one_mul, e, coeff_C_mul_X_pow]
    by_cases hd:d = d'
    · subst hd
      simp [Matrix.one_apply, coeff_X_pow, Fin.ext_iff]
    · simp [hd, Fin.val_ne_of_ne hd]
  · simp
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M76413 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由smE构造sub112 -/
abbrev sub112 (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R q:ℕ):M.Sub (MatCoeffCarrier q) :=
  smE q (sm28.maxIdealMem g fun j => z.step (R-j))
/-- 将sub50 A展开为有限和 -/
theorem range145 {e:ℕ} {A:M.Sub (Fin e)} {a:ℕ → ℝ} (h:rank A = ∑ j ∈ Finset.range e, a j) :
    sub50 A = ∑ j ∈ Finset.range e, (M.mass-a j) := by
  simp [sub50, h, rankmass]
/-- 逐项，将sub50化为差 -/
theorem mul666 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {z:M.F} {R:ℕ} (hz:IntStep z R) {q:ℕ}
    (hq:2*R ≤ q):sub50 (sub112 g z R q) = q*onePt11 z R-onePt10 z R := by
  rw [smIdEqRange, ← rangeEqMul hz hq]
  refine Finset.sum_congr rfl fun d _ => range145 ?_
  rw [sm28.maxIdealMem, ComapEqTrunc.subInfBotEq (ComapEqTrunc.comapEqBot2 (matNeZero2 hg _)), sum7,
    Finset.sum_range fun j => rank (z.step (R-j))]
variable [Infinite K]
/-- 环化简，把求和化为差 -/
theorem sum236 {k:ℕ} (D:Data M k) {s:K × K} (hs:s ≠ 0) {q:ℕ} (hq:2*D.sumR ≤ q) :
    ∑ v, sub50 (sub112 (D.g v) (D.z v) (D.R v) q)-sub50 (⨅ v, sub112 (D.g v) (D.z v) (D.R v) q) =
      onePt10 (D.saturatedFil.fiber s) D.sumR - ∑ v, onePt10 (D.z v) (D.R v) := by
  have hR: ∀ v, 2*D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁:sub50 (⨅ v, sub112 (D.g v) (D.z v) (D.R v) q) =
      q*onePt11 (D.saturatedFil.fiber s) D.sumR-onePt10 (D.saturatedFil.fiber s) D.sumR := by
    rw [smIdId, smIdEqRange, ← rangeEqMul (D.oneInfty hs) hq]
    exact Finset.sum_congr rfl fun d _ => range145 (D.range12 hs (d+1))
  have h₂:onePt11 (D.saturatedFil.fiber s) D.sumR = ∑ v, onePt11 (D.z v) (D.R v) := by
    simp only [onePt11, D.sum3 hs, Data.sumR, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => mul666 (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring
variable {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
omit [Infinite K] in
/-- 将card值化为p+1 -/
theorem cardEqAdd11:Fintype.card (OnePoint (ZMod p)) = p+1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)
/-- 用外延性，把求和化为差 -/
theorem matEqOnePt {y:OnePoint (ZMod p) → M.F} {R:ℕ} (hy: ∀ t, IntStep (y t) R) {q:ℕ}
    (hq:2*((p+1)*R) ≤ q) :
    ∑ t, sub50 (sub112 (toZeroMat (ptEmb p t)) (y t) R q)-sub50 (⨅ t, sub112 (toZeroMat (ptEmb p t)) (y t) R q) =
      onePt10 (onePtD (onePt7 p K) (onePt6 p y) R OnePoint.infty) ((p+1)*R) - ∑ t, onePt10 (y t) R := by
  let e:OnePoint (ZMod p) ≃ Fin (onePt7 p K).card :=
    (Equiv.ofBijective (fun t => (⟨ptEmb p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩:onePt7 p K))
      ⟨fun _ _ h => (ptEmb p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (onePt7 p K).equivFin
  let D := dPoints (onePt7 p K) (onePt6 p y) R
  have he: ∀ t, ((onePt7 p K).equivFin.symm (e t)).1 = ptEmb p t := fun t =>
    congrArg Subtype.val ((onePt7 p K).equivFin.symm_apply_apply _)
  have hg: ∀ t, D.g (e t) = toZeroMat (ptEmb p t) := fun t => congrArg toZeroMat (he t)
  have hz: ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, dPoints, onePt6, he, Function.leftInverse_invFun (ptEmb p).injective t, (hy t).zId]
  have hR:D.sumR = (p+1)*R := by
    rw [Data.sumR, ← e.sum_comp, ← cardEqAdd11]
    simp [D, dPoints]
  have h := sum236 D (valNeZero4 OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M62479 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
/-- 由Option构造IsAlgZero -/
abbrev IsAlgZero:Type := Option (OnePoint (ZMod p) × ZMod p)
/-- 由OnePoint构造PtA -/
abbrev PtA:Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p
variable {p}
/-- 逐分支定义oneMod17 -/
def oneMod17:PtA p → OnePoint (ZMod p) → IsAlgZero p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1+s*x.2)
/-- 对t归纳证oneMod17 x为单射 -/
theorem inj150 (x:PtA p):Function.Injective (oneMod17 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [oneMod17]
/-- 换指标证交换两重求和次序 -/
theorem sum388 (f:IsAlgZero p → ℝ): ∑ x, ∑ t, f (oneMod17 x t) = (p+1) * ∑ l, f l := by
  have one: ∀ g:OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s:ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift: ∀ s b:ZMod p, ∑ a, f (some (s, a+s*b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s*b)) fun a => f (some (s, a))
  have off: ∑ a, ∑ b, ∑ s:ZMod p, f (some (s, a+s*b)) = p * ∑ s:ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s:ZMod p) => f (some (s, a+s*_))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, oneMod17, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring
variable (K) in
/-- 由l.elim构造mat531 -/
def mat531 (l:IsAlgZero p):Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => mat165 p x.1 x.2
/-- 对j归纳证行列式非零 -/
theorem matNeZero51 (l:IsAlgZero p):(mat531 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [mat531]
  · induction j using OnePoint.rec <;> simp [mat531, mat165, Matrix.det_fin_three]
variable (K) in
/-- 逐分支定义fldE -/
def fldE:PtA p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]
/-- 对j归纳证行列式非零 -/
theorem det21 (x:PtA p):(fldE K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [fldE, Matrix.det_fin_three]
  · simp [fldE, Matrix.det_fin_three]
/-- 选取c实现Matrix.vecMul等式 -/
theorem matEqMul56 (x:PtA p) (t:OnePoint (ZMod p)): ∃ c:K, Matrix.vecMul (mat531 K (oneMod17 x t) 0) (fldE K x) =
    ![c*toZeroMat (ptEmb p t) 0 0, c*toZeroMat (ptEmb p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [mat531, oneMod17, fldE, ptEmb, toZeroMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [mat531, mat165, oneMod17, fldE, ptEmb, toZeroMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [mat531, mat165, oneMod17, fldE, ptEmb, toZeroMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [mat531, mat165, oneMod17, fldE, ptEmb, toZeroMat, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
/-- 使Matrix.vecMul与1相等 -/
theorem mat800 {H H':Matrix (Fin 3) (Fin 3) K} (h: ∃ i j, H i 2*H' j 2 ≠ H j 2*H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2*H' j 2-H j 2*H' i 2)⁻¹ • (H' j 2 • Pi.single i 1-H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring
/-- 归纳证使Matrix.vecMul与1相等 -/
theorem mat581 (x y:PtA p) (h:x ≠ y) :
    ∃ l, Matrix.vecMul l (fldE K x) 2 = 1 ∧ Matrix.vecMul l (fldE K y) 2 = 0 := by
  refine mat800 ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj: ∀ a b:ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [fldE]
  · induction j using OnePoint.rec <;> simp [fldE] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [fldE] at h₁ h₂
  · simp_all [fldE, Prod.ext_iff]
/-- 逐项证最终满足和条件 -/
theorem finLeInfPlace [Infinite K] {z:IsAlgZero p → M.F} {R:ℕ} (hz: ∀ l, IntStep (z l) R): ∀ᶠ n:ℕ in Filter.atTop,
    ((n+2).choose 2:ℕ)*M.mass-(n+1) * ∑ l, onePt11 (z l) R-p * ∑ l, onePt10 (z l) R +
      ∑ x, onePt10 (onePtD (onePt7 p K) (onePt6 p fun t => z (oneMod17 x t)) R OnePoint.infty) ((p+1)*R) ≤
    rank (⨅ l, sub63 (mat531 K l) (z l) R n:M.Sub (ProjH n)) := by
  classical
  set q := 2*((p+1)*R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (PtA p)-1)*(q*q)+q),
    Filter.eventually_ge_atTop (2*R)] with n hn hn'
  obtain ⟨S, hS⟩ := mat353 (det21 (K := K)) mat581 q hn
  have key := sumBd66 (fun l => sub63 (mat531 K l) (z l) R n) oneMod17 inj150
    (fun x => mat276 (fldE K x) q n) S hS (fun x t => sub112 (toZeroMat (ptEmb p t)) (z (oneMod17 x t)) R q)
    fun x t => matLeSm (by rw [matEqOne2]; exact one_ne_zero) (matEqMul56 x t).choose_spec _ R q n
  have line: ∀ l, sub50 (sub63 (mat531 K l) (z l) R n) = (n+1)*onePt11 (z l) R-onePt10 (z l) R := fun l =>
    subEqAdd2 (matNeZero51 l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => matEqOnePt (fun t => hz (oneMod17 x t)) le_rfl, Finset.sum_sub_distrib,
    sum388 fun l => onePt10 (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sub50, rankmass, cardEqAdd3] at key
  linarith
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M95702 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd
variable (N:Finset (OnePoint K)) (z:OnePoint K → M.F) {ξ η:monEnd Λ M}
/-- 分类时用和控制mat16 -/
theorem matBd57 (ξ η:monEnd Λ M):mat16 (APF.RMA.box ξ η) ≤ ξ.mat16+η.mat16 := by
  by_cases h:ξ.mat16+η.mat16 = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := OfLeInf.addBd18 ∅ (fun _ => 0) hξ hη
  simp only [TotalTop, rHEqSupp, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
/-- 推出MatEnd (APF.RMA.box ξ η) -/
theorem MatEnd.box (h:ξ.MatEnd) (h':η.MatEnd):MatEnd (APF.RMA.box ξ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (matBd57 ξ η)
/-- 推出MatEnd (a•ξ) -/
theorem MatEnd.smul (h:ξ.MatEnd) (a:ℝ≥0):MatEnd (a • ξ) :=
  (mat64 ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
/-- 用TotalTop控制和 -/
theorem addBd18 (h:ξ.MatEnd) (h':η.MatEnd):TotalTop N z ξ+TotalTop N z η ≤ TotalTop N z (APF.RMA.box ξ η) :=
  (OfLeInf.addBd18 N z h h').2
/-- 将TotalTop化为积 -/
theorem mul38 (a:ℝ≥0) (ξ:monEnd Λ M):TotalTop N z (a • ξ) = a*TotalTop N z ξ := by
  simp only [TotalTop, rHEqSupp, mul37, mat64, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
/-- 将TotalTop展开为有限和 -/
theorem mat49 (y:M.F):TotalTop N z (coeffEqSupp Λ y) = ∑ v ∈ N, cPair (z v) y := by
  simp only [TotalTop, rHEqSupp, mat50, matEqZero9, ENNReal.toReal_zero, sub_zero]
/-- 核验点与超平面中的d -/
theorem lowLimLe {M':FMS.{0} K} (d:FMS.LaxHom M M') (h:ξ.MatEnd) :
    (ξ.valPolyLe d).MatEnd ∧ TotalTop N z ξ ≤ TotalTop N (fun v => d.mapF (z v)) (ξ.valPolyLe d) := OfLeInf.lowLimLe N z d h
/-- 要求DegMat含fin及le -/
structure DegMat (N:Finset (OnePoint K)) (z:OnePoint K → M.F) (h:monEnd Λ M):Prop where
  fin:h.MatEnd
  le: ∀ ξ:monEnd Λ M, ξ.MatEnd → TotalTop N z ξ ≤ cPair ξ h
  eq:TotalTop N z h = radius h^2
variable {N z} {h h':monEnd Λ M}
/-- 线性组合估计差的上界 -/
theorem DegMat.powLeDist (H:DegMat N z h) (hξ:ξ.MatEnd):2*TotalTop N z ξ-radius ξ^2 ≤ radius h^2-dist ξ h^2 := by
  linarith [H.le ξ hξ, intIoi ξ h]
/-- 线性组合证双向比较得ξ=h -/
theorem DegMat.sId3 (H:DegMat N z h) (hξ:ξ.MatEnd) (h₁:radius h^2 ≤ 2*TotalTop N z ξ-radius ξ^2):ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.powLeDist hξ]) (sq_nonneg _)))
/-- 用和式控制差 -/
private theorem subLeDist34 (N:Finset (OnePoint K)) (z z':OnePoint K → M.F) (ξ η:monEnd Λ M) :
    (TotalTop N z ξ-TotalTop N z' ξ)-(TotalTop N z η-TotalTop N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v))*dist ξ η := by
  have := Finset.sum_le_sum fun v (_:v ∈ N) => subLeDist7 ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [TotalTop]
  linarith
/-- 用和式控制dist h h' -/
theorem DegMat.filterLeDist {z':OnePoint K → M.F} (H:DegMat N z h) (H':DegMat N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq:dist h h'*dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v))*dist h h' := by
    linarith [subLeDist34 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, intIoi h h', matE h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
/-- 线性组合证差的上下界 -/
theorem DegMat.powLeDist2 {z':OnePoint K → M.F} (H:DegMat N z h) (H':DegMat N z' h') :
    0 ≤ radius h'^2-radius h^2-2*(TotalTop N z' h-TotalTop N z h) ∧
      radius h'^2-radius h^2-2*(TotalTop N z' h-TotalTop N z h) ≤ 2*(∑ v ∈ N, dist (z v) (z' v))^2 := by
  refine ⟨by linarith [H'.powLeDist H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [subLeDist34 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, intIoi h h', matE h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v)-dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end monEnd
/-- 构造monEnd.DegMat所需见证 -/
theorem Data.eEnd {k:ℕ} (D:Data M k) (Λ:Frobenius K) (N:Finset (OnePoint K)) (z:OnePoint K → M.F)
    (nd:Fin k → OnePoint K) (hN: ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg: ∀ v, D.degNeEval v (homCoords (nd v)) = 0)
    (hz: ∀ v, D.z v = z (nd v)):monEnd.DegMat N z (D.saturatedFil.sMonEnd3 Λ 0) := by
  have enum:OfLeInf.OneInj N nd := ⟨OfLeInf.inj27 D hg, hN⟩
  have fin:(D.saturatedFil.sMonEnd3 Λ 0).MatEnd := (D.saturatedFil.matRealLe 0).1
  exact ⟨fin, fun _ => OfLeInf.matBd85 D Λ hg enum hz,
    ((OfLeInf.matBd85 D Λ hg enum hz fin).trans_eq (matEqPow _)).antisymm (OfLeInf.powBd308 D Λ hg enum hz)⟩
end BinFm
end APF
end
end

/- P.M41737 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
namespace LeZero
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
/-- 用和控制差 -/
theorem subLeDist29 (s:OnePoint K) (z z':M.F) (ξ finIdx:monEnd Λ M) :
    monEnd.intSubr s z ξ-monEnd.intSubr s z' finIdx ≤ dist z z'*radius ξ+radius z'*dist ξ finIdx := by
  linarith [monEnd.subLeDist ξ s z z', monEnd.subLeDist5 ξ finIdx s z']
/-- 由dist_self推得tendstoGtMat2 -/
theorem tendstoGtMat2 {α:Type*} {l:Filter α} (s:OnePoint K) {z:α → M.F} {y:M.F} {ξ:α → monEnd Λ M}
    {η:monEnd Λ M} (hz:Tendsto z l (𝓝 y)) (hξ:Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => monEnd.intSubr s (z i) (ξ i)) l (𝓝 (monEnd.intSubr s y η)) := by
  have up:Tendsto (fun i => monEnd.intSubr s y η+(dist (z i) y*radius (ξ i)+radius y*dist (ξ i) η)) l
      (𝓝 (monEnd.intSubr s y η+(dist y y*radius η+radius y*dist η η))) := by
    unfold radius
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low:Tendsto (fun i => monEnd.intSubr s y η-(dist y (z i)*radius η+radius (z i)*dist η (ξ i))) l
      (𝓝 (monEnd.intSubr s y η-(dist y y*radius η+radius y*dist η η))) := by
    unfold radius
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [subLeDist29 s y (z i) η (ξ i)]) fun i => by linarith [subLeDist29 s (z i) y (ξ i) η]
/-- 展开证明tendstoGtLim -/
theorem tendstoGtLim {α X:Type*} [MetricSpace X] [RMA X] {l:Filter α} {x y:α → X} {a b:X}
    (hx:Tendsto x l (𝓝 a)) (hy:Tendsto y l (𝓝 b)):Tendsto (fun i => cPair (x i) (y i)) l (𝓝 (cPair a b)) := by
  unfold cPair radius
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2
variable {N:Finset (OnePoint K)} {z:ℕ → OnePoint K → M.F} {y:OnePoint K → M.F} {h:ℕ → monEnd Λ M}
/-- 化简得CauchySeq h -/
theorem cauchySeqA (H: ∀ n, monEnd.DegMat N (z n) (h n)) (hz: ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum:Tendsto (fun m:ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v hvAux =>
      ((hz v hvAux).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v hvAux).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).filterLeDist (H m.2)) sum)
/-- 双向比较得monEnd.DegMat N y g -/
theorem matLeTendsto (H: ∀ n, monEnd.DegMat N (z n) (h n)) (hz: ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g:monEnd Λ M} (hg:Tendsto h atTop (𝓝 g)):monEnd.DegMat N y g := by
  have le: ∀ ξ:monEnd Λ M, ξ.MatEnd → monEnd.TotalTop N y ξ ≤ cPair ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v hvAux =>
      tendstoGtMat2 v (hz v hvAux) tendsto_const_nhds).sub_const ξ.rHEqSupp) (tendstoGtLim tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg:Tendsto (fun n => (h n).rHEqSupp) atTop (𝓝 (∑ v ∈ N, monEnd.intSubr v (y v) g-cPair g g)) := by
    refine ((tendsto_finsetSum N fun v hvAux => tendstoGtMat2 v (hz v hvAux) hg).sub (tendstoGtLim hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [monEnd.TotalTop] at this
    rw [matEqPow]
    linarith
  have Dg:Tendsto (fun n => (h n).mat16) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, monEnd.intSubr v (y v) g-cPair g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have rankBd2 := (g.matLeLiminf h hg).trans_eq Dg.liminf_eq
  have fin:g.MatEnd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rankBd2
  have curBd:g.rHEqSupp ≤ ∑ v ∈ N, monEnd.intSubr v (y v) g-cPair g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) rankBd2
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (matEqPow g)) ?_⟩
  rw [monEnd.TotalTop, ← matEqPow]
  linarith
omit [Infinite K] in
/-- 把up的加法改为迭代 -/
theorem lamMemAdd (f:ℕ) (s:OnePoint K):Λ.up (f+1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl
omit [Infinite K] in
/-- 分情形得Λ.up 0 s=s -/
theorem onePtE2 (s:OnePoint K):Λ.up 0 s = s := by
  cases s <;> rfl
omit [Infinite K] in
/-- 用幂律得Λ.Q (f+1)=Λ.q*Λ.Q f -/
theorem addEqMul6 (f:ℕ):Λ.Q (f+1) = Λ.q*Λ.Q f := by simp [Frobenius.Q, pow_succ']
omit [Infinite K] in
/-- 点与超平面中Λ.down f为单射 -/
theorem inj24 (f:ℕ):Function.Injective (Λ.down f) := Function.LeftInverse.injective (Λ.sId5 f)
/-- 归纳，将rHBd写作ξ.rHBd值 -/
theorem valBdE25 (f:ℕ) (ξ:monEnd Λ M) (s:OnePoint K):(monEnd.valBd3^[f] ξ).rHBd s = ξ.rHBd (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [onePtE2, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', monEnd.valBd15, ih, lamMemAdd f]
/-- 验证积满足cPair -/
theorem mat709 (f:ℕ) (ξ η:monEnd Λ M) (s:OnePoint K) (x:M.F) :
    cPair (monEnd.valBd3^[f] ξ) (monEnd.valBd3^[f] η) = cPair ξ η ∧ (monEnd.valBd3^[f] ξ).mat16 = Λ.Q f*ξ.mat16 ∧
      monEnd.intSubr s (Λ.Q f • x) (monEnd.valBd3^[f] ξ) = Λ.Q f*monEnd.intSubr (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Frobenius.Q, onePtE2]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := monEnd.mat252 (monEnd.valBd3^[f] ξ) (monEnd.valBd3^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', addEqMul6, mul_smul, lamMemAdd f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩
variable [DecidableEq (OnePoint K)]
/-- 逐项，将monEnd.TotalTop化为和 -/
theorem insertEqAdd {s:OnePoint K} (hs:s ∉ N) {y':OnePoint K → M.F} (e: ∀ v ∈ N, y' v = y v) (ξ:monEnd Λ M) :
    monEnd.TotalTop (insert s N) y' ξ = monEnd.intSubr s (y' s) ξ+monEnd.TotalTop N y ξ := by
  rw [monEnd.TotalTop, monEnd.TotalTop, Finset.sum_insert hs, Finset.sum_congr rfl fun v hvAux => congrArg (monEnd.intSubr v · ξ) (e v hvAux),
    (add_sub_assoc)]
/-- 将monEnd.TotalTop化为积 -/
theorem imEqMul (f:ℕ) (N:Finset (OnePoint K)) (y:OnePoint K → M.F) (ξ:monEnd Λ M) :
    monEnd.TotalTop (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (monEnd.valBd3^[f] ξ) = Λ.Q f*monEnd.TotalTop N y ξ := by
  have con := fun s x => (mat709 f ξ ξ s x).2.2
  simp only [monEnd.TotalTop, monEnd.rHEqSupp, (mat709 f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (inj24 f).injOn, Frobenius.sId5, mul_sub, Finset.mul_sum]
/-- 化简得monEnd.DegMat N y g -/
theorem starPosSpec (f:ℕ) {g:monEnd Λ M}
    (H:monEnd.DegMat (N.image (Λ.down f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • monEnd.valBd3^[f] g)) :
    monEnd.DegMat N y g := by
  have Q:(0:ℝ) < Λ.Q f := Λ.starPos f
  have spec := fun ξ η:monEnd Λ M => mat709 f ξ η OnePoint.infty 0
  have fin: ∀ ξ:monEnd Λ M, (monEnd.valBd3^[f] ξ).MatEnd ↔ ξ.MatEnd := fun ξ => by
    simp [monEnd.MatEnd, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.starPos f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.starPos f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [imEqMul, matE2, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [monEnd.mul38, imEqMul, ← matEqPow, mat9, (spec g g).1, matEqPow, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)
end LeZero
end BinFm
end APF
end
end

/- P.M25508 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
namespace LeZero
variable {K:Type} [Field K] {M:FMS.{0} K} (Λ:Frobenius K)
/-- 用数乘定义lab -/
def lab (f:ℕ) (x:OneFil M):OneFil M := (Λ.Q f)⁻¹ • roundedTruncation (f*Λ.q^f) (Λ.Q f • x)
/-- 由lab推得labEqZ -/
theorem labEqZ (f:ℕ) (x:OneFil M):Λ.Q f • lab Λ f x = roundedTruncation (f*Λ.q^f) (Λ.Q f • x) := by
  rw [lab, ← mul_smul, mul_inv_cancel₀ (Λ.starPos f).ne', one_smul]
/-- 由截断误差控制距离 -/
theorem distBd73 (f:ℕ) (x:OneFil M):dist (lab Λ f x) x ≤ √M.mass/Λ.Q f+dist (x.truncate f) x := by
  have Q := (Λ.starPos f).ne'
  have clip:(Λ.Q f • x).truncate (f*Λ.q^f:ℕ) = Λ.Q f • x.truncate f := by
    rw [← L2F.mul66 Q, Frobenius.Q, Nat.cast_mul, mul_comm]
  have round := L2F.distLeMul (θ := 0) one_pos (Λ.Q f • x.truncate f)
  refine (dist_triangle _ (x.truncate f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.starPos f)), ← RMA.distE, labEqZ, roundedTruncation, clip, dist_comm]
  exact round.trans_eq (one_mul _)
/-- 化简证(lab的收敛性 -/
theorem tendstoGtLab (hq:1 < Λ.q) (x:OneFil M):Tendsto (lab Λ · x) atTop (𝓝 x) := by
  have Q:Tendsto (fun f => (Λ.Q f:ℝ)) atTop atTop := by
    simpa only [Frobenius.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((L2F.tendstoGeTop x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (distBd73 Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.mass).add clip
variable [Infinite K] (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M)
/-- 用数乘定义eNNRealId -/
def eNNRealId (f:ℕ):monEnd Λ M := (Λ.Q f)⁻¹ • (frobD Λ N z f).saturatedFil.sMonEnd3 Λ f
/-- 把rHBd化为frobFiber -/
theorem sMonEndEq (f:ℕ) (s:OnePoint K):(eNNRealId Λ N z f).rHBd s = frobFiber Λ N z s f := by
  rw [eNNRealId, monEnd.matMatIdEq, SaturatedFil.matUniqueEq, frobFiber]
/-- 用prop推出monEnd.DegMat -/
theorem labGt2 (f:ℕ):monEnd.DegMat N (fun v => lab Λ f (z v)) (eNNRealId Λ N z f) := by
  classical
  refine BinFm.LeZero.starPosSpec f ?_
  have e:Λ.Q f • monEnd.valBd3^[f] (eNNRealId Λ N z f) = (frobD Λ N z f).saturatedFil.sMonEnd3 Λ 0 := monEnd.sMonStepEq _ _ fun s => by
    rw [monEnd.matMatIdEq, BinFm.LeZero.valBdE25, sMonEndEq, frobFiber, ← mul_smul, mul_inv_cancel₀ (Λ.starPos f).ne', one_smul,
      Λ.sId7, SaturatedFil.matUniqueEq, Λ.sId9]
  rw [e]
  refine Data.eEnd _ Λ _ _ (fun v => ((N.image (Λ.down f)).equivFin.symm v).1) (fun v => ⟨fun hvAux => ?_, ?_⟩)
    (fun v => (matIff5 _ _).2 rfl) fun v => (labEqZ ..).symm
  · exact ⟨(N.image (Λ.down f)).equivFin ⟨v, hvAux⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _
omit [Infinite K] in
/-- 核对oneMat对fiber的影响 -/
theorem negOneNegNeZeroEq (c:SaturatedFil M) (s:OnePoint K):c.fiber (oneMat (toZeroMat s)) = c.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · refine L2F.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).matMatIdEq _ (neg_ne_zero.2 one_ne_zero)
omit [Infinite K] in
/-- 由inj24推得offIm -/
theorem offIm {s:OnePoint K} (hs:s ∉ N) (f:ℕ) :
    (frobD Λ N z f).saMvP (oneMat (toZeroMat (Λ.down f s))) := by
  classical
  have off:(frobD Λ N z f).saMvP (homCoords (Λ.down f s)) := ⟨valNeZero4 _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.down f)).equivFin.symm v).2
    exact BinFm.LeZero.inj24 f (e.trans ((matIff5 _ _).1 h)) ▸ hw⟩
  rcases oneNegEqZeroEq (Λ.down f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data.degNeEval, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h
/-- 用monEnd.intSubr控制商 -/
theorem matBd218 (h2:2 ≤ N.card) {s:OnePoint K} (hs:s ∉ N) {ξ:ℝ≥0} (hξ:(N.card:ℝ)-2 ≤ ξ) (h0:ξ ≠ 0)
    (f:ℕ) (c:SaturatedFil M) :
    cPair (eNNRealId Λ N z f) (c.sMonEnd3 Λ f)/ξ ≤ monEnd.intSubr s (ξ⁻¹ • frobFiber Λ N z s f) (c.sMonEnd3 Λ f) := by
  classical
  have card:(N.image (Λ.down f)).card = N.card := Finset.card_image_of_injective N (BinFm.LeZero.inj24 f)
  have addBd2 := geGtTopLe (frobD Λ N z f) (by convert card ▸ h2) (by rw [matEqOne2]; exact one_ne_zero)
    (offIm Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [negOneNegNeZeroEq] at addBd2
  rw [eNNRealId, mat4, SaturatedFil.mat123, SaturatedFil.constEndEq, frobFiber, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.starPos f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right addBd2 (Λ.Q f).coe_nonneg
/-- 选取函数f满足Tendsto -/
theorem tendstoGtTop81 (η:monEnd Λ M): ∃ (f:ℕ → ℕ) (c:ℕ → SaturatedFil M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).sMonEnd3 Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ opTgt _ using fun n:ℕ => η.admEqRange η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (opTgt n))
    tendsto_one_div_add_atTop_nhds_zero_nat
/-- 用monEnd.intSubr控制cPair h η/ξ -/
theorem matBd86 {h:monEnd Λ M} (hh:Tendsto (eNNRealId Λ N z) atTop (𝓝 h)) (h2:2 ≤ N.card) {s:OnePoint K}
    (hs:s ∉ N) {x:OneFil M} (hx:Tendsto (frobFiber Λ N z s) atTop (𝓝 x)) {ξ:ℝ≥0} (hξ:(N.card:ℝ)-2 ≤ ξ)
    (h0:ξ ≠ 0) (η:monEnd Λ M):cPair h η/ξ ≤ monEnd.intSubr s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := tendstoGtTop81 Λ η
  have lab:Tendsto (fun n => ξ⁻¹ • frobFiber Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p:ℝ≥0 × OneFil M => p.1 • p.2) (RMA.contGe.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((BinFm.LeZero.tendstoGtLim (hh.comp hf) hc).div_const _) (BinFm.LeZero.tendstoGtMat2 s lab hc)
    fun n => matBd218 Λ N z h2 hs hξ h0 (f n) (c n)
end LeZero
end APF.ResGeo
end
end

/- P.M81457 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 由monEnd构造MonotoneZero -/
abbrev MonotoneZero (M:FMS.{0} K) := monEnd (Frobenius.ofPerfectRing K p) M
/-- 用数乘定义sm34 -/
def sm34 (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M):MonotoneZero p M :=
  haveI:Nonempty (MonotoneZero p M) := ⟨0⟩
  limUnder atTop fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • (frobD (Frobenius.ofPerfectRing K p) N z f).saturatedFil.sMonEnd3 (Frobenius.ofPerfectRing K p) f
variable (N:Finset (OnePoint K)) (z z':OnePoint K → OneFil M)
omit [Infinite K] in
/-- (LeZero.lab的收敛性 -/
private theorem tendstoGtLab (v:OnePoint K):Tendsto (LeZero.lab (Frobenius.ofPerfectRing K p) · (z v)) atTop (𝓝 (z v)) :=
  LeZero.tendstoGtLab _ (Fact.out:p.Prime).one_lt _
/-- 构造tendstoGtBd的见证 -/
theorem tendstoGtBd:Tendsto (fun f => ((Frobenius.ofPerfectRing K p).Q f)⁻¹ •
    (frobD (Frobenius.ofPerfectRing K p) N z f).saturatedFil.sMonEnd3 (Frobenius.ofPerfectRing K p) f) atTop (𝓝 (sm34 p N z)) :=
  haveI := L2F.completeSpace (L := monEnd2 (Frobenius.ofPerfectRing K p) M)
  haveI:Nonempty (MonotoneZero p M) := ⟨0⟩
  (BinFm.LeZero.cauchySeqA (LeZero.labGt2 _ N z) fun v _ => tendstoGtLab p z v).tendsto_limUnder
/-- 把rHBd化为frobLim -/
theorem smId2 (s:OnePoint K):(sm34 p N z).rHBd s = frobLim p N z s := by
  have evalBd := L2F.lipschitzWithA (monEnd2.ev (Λ := Frobenius.ofPerfectRing K p) (M := M) s) (monEnd2.evalEqEval2 s) (monEnd2.sMonEqTop s)
  exact tendsto_nhds_unique (((evalBd.continuous.tendsto _).comp (tendstoGtBd p N z)).congr fun f =>
    LeZero.sMonEndEq _ N z f s) (tendstoTop5 p N z s)
/-- 推出monEnd.DegMat N z (sm34 p N z) -/
theorem sm52:monEnd.DegMat N z (sm34 p N z) :=
  BinFm.LeZero.matLeTendsto (LeZero.labGt2 _ N z) (fun v _ => tendstoGtLab p z v) (tendstoGtBd p N z)
/-- 改写证核对sm34对半径的影响 -/
theorem smId7 (s:OnePoint K):radius (sm34 p N z) = radius (frobLim p N z s) := by rw [← smId2, monEnd.matMatEq]
/-- 改写求sm34的值 -/
theorem sm194 [DecidableEq (OnePoint K)] {a b:OnePoint K} (h:a ≠ b) :
    sm34 p {a, b} z = monEnd.coeffEqSupp _ (APF.RMA.box (z a) (z b)) :=
  monEnd.sMonStepEq _ _ fun s => by rw [smId2, injInjEq p z s h, monEnd.zId3]
/-- 用cPair控制和 -/
theorem addLeMat {a b:OnePoint K} (h:a ≠ b) (x y:OneFil M) {ξ:MonotoneZero p M} (hξ:ξ.MatEnd) :
    monEnd.intSubr a x ξ+monEnd.intSubr b y ξ-ξ.rHEqSupp ≤ cPair ξ (monEnd.coeffEqSupp _ (APF.RMA.box x y)) := by
  classical
  have := (sm52 p {a, b} fun v => if v = a then x else y).le ξ hξ
  rw [sm194 p _ h, monEnd.TotalTop, Finset.sum_pair h] at this
  simpa only [ite_true, h.symm, ite_false] using this
/-- 把sm34化为hom -/
theorem appSm {M':FMS.{0} K} (φ:M.toSMS.Hom M'.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := M') (φ.app Unit A) = FMS.rank A) :
    sm34 p N (fun v => FMS.mapF φ hφ (z v)) = (sm34 p N z).hom φ hφ :=
  monEnd.sMonStepEq _ _ fun s => by rw [smId2, appRange, monEnd.app5, smId2]
/-- 线性组合证sm34与box换序 -/
theorem smId28 {n n':OneFil M} (hn:L2F.IsOpp n n') (hk: ∀ v ∈ N, L2F.stepCan n n' (z v)) (a:OnePoint K → ℝ≥0) :
    sm34 p N (fun v => (APF.RMA.box (z v) (a v • n))) = (APF.RMA.box (sm34 p N z) (monEnd.coeffEqSupp _ ((∑ v ∈ N, a v) • n))) := by
  set m := (∑ v ∈ N, a v) • n
  have const: ∀ s s', cPair (frobLim p N z s) m = cPair (frobLim p N z s') m := fun s s' => by
    have sum := sqEqNonnegEq p N (fun v => (APF.RMA.box (z v) (a v • n))) s s'
    rw [sum6 p N z s hn hk, sum6 p N z s' hn hk] at sum
    have := powEqMat (frobLim p N z s) m
    rw [sum, powEqMat, sqEqNonnegEq p N z s s'] at this
    linarith
  refine monEnd.sMonStepEq _ _ fun s => ?_
  have specIdentity := (sm34 p N z).tendstoGtMat (monEnd.coeffEqSupp _ m)
  simp only [smId2, monEnd.zId3, const _ s] at specIdentity
  rw [monEnd.antisymmBdEq2, smId2, smId2, monEnd.zId3, sum6 p N z s hn hk]
  rw [smId2, monEnd.zId3]
  exact (tendsto_nhds_unique tendsto_const_nhds specIdentity).le
/-- 用monEnd.intSubr控制商 -/
theorem matBd19 (h2:2 ≤ N.card) {s:OnePoint K} (hs:s ∉ N) (ξ:ℝ≥0) (hξ:(N.card:ℝ)-2 ≤ ξ) (h0:ξ ≠ 0)
    (η:MonotoneZero p M):cPair (sm34 p N z) η/ξ ≤ monEnd.intSubr s (ξ⁻¹ • frobLim p N z s) η :=
  LeZero.matBd86 _ N z (tendstoGtBd p N z) h2 hs (tendstoTop5 p N z s) hξ h0 η
/-- 用monEnd.intSubr控制商 -/
private theorem matLeCard17 (h3:3 ≤ N.card) {s:OnePoint K} (hs:s ∉ N) (η:MonotoneZero p M) :
    cPair (sm34 p N z) η/((N.card-2:ℕ):ℝ≥0) ≤ monEnd.intSubr s (((N.card-2:ℕ):ℝ≥0)⁻¹ • frobLim p N z s) η :=
  matBd19 p N z (by omega) hs _ (by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two])
    (Nat.cast_ne_zero.2 (by omega)) η
/-- 用差控制幂 -/
theorem distLeSm2 {M':FMS.{0} K} (d:FMS.LaxHom M M') :
    dist ((sm34 p N z).valPolyLe d) (sm34 p N fun v => d.mapF (z v))^2 ≤
      radius (sm34 p N fun v => d.mapF (z v))^2-radius (sm34 p N z)^2 := by
  have H := sm52 p N z
  obtain ⟨fin, deg⟩ := monEnd.lowLimLe N z d H.fin
  have powLeDist := (sm52 p N fun v => d.mapF (z v)).powLeDist fin
  rw [(monEnd.mat322 _ (sm34 p N z) d).2] at powLeDist
  linarith [H.eq]
/-- 用cPair控制差 -/
private theorem smLeMat2 {M':FMS.{0} K} (d:FMS.LaxHom M M') (h3:3 ≤ N.card) {s:OnePoint K}
    (hs:s ∉ N):radius (sm34 p N z)^2-(N.card-2)*(radius (sm34 p N z) *
      (radius (sm34 p N fun v => d.mapF (z v))-radius (sm34 p N z))) ≤
        cPair (d.mapF (frobLim p N z s)) (((sm34 p N z).valPolyLe d).rHBd s) := by
  classical
  have H := sm52 p N z
  have addBd2 := matLeCard17 p N z h3 hs (sm34 p N z)
  set κ:ℝ≥0 := ((N.card-2:ℕ):ℝ≥0)
  have hκ:(κ:ℝ) = N.card-2 := by rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_two]
  have pos:(0:ℝ) < κ := NNReal.coe_pos.2 (Nat.cast_pos.2 (by omega))
  obtain ⟨fin, deg⟩ := monEnd.lowLimLe (insert s N) (Function.update z s (κ⁻¹ • frobLim p N z s)) d H.fin
  have off: ∀ v ∈ N, Function.update z s (κ⁻¹ • frobLim p N z s) v = z v := fun v hvAux =>
    Function.update_of_ne (ne_of_mem_of_not_mem hvAux hs) _ _
  rw [BinFm.LeZero.insertEqAdd hs off, BinFm.LeZero.insertEqAdd hs fun v hvAux => congrArg d.mapF (off v hvAux), Function.update_self,
    H.eq] at deg
  have le := ((sm52 p N fun v => d.mapF (z v)).le _ fin).trans ((le_abs_self _).trans (matLeMul ..))
  have fib := ((sm34 p N z).valPolyLe d).matBd3 s (d.mapF (κ⁻¹ • frobLim p N z s))
  rw [(monEnd.mat322 _ (sm34 p N z) d).2] at le
  rw [d.contContEq2, mat4, NNReal.coe_inv, ← div_eq_inv_mul, ← d.contContEq2] at fib
  rw [matEqPow] at addBd2
  rw [← hκ, ← div_le_div_iff_of_pos_right pos, sub_div, mul_div_cancel_left₀ _ pos.ne']
  linarith
/-- 由intIoi推得distCard2 -/
theorem distCard2 {M':FMS.{0} K} (d:FMS.LaxHom M M') (h3:3 ≤ N.card) {s:OnePoint K} (hs:s ∉ N) :
    let S := radius (frobLim p N z s)
    let S' := radius (frobLim p N (fun v => d.mapF (z v)) s)
    dist (d.mapF (frobLim p N z s)) (frobLim p N (fun v => d.mapF (z v)) s) ≤
      √(2*(N.card-2)*(S*(S'-S))) + √(S'^2-S^2) := by
  intro S S'
  have key := smLeMat2 p N z d h3 hs
  have evalEqMap := distLeSm2 p N z d
  rw [smId7 p N z s, smId7 p N _ s] at key evalEqMap
  refine (dist_triangle _ (((sm34 p N z).valPolyLe d).rHBd s) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_))
  · rw [intIoi, d.matIdEq3, monEnd.matMatEq, (monEnd.mat322 _ (sm34 p N z) d).2, smId7 p N z s]
    linarith
  · rw [← smId2]
    exact (pow_le_pow_left₀ dist_nonneg (monEnd.distBd21 ..) 2).trans evalEqMap
/-- 化简证mapF与frobLim换序 -/
theorem distLeAntisymmGt {M':FMS.{0} K} (d:FMS.LaxHom M M') (h3:3 ≤ N.card) {s:OnePoint K} (hs:s ∉ N)
    (h:radius (frobLim p N (fun v => d.mapF (z v)) s) ≤ radius (frobLim p N z s)) :
    d.mapF (frobLim p N z s) = frobLim p N (fun v => d.mapF (z v)) s := by
  have h₁ := distCard2 p N z d h3 hs
  have h₂ := le_antisymm h (smulContLe p N z s d s)
  simp only [h₂, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h₁
  exact dist_le_zero.1 h₁
end APF.ResGeo
end
end

/- P.M18613 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] [Infinite K] {Λ:Frobenius K} {M:FMS.{0} K}
namespace monEnd2
/-- 选取函数F满足F -/
theorem topEqGen (j:ℕ) (s:OnePoint K) (c:TSmul M): ∃ F:monEnd2 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j+i) 𝔟 h) = 𝔟.sub12 (toZeroMat (Λ.down (j+i) s)) (c.smul (Λ.q^i)) :=
  (OneHz.exSMonEndSub j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
/-- 选取满足条件的sMonEndSub -/
def sMonEndSub (j:ℕ) (s:OnePoint K) (c:TSmul M):monEnd2 Λ M →o M.Sub Unit := (topEqGen j s c).choose
/-- 推出val (sMonEndSub j s c x)=val x -/
theorem oneEndEq (j:ℕ) (s:OnePoint K) (c:TSmul M) (x:monEnd2 Λ M):val (sMonEndSub j s c x) = val x :=
  (topEqGen j s c).choose_spec.1 x
/-- sMonEndSub为顶元 -/
theorem sMonEqTop4 (j:ℕ) (s:OnePoint K) (c:TSmul M):sMonEndSub j s c (⊤ : monEnd2 Λ M) = ⊤ :=
  (topEqGen j s c).choose_spec.2.1
/-- 把sMonEndSub化为数乘 -/
theorem genEqSmul (j:ℕ) (s:OnePoint K) (c:TSmul M) (i:ℕ) (𝔟:SatF M) (h:𝔟.HasDeg) :
    sMonEndSub j s c (gen Λ (j+i) 𝔟 h) = 𝔟.sub12 (toZeroMat (Λ.down (j+i) s)) (c.smul (Λ.q^i)) :=
  (topEqGen j s c).choose_spec.2.2 i 𝔟 h
/-- 构造OneHz.OneGen所需见证 -/
private theorem sMonEnd14 (j:ℕ) (s:OnePoint K) (c:TSmul M):OneHz.OneGen j s c (sMonEndSub (Λ := Λ) j s c) :=
  ⟨oneEndEq j s c, genEqSmul j s c⟩
end monEnd2
section
namespace monEnd
end monEnd
open APF.BinFm.monEnd
/-- 由L2F.mapRank构造sub12 -/
def monEnd.sub12 (ξ:monEnd Λ M) (j:ℕ) (s:OnePoint K) (c:TSmul M):M.F :=
  L2F.mapRank (monEnd2.sMonEndSub j s c) (monEnd2.oneEndEq j s c) (monEnd2.sMonEqTop4 j s c) ξ
variable (ξ η:monEnd Λ M) (j:ℕ) (s:OnePoint K) (c:TSmul M)
/-- 将rankMes写作ξ.rankMes值 -/
theorem monEnd.matMatEq2:(ξ.sub12 j s c).rankMes = ξ.rankMes := L2F.stepIdEq _ _ _ ξ
/-- 核对sub12对半径的影响 -/
theorem monEnd.matMatEq3:radius (ξ.sub12 j s c) = radius ξ := (L2F.mat18 _ _ _ ξ ξ).2
/-- 用cPair控制cPair ξ η -/
theorem monEnd.matBd60:cPair ξ η ≤ cPair (ξ.sub12 j s c) (η.sub12 j s c) := (L2F.mat18 _ _ _ ξ η).1
/-- 用dist ξ η控制距离 -/
theorem monEnd.distBd68:dist (ξ.sub12 j s c) (η.sub12 j s c) ≤ dist ξ η := by
  simpa [sub12] using (L2F.lipschitzWithA _ (monEnd2.oneEndEq j s c) (monEnd2.sMonEqTop4 j s c)).dist_le_mul ξ η
/-- 证明sub12与数乘相容 -/
theorem monEnd.sMonBdEq (a:ℝ≥0):sub12 (a • ξ) j s c = a • ξ.sub12 j s c := L2F.lipschitzOneEq _ _ _ a ξ
/-- 将sub12写作c.valPolyLe.mapF值 -/
theorem monEnd.sMonBdEq2 (y:M.F):(coeffEqSupp Λ y).sub12 j s c = c.valPolyLe.mapF y :=
  L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).coeffEqSupp _)
/-- 验证点与超平面的L2F.stepCan -/
theorem monEnd.sMonBd:L2F.stepCan c.z c.z' (ξ.sub12 j s c) := fun _ => (monEnd2.sMonEnd14 j s c).comapBdL _
/-- 将sub12值化为ξ.sub12 j s c -/
theorem monEnd.smul10:ξ.sub12 (j+1) s (c.smul Λ.q) = ξ.sub12 j s c :=
  L2F.ext (funext fun _ => (monEnd2.sMonEnd14 _ s _).isomorphicA (monEnd2.sMonEnd14 j s c).succA _)
/-- 逐点证c'换成c不改变sub12 -/
theorem monEnd.sMonIsomorphicEq (c':TSmul M) (m:ℤ) (hz:c'.z = c.z.shift m) (hz':c'.z' = c.z'.shift (-m)) :
    ξ.sub12 j s c' = ξ.sub12 j s c :=
  L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c').isomorphicA ((monEnd2.sMonEnd14 j s c).congr m hz hz') _)
/-- 逐点，将sub12写作b.sub12值 -/
theorem SaturatedFil.oneNeZeroE (b:SaturatedFil M) :
    (b.sMonEnd3 Λ j).sub12 j s c = b.sub12 (toZeroMat (Λ.down j s)) (by rw [matEqOne2]; exact one_ne_zero) c :=
  L2F.ext (funext fun a => (monEnd2.sMonEnd14 j s c).sMonEnd9 (b.step a) (b.deg a))
/-- 逐点，将sub12写作ξ.sub12值 -/
theorem monEnd.algMap29 [DecidableEq K] (γ:GL (Fin 2) K):(ξ.algMap7 γ).sub12 j s c = ξ.sub12 j (γ • s) c :=
  L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j _ c).algMap7 γ (monEnd2.sMonEnd14 j s c) rfl _)
/-- 逐点，把sub12化为FMS.mapF -/
theorem monEnd.appHz {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
    (hφ: ∀ A:M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (c':TSmul N)
    (hz:c'.z = FMS.mapF φ hφ c.z) (hz':c'.z' = FMS.mapF φ hφ c.z') :
    (ξ.hom φ hφ).sub12 j s c' = FMS.mapF φ hφ (ξ.sub12 j s c) :=
  L2F.ext (funext fun _ => (monEnd2.sMonEnd14 j s c).hom φ hφ (monEnd2.sMonEnd14 j s c') hz hz' _)
/-- 用cPair控制差 -/
theorem monEnd.subLeMat2 (y:M.F):intSubr s y ξ-intSubr s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    cPair (APF.RMA.box (c.valPolyLe.mapF y) ((Λ.Q j)⁻¹ • c.z')) (ξ.sub12 j s c) := (monEnd2.sMonEnd14 j s c).subLeMat y ξ
/-- 用4*FMS.rank B控制RLat.rkDist -/
theorem monEnd.stepLeMul (c':TSmul M) {A B:M.Sub Unit} (hAB:IsCompl A B)
    (hs: ∀ a, LowAct A B (c.z.step a) ∧ LowAct A B (c.z'.step a) ∧ LowAct A B (c'.z.step a) ∧
      LowAct A B (c'.z'.step a))
    (he: ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a:ℝ) :
    RLat.rkDist ((ξ.sub12 j s c).step a) ((ξ.sub12 j s c').step a) ≤ 4*FMS.rank B :=
  (monEnd2.sMonEnd14 j s c).mulBd54 (monEnd2.sMonEnd14 j s c') hAB hs he _
/-- 验证ξ.sub12满足L2F.stepCan -/
theorem monEnd.sMonHz {n n':M.F} (hn:L2F.IsOpp n n') (hξ: ∀ t, L2F.stepCan n n' (ξ.rHBd t))
    (hz:L2F.stepCan n n' c.z) (hz':L2F.stepCan n n' c.z'):L2F.stepCan n n' (ξ.sub12 j s c) :=
  fun a => (monEnd2.sMonEnd14 j s c).topHz hn hz hz' fun t => hξ t a
end
end BinFm
end APF
end
end

/- P.M86220 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M:FMS.{0} K}
/-- 线性组合证双向比较得x=y -/
theorem xEqY {X:Type*} [MetricSpace X] [RMA X] {x y:X} (h:radius x^2+radius y^2 ≤ 2*cPair x y) :
    x = y := by
  have h₁ := intIoi x y
  have h₂:dist x y^2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)
/-- 用和控制乘2的积 -/
theorem matLePow27 {X:Type*} [MetricSpace X] [RMA X] (x y:X):2*cPair x y ≤ radius x^2+radius y^2 := by
  have h₁ := intIoi x y
  nlinarith [sq_nonneg (dist x y)]
/-- 反证，将frobLim值化为y c -/
theorem hnOnePtEq [DecidableEq (OnePoint K)] {a b c:OnePoint K} (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c)
    {y:OnePoint K → OneFil M} (hn:L2F.IsOpp (y a) (y b)) (hz:L2F.stepCan (y a) (y b) (y c)) (s:OnePoint K) :
    frobLim p {a, b, c} y s = y c := by
  have hparA:BindD (y a) (y b) (y c) := (hn.sEqStep _).1 hz
  have hn':(APF.RMA.box (y b) (y a)) = 0 := by rw [boxMidEqL]; exact hn
  let y₀:OnePoint K → OneFil M := fun v => if v = a then 0 else y v
  let α:OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy: ∀ v, y v = (APF.RMA.box (y₀ v) (α v • y a)) := fun v => by
    by_cases hvAux:v = a <;> simp [y₀, α, hvAux]
  have hk: ∀ v ∈ ({a, b, c}:Finset (OnePoint K)), L2F.stepCan (y a) (y b) (y₀ v) := fun v hvAux => by
    rw [hn.sEqStep]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, BindD] using (matSmul hn').symm
    · simpa [y₀, hac.symm, BindD] using hparA
  have hsum: ∑ v ∈ ({a, b, c}:Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub:frobLim p {a, b, c} y₀ s = frobLim p {b, c} y₀ s :=
    offRangeEq p y₀ s (Finset.subset_insert _ _) fun v hvAux hv' => by
      rcases Finset.mem_insert.1 hvAux with rfl | hvAux
      · simp [y₀]
      · exact absurd hvAux hv'
  rw [rangeOnePtEq p _ y _ s fun v _ => hy v, sum6 p _ y₀ s hn hk α, hsum, one_smul, hsub,
    injInjEq p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [boxMidEqL (y b)]
  exact BindD.equivEqZero hn' hparA.symm
/-- 选取函数l满足l -/
theorem logPos3 [DecidableEq (OnePoint K)] {a b c:OnePoint K} (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c)
    (x y z:OneFil M): ∃ l:OnePoint K → OneFil M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ:MonotoneZero p M,
      monEnd.TotalTop {a, b, c} l ξ = monEnd.intSubr a x ξ+monEnd.intSubr b y ξ+monEnd.intSubr c z ξ-ξ.rHEqSupp := by
  let l:OnePoint K → OneFil M := fun v => if v = a then x else if v = b then y else z
  have la:l a = x := by simp [l]
  have lb:l b = y := by simp [l, hab.symm]
  have lc:l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [monEnd.TotalTop, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]
/-- 用cPair控制和 -/
theorem powLeMat8 {a b c:OnePoint K} (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) {n n' z:OneFil M}
    (hn:L2F.IsOpp n n') (hz:BindD n n' z) {ξ:MonotoneZero p M} (hξ:ξ.MatEnd) :
    monEnd.intSubr a n ξ+monEnd.intSubr b n' ξ+monEnd.intSubr c z ξ-ξ.rHEqSupp ≤ cPair ξ (monEnd.coeffEqSupp _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := logPos3 (p := p) hab hac hbc n n' z
  have hh:sm34 p {a, b, c} l = monEnd.coeffEqSupp _ z := monEnd.sMonStepEq _ _ fun s => by
    rw [smId2, monEnd.zId3, hnOnePtEq hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.sEqStep]), lc]
  have h := (sm52 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h
/-- 由MatEnd推得sMonEndBd -/
theorem sMonEndBd (u:OneFil M):(monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) u).MatEnd := by simp [monEnd.MatEnd, monEnd.matEqZero9]
/-- 化简估计和的上界 -/
theorem sMonBd6 {a b c:OnePoint K} (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) (x y z u:OneFil M) {ξ:MonotoneZero p M}
    (hξ:ξ.MatEnd):monEnd.intSubr a x ξ+monEnd.intSubr b y ξ+monEnd.intSubr c z ξ-ξ.rHEqSupp+(cPair x u+cPair y u+cPair z u) ≤
      monEnd.intSubr a x (APF.RMA.box ξ (monEnd.coeffEqSupp _ u))+monEnd.intSubr b y (APF.RMA.box ξ (monEnd.coeffEqSupp _ u))+monEnd.intSubr c z (APF.RMA.box ξ (monEnd.coeffEqSupp _ u)) -
        monEnd.rHEqSupp (APF.RMA.box ξ (monEnd.coeffEqSupp _ u)) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := logPos3 (p := p) hab hac hbc x y z
  have h := monEnd.addBd18 {a, b, c} l hξ (sMonEndBd u)
  simpa only [hl, monEnd.mat50, monEnd.rHEqSupp, monEnd.matEqZero9, ENNReal.toReal_zero, sub_zero] using h
/-- 用ξ.rHEqSupp控制和 -/
theorem sMonBd10 {a b:OnePoint K} (hab:a ≠ b) {n n':OneFil M} (hn:L2F.IsOpp n n') {ξ:MonotoneZero p M}
    (hξ:ξ.MatEnd):monEnd.intSubr a n ξ+monEnd.intSubr b n' ξ ≤ ξ.rHEqSupp := by
  have h := addLeMat p hab n n' hξ
  rw [show (APF.RMA.box n n') = 0 from hn, ← RMA.valEqZero3 (0:OneFil M), monEnd.matCongrEq, RMA.valEqZero3, matEqZero] at h
  linarith
/-- 用和控制乘2的积 -/
theorem sMonLePow (s:OnePoint K) (z:OneFil M) (ξ:MonotoneZero p M):2*monEnd.intSubr s z ξ ≤ radius z^2+radius ξ^2 := by
  have h₁ := monEnd.matBd3 ξ s z
  have h₂ := matLePow27 z (ξ.rHBd s)
  rw [monEnd.matMatEq] at h₂
  linarith
/-- 改写证线性组合得ξ.rHBd s=z -/
theorem zE19 {s:OnePoint K} {z:OneFil M} {ξ:MonotoneZero p M} (h:radius z^2+radius ξ^2 ≤ 2*monEnd.intSubr s z ξ) :
    ξ.rHBd s = z := by
  have h₁ := monEnd.matBd3 ξ s z
  exact (xEqY (by rw [monEnd.matMatEq]; linarith)).symm
/-- 要求Frame含ac及toAffPt -/
structure Frame (η:MonotoneZero p M) (a b c:OnePoint K) (n n' y:OneFil M):Prop where
  differentiableOnE:a ≠ b
  ac:a ≠ c
  toAffPt:b ≠ c
  topA:L2F.IsOpp n n'
  fin:η.MatEnd
  dg:η.rHEqSupp ≤ monEnd.intSubr a n η+monEnd.intSubr b n' η
  full:radius y^2+radius η^2 ≤ 2*monEnd.intSubr c y η
namespace Frame
variable {η:MonotoneZero p M} {a b c:OnePoint K} {n n' y z:OneFil M}
/-- 用和控制cPair y z -/
theorem matBd147 (h:Frame η a b c n n' y) (hz:BindD n n' z) {ε:ℝ≥0} (hε:0 < ε) :
    cPair y z ≤ cPair η (monEnd.coeffEqSupp _ z)+ε*radius z^2/2 := by
  have h₁ := powLeMat8 h.differentiableOnE h.ac h.toAffPt h.topA (hz.smul ε) h.fin
  rw [monEnd.matCongrEq, matE2] at h₁
  have h₂ := monEnd.subLeDist η c y (ε • z)
  have h₃ := intIoi y (ε • z)
  rw [matE2, val3] at h₃
  have h₄:radius y = radius η := by rw [← zE19 h.full, monEnd.matMatEq]
  have h₅ := sq_nonneg (dist y (ε • z)-radius η)
  have hε':(0:ℝ) < ε := hε
  have h₆:ε*cPair y z ≤ ε*(cPair η (monEnd.coeffEqSupp _ z)+ε*radius z^2/2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'
/-- 将cPair值化为cPair y z -/
theorem mat67 (h:Frame η a b c n n' y) (hz:BindD n n' z):cPair η (monEnd.coeffEqSupp _ z) = cPair y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [monEnd.zId3, zE19 h.full] using monEnd.matBd5 η (monEnd.coeffEqSupp _ z) c
  · have hpos:0 < δ/(radius z^2+1) := by positivity
    have h₁:cPair y z ≤ cPair η (monEnd.coeffEqSupp _ z)+δ/(radius z^2+1)*radius z^2/2 :=
      h.matBd147 hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂:δ/(radius z^2+1)*radius z^2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
/-- 将monEnd.intSubr化为和 -/
theorem sub13 (h:Frame η a b c n n' y) (hz:BindD n n' z) :
    monEnd.intSubr a z η = monEnd.intSubr a n η+cPair y (APF.RMA.box z n') := by
  have hn':(APF.RMA.box n' n) = 0 := by rw [boxMidEqL]; exact h.topA
  have hk:BindD n n' (APF.RMA.box z n') := hz.box h.topA (matSmul hn').symm
  have h₁ := monEnd.addBd8 η a n (APF.RMA.box z n')
  rw [boxMidEqL n, BindD.equivEqZero hn' hz.symm, matE, h.mat67 hk] at h₁
  have h₂ := addLeMat p h.differentiableOnE z n' h.fin
  rw [h.mat67 hk] at h₂
  linarith [h.dg]
end Frame
end APF.ResGeo.CosDist
end
end

/- P.M39656 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime]
/-- 点与超平面中逆元非零 -/
theorem powNeZero3 (j:ℕ):((p:ℝ≥0)^j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))
/-- 选取满足条件的suppMonomial3 -/
def suppMonomial3 {n n':M.F} (h:L2F.IsOpp n n') (j:ℕ) (θ:ℝ) (ϱ:ℕ):BinFm.TSmul M :=
  (cellIff h (powNeZero3 p j) θ (ϱ*p^j)).choose
/-- 取点与超平面中的交 -/
def iteratedPreimage (e:BinFm.TSmul M) (m:ℤ):M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
/-- 要求SuppStep含comapBdL及eq -/
structure SuppStep (e c:BinFm.TSmul M) (cs:ℤ → BinFm.TSmul M):Prop where
  comapBdL:L2F.stepCan e.z e.z' c.z ∧ L2F.stepCan e.z e.z' c.z'
  eq: ∀ m t, c.z.step t ⊓ iteratedPreimage e m = (cs m).z.step t ⊓ iteratedPreimage e m ∧
    c.z'.step t ⊓ iteratedPreimage e m = (cs m).z'.step t ⊓ iteratedPreimage e m
/-- 要求ComapStep含stepA3及comapBdL -/
structure ComapStep (α α' β β':M.F):Prop where
  hValueEqZero_2:L2F.IsOpp α α'
  stepA3:L2F.IsOpp β β'
  comapBdL:L2F.stepCan α α' β ∧ L2F.stepCan α α' β'
end APF.ResGeo
end
end

/- P.M46001 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
open BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (e:BinFm.TSmul M) {S T:M.Sub Unit}
/-- 由Finset.Icc构造mulMemMap -/
def mulMemMap (e:BinFm.TSmul M):Finset ℤ := Finset.Icc (-(e.R:ℤ)) e.R
/-- 改写得SMS.Sub.sub3 u (s.sup A)≤T -/
private theorem smsLeT (u:M.toSMS.saEnd) (s:Finset ℤ) {A:ℤ → M.Sub Unit}
    (h: ∀ m ∈ s, (A m).sub3 u ≤ T):SMS.Sub.sub3 u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S:M.Sub Unit => S.sub3 u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)
/-- 选取函数π控制交 -/
private theorem tEqPoly: ∃ π:ℤ → M.toSMS.saEnd,
    (∀ m (S:M.Sub Unit), S ⊓ iteratedPreimage e m ≤ S.sub3 (π m)) ∧
    (∀ m (S:M.Sub Unit), S.sub3 (π m) ≤ iteratedPreimage e m) ∧
    (∀ m (S:M.Sub Unit), S ≤ iteratedPreimage e m → S.sub3 (π m) ≤ S) ∧
    (∀ m m' (S:M.Sub Unit), m ≠ m' → S ≤ iteratedPreimage e m' → S.sub3 (π m) ≤ ⊥) ∧
    (∀ S:M.Sub Unit, S ≤ (mulMemMap e).sup fun m => S.sub3 (π m)) ∧
    ∀ S:M.Sub Unit, L2F.PairingsAt e.z e.z' S ↔ ∀ m, S.sub3 (π m) ≤ S := by
  obtain ⟨π, idem, suppE, sum, im, -, -, comapBdL⟩ := e.iccIff
  have fix: ∀ m, ∀ x ∈ (iteratedPreimage e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [iteratedPreimage, ← im] at hx
    obtain ⟨y, -, rfl⟩ := SMS.Sub.iffIffSub.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, comapBdL⟩
  · rw [iteratedPreimage, ← im]
    exact SMS.Sub.monotoneLLe _ le_top
  · obtain ⟨x, hx, rfl⟩ := SMS.Sub.iffIffSub.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := SMS.Sub.iffIffSub.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (suppE m m' ne)) (x i)
  · have:x = ∑ m ∈ mulMemMap e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [mulMemMap] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.sub3 (π m)) hm :) ⟨x, hx, rfl⟩
variable {e}
/-- 双向比较，将S化为交 -/
theorem sEqSup (hS:L2F.PairingsAt e.z e.z' S):S = (mulMemMap e).sup fun m => S ⊓ iteratedPreimage e m := by
  obtain ⟨π, -, im, -, -, sum, comapBdL⟩ := tEqPoly e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((comapBdL S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left
section ClsPrimesCondition
variable (s:Finset ℤ) {A:ℤ → M.Sub Unit} (hA: ∀ m, A m ≤ iteratedPreimage e m)
include hA
/-- 分类证核对交与分段式相等 -/
theorem supEqBot (m:ℤ):s.sup A ⊓ iteratedPreimage e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, suppE, -, -⟩ := tEqPoly e
  refine le_antisymm ((le m _).trans (smsLeT _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (suppE m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]
/-- 推出L2F.PairingsAt e.z e.z' (A m) -/
theorem fixSupp (m:ℤ):L2F.PairingsAt e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, suppE, -, comapBdL⟩ := tEqPoly e
  refine (comapBdL _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (suppE m' m _ ne (hA m)).trans bot_le]
/-- 核验点与超平面中的z -/
theorem supA2:L2F.PairingsAt e.z e.z' (s.sup A) :=
  e.topA.supA s fun m _ => fixSupp hA m
/-- 将val (s.sup A)展开为有限和 -/
theorem supEqSum:val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact CRL.val_bot
  | insert m s hm ih =>
    have h := RLat.val_sup_add_val_inf (A m) (s.sup A)
    have finSuccEquivGtScalarColumnImage:A m ⊓ s.sup A = ⊥ := by
      have := supEqBot s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [finSuccEquivGtScalarColumnImage, CRL.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end ClsPrimesCondition
/-- 化简证上确界为顶元 -/
theorem supEqTop (e:BinFm.TSmul M):(mulMemMap e).sup (iteratedPreimage e) = ⊤ := by
  simpa using (sEqSup e.topA.mapAuxL).symm
/-- 改写得iteratedPreimage e m=⊥ -/
theorem iteratedEqBot {m:ℤ} (hm:m ∉ mulMemMap e):iteratedPreimage e m = ⊥ := by
  have := supEqBot (mulMemMap e) (fun _ => le_rfl: ∀ m, iteratedPreimage e m ≤ iteratedPreimage e m) m
  rwa [supEqTop, top_inf_eq, ite_eq_right hm] at this
/-- 将val S展开为有限和 -/
theorem iteratedPreimageE (hS:L2F.PairingsAt e.z e.z' S):val S = ∑ m ∈ mulMemMap e, val (S ⊓ iteratedPreimage e m) := by
  rw [← supEqSum _ fun m => inf_le_right, ← sEqSup hS]
/-- 改写得S=T -/
theorem sEqT (hS:L2F.PairingsAt e.z e.z' S) (hT:L2F.PairingsAt e.z e.z' T)
    (h: ∀ m ∈ mulMemMap e, S ⊓ iteratedPreimage e m = T ⊓ iteratedPreimage e m):S = T := by
  rw [sEqSup hS, sEqSup hT]
  exact Finset.sup_congr rfl h
/-- 用上确界定义sumSm2 -/
def sumSm2 (e:BinFm.TSmul M) (m:ℤ):M.Sub Unit := ((mulMemMap e).erase m).sup (iteratedPreimage e)
/-- 改写证交为底元 -/
theorem iteratedEqBot2 (e:BinFm.TSmul M) (m:ℤ):iteratedPreimage e m ⊓ sumSm2 e m = ⊥ := by
  rw [inf_comm, sumSm2, supEqBot _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]
/-- 用交与并展开S -/
theorem sEqPreimage (hS:L2F.PairingsAt e.z e.z' S) (m:ℤ):S = (S ⊓ iteratedPreimage e m) ⊔ (S ⊓ sumSm2 e m) := by
  refine le_antisymm ((sEqSup hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))
/-- 核验点与超平面中的n -/
theorem iteratedPreimage3 {n n':M.F} (h:L2F.IsOpp n n') (hz:L2F.stepCan n n' e.z) (hz':L2F.stepCan n n' e.z') (m:ℤ) :
    L2F.PairingsAt n n' (iteratedPreimage e m) := (h.unfoldNonpos (hz _) (hz' _)).2
/-- 验证iteratedHz -/
theorem iteratedHz {n n':M.F} (h:L2F.IsOpp n n') (hz:L2F.stepCan n n' e.z) (hz':L2F.stepCan n n' e.z') (m:ℤ) :
    L2F.PairingsAt n n' (sumSm2 e m) := h.supA _ fun m' _ => iteratedPreimage3 h hz hz' m'
/-- 以交的值计算配对 -/
theorem mat189 (hS:L2F.PairingsAt e.z e.z' S) {x:M.F} (hx:L2F.stepCan e.z e.z' x) :
    cPair (L2F.ofLatEl S) x = ∑ m ∈ mulMemMap e, cPair (L2F.ofLatEl (S ⊓ iteratedPreimage e m)) x := by
  simp only [L2F.stepE3]
  rw [← integral_finsetSum _ fun m _ => L2F.intgGtStep _ x]
  congr 1
  ext a
  rw [iteratedPreimageE (e.topA.unfoldNonpos hS (hx a)).2, iteratedPreimageE hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp
/-- 化简证x换成y不改变cPair -/
theorem mat393 {x y:M.F} (h: ∀ a, x.step a ⊓ S = y.step a ⊓ S):cPair (L2F.ofLatEl S) x = cPair (L2F.ofLatEl S) y := by
  simp only [L2F.stepE3, inf_comm S, h]
end APF.ResGeo
end
end

/- P.M24947 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} [Fintype ι]
/-- 将BinFm.toZeroMat化为矩阵 -/
theorem onePtE5 (a:K):BinFm.toZeroMat (a:OnePoint K) = !![1, -a; 0, 1] := rfl
/-- 化简证行列式非零 -/
theorem onePtNeZero (a:K):(BinFm.toZeroMat (a:OnePoint K)).det ≠ 0 := by simp [onePtE5]
/-- 化简证函数两两性质 -/
theorem pairwiseNeOnePt {k:ℕ} {c:Fin k → K} (h:Function.Injective c):Pairwise fun v w =>
    BinFm.toZeroMat (c v:OnePoint K) 0 0*BinFm.toZeroMat (c w:OnePoint K) 0 1 ≠
      BinFm.toZeroMat (c v:OnePoint K) 0 1*BinFm.toZeroMat (c w:OnePoint K) 0 0 := fun v w hvw => by
  simpa [onePtE5] using (h.ne hvw).symm
variable [Infinite K]
end APF.ResGeo
end
end
