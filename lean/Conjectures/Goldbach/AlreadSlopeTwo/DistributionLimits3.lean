import Conjectures.Goldbach.AlreadSlopeTwo.DistributionLimits2
import Conjectures.Goldbach.AlreadSlopeTwo.NullSpaceCertificates

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 -/

section -- P.M94884
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LimitGeometry ProbabilityTheoryMeasurableIdTheory
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] (o : Fin R.n)
/-- 以 if p.1 = α then elim7 o t p.2 else 0 定义此量。 -/ def elimAux_117 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then elim7 o t p.2 else 0
/-- 求出 W.K Z (elimAux_117 o t α) 的等价表达式。 -/ theorem elimEq_58 [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (elimAux_117 o t α) = W.elimAux_26 o t (Z α) := W.iteEqRightIteEqLeftGt h α (elim7 o t)
/-- 分情况证明matA的等式。 -/ theorem matrixEqZero_108 {Z : σ → smVarieties} (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    matA (W.elimAux_26 o s (Z α)) (W.elimAux_26 o t (Z γ)) = 0 := by
  classical
  rw [← elimEq_58 W o h, ← elimEq_58 W o h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [elimAux_117, hδ, hNeA]
  · simp [elimAux_117, hδ]
/-- 求出 W.K ![X, Y] (fun p => elim7 o t p.2) 的等价表达式。 -/ theorem elimEq_75 {X Y : smVarieties} (h : FamA R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => elim7 o t p.2) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t Y)) := W.finCasesConvLhsGt h _
/-- 改写后证明和的等式。 -/ theorem elimEq_60 {X V : smVarieties} (h : FamA R ![X, V]) {z} (hs : R.MesUnif (V + (1 : unifOnA) • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (V + (1 : unifOnA) • X)) (W.elimAux_26 o t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t V)) := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← elimEq_75 W o h, ← elimEq_75 W o (famAux_17 h (β := 1) (cGt 1) h1 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (cGt 1) (cGt 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl
/-- 证明 W.z2A 非负。 -/ theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ}
/-- 以 (32 * R.n * r + 64 * R.n ^ 2) * W.z2A 为上界。 -/
theorem distLePow_54 (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt 1) (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖)
    (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0)) (hi : R.ProdRealCond V ![X, L, Y])
    (hcd : W.contEqFderiv 𝔭 (W.elimAux_26 o r V) (W.elimAux_26 o r (V + (1 : unifOnA) • X)) = 0) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.elimAux_26 o r X) (W.elimAux_26 o r V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.elimAux_26 o r L) (W.elimAux_26 o r V))) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xAux_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MesUnif (V + (1 : unifOnA) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realCondFinInf V).symm
  have xMembership_2 : FamA R ![X, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 0 d.realAux_15))
  have fL : FamA R ![L, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 1 d.xAux_7))
  have h5 := W.distLeMul_23 (o := o) hWeightedHomogComponent hc hl hW d.locA4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.elimAux_26 o r (V + (1 : unifOnA) • X + (𝔭.finInf ^ r) • Y) = W.elimAux_26 o r (V + (1 : unifOnA) • L) := by
    rw [one_smul unifOnA L]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realCondFinInf V).symm
  rw [e] at h5
  have h5' := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.z2A ≤ 4 * R.n * √W.z2A by gcongr; exact o.2.le)
  have p₁ : matA (W.elimAux_26 o r (V + (1 : unifOnA) • X)) (W.elimAux_26 o r V) = 0 :=
    matrixEqZero_108 W o (famAux_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : matA (W.elimAux_26 o r (V + (1 : unifOnA) • L)) (W.elimAux_26 o r V) = 0 := matrixEqZero_108 W o (famAux_17 fL d.exp d.ne hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogComponent (p₁.trans p₂.symm).le h5'
  rw [elimEq_60 W o xMembership_2 hW, elimEq_60 W o fL hVMemL, hcd] at h4
  have hn : idealEqLog (W.elimAux_26 o r V) ≤ r * √W.z2A := W.mulBoundAux_40 hV r
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (valueNonneg_79 W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2A) * (r * √W.z2A) + 4 * (4 * R.n * √W.z2A) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
/-- 以 e 为上界。 -/ theorem distLeE_6 (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
    (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvAux : R.FilterLogCond v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MesUnif V v → R.ProdRealCond V ![X, L, Y] →
      dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t L) (W.elimAux_26 o t V))) ≤ e) :
    dist (W.ν 𝔭 (W.elimAux_26 o t X)) (W.ν 𝔭 (W.elimAux_26 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogComponent _ _ e (t * √W.z2A) fun m => ?_
  obtain ⟨V, hV, hi, elimAux_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvAux
  have mvPBd4 : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => X) V) _ := elimAux_171 (fun _ _ x => x 0) _ hX
  have algMapA : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => L) V) _ := elimAux_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := FamA.famAux_2 mvPBd4
  have fL := FamA.famAux_2 algMapA
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, elimAux_117 o t (.inl ()), elimAux_117 o t (.inl ()),
    fun l => elimAux_117 o t (.inr l), fun l => elimAux_117 o t (.inr l), xMembership_2, fL,
    hc _ _ mvPBd4 (by rintro (_ | _) <;> assumption), hc _ _ algMapA (by rintro (_ | _) <;> assumption),
    elimEq_58 W o xMembership_2 t _, elimEq_58 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [elimEq_58 W o xMembership_2, elimEq_58 W o fL]
    rfl
  · rw [elimEq_58 W o xMembership_2]
    exact W.mulBoundAux_40 (hV.addGtLog k) t
  · simp only [elimEq_58 W o xMembership_2]
    exact matrixEqZero_108 W o xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addEq_24 xMembership_2, W.addEq_24 fL, elimEq_58 W o xMembership_2, elimEq_58 W o xMembership_2, elimEq_58 W o fL, elimEq_58 W o fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)
/-- 化简后得到 z ∈ 𝔖。 -/ theorem zMembership_3 {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
/-- 利用单调性证明和的等式。 -/ theorem finGtAdd {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) : W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    rw [← expEqPow_3 hJA, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prLePow hPi hJA).2.2.2
  calc R.J i * ((valSr.fin P).finInf i : ℝ) = R.J i * P i := by simp [valSr.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
/-- 给出 2 * R.J i * Real.exp (z i) 的上界。 -/ theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
/-- 逐点验证乘方的等式。 -/ theorem finGtPow {P : ℕ → ℕ} {x} {X₂ : smVarieties} (h : R.MesUnif X x) (h₂ : R.MesUnif X₂ x)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    ValSubringLocLocXData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, locAux_20 _ (h.1 ()) (h₂.1 ()), cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_, belowAux_6 _ h h₂ ?_, ?_⟩
  · have e : (valSr.fin P).finInf ^ r = coeffEqSupp fun i => P i ^ r := funext fun i => by simp [valSr.finInf]
    rw [one_smul, e]
    exact realCond hc
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    rw [le_div_iff₀ hJA]
    linarith
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - 0) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hJA (Real.exp_pos (x i))]
/-- 以 (32 * R.n * r + 64 * R.n ^ 2) * W.z2A 为上界。 -/ theorem distLePow_19 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x}
    (hx : TowerConstsAux R 𝔖 x) {X₂ : smVarieties} (h : R.MesUnif X x) (h₂ : R.MesUnif X₂ x) (r : ℕ)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.elimAux_26 o r X)) (W.ν (.fin P) (W.elimAux_26 o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
  have hl := finGtAdd W hP hg hx (h.2.1 ()) r
  have d := finGtPow h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
    have := valueNonneg_79 W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_6 W o (UFTopUnif.finAux_4 hP) hg.1 h h₂ (zMembership_3 hx) (zMembership_3 hx)
    d.locA4 top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine distLePow_54 W o d (UFTopUnif.finAux_4 hP) hg.1 hl hV hi ?_
  have cVImpl : R.LocMeasureCond_2 ![V, X] _ := measureRealNonneg hV d.detLog hi 0 h
  have evalEqZero_3 : FamA R ![V + (1 : unifOnA) • X, V] := famAux_17 (.famAux_2 (finCasesAux cVImpl)) d.exp d.ne (d.detLogBelow hV hi).1
  rw [one_smul] at evalEqZero_3 ⊢
  have clean : W.RampProfiles (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨top.1, zMembership_3 hx⟩) (by simpa using d.facBd)
  exact clean _ (W.rangeMembership_4 evalEqZero_3 r 0) _ (W.rangeMembership_4 evalEqZero_3 r 1)
end APF.Ultralimits.ILeSqLe
end

section -- P.M59742
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LimitGeometry ProbabilityTheoryMeasurableIdTheory
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ]
/-- 给出 idealEqLog (W.K Z (elimAux_19 o t)) ^ 2 的上界。 -/ theorem powLeCard_7 {Z : σ → smVarieties} (h : FamA R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : idealEqLog (W.K Z (elimAux_19 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.z2A) := by
  rw [MetricCone.powEqRk, W.matrixEqMin h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (elimAux_19 o t (α, j) : ℝ) * elimAux_19 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [elimAux_19, elim7, apply_ite NNReal.toReal, sq]
  have hκ := W.hValuePos_7.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, z2A]
  gcongr
  exacts [ht α, (o α).2]
variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → smVarieties}
/-- 以 8 * δ * N + 4 * δ ^ 2 为上界。 -/ theorem distLePow_34 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) (hz : ∀ α, TowerConstsAux R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.LocMeasureCond_2 A z) {α : σ} {X : smVarieties} (h' : R.LocMeasureCond_2 (Function.update A α X) z)
    (hc : R.RealZMODCond (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2) (hN : idealEqLog (W.K A (elimAux_19 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (elimAux_19 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (elimAux_19 o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.MesUnif X (z α) := by simpa only [Function.update_self] using h'.addGtLog α
  have h8Aux := (distLePow_19 W (o α) hP hg (hz α) (h.addGtLog α) hX (k α) hc).trans hδ
  refine (W.distLePow_8 (o := o α) (UFTopUnif.finAux_4 hP) hg.1 (fun β => zMembership_3 (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h8Aux hValueNonneg)).trans ?_
  gcongr
/-- 以 Fintype.card σ * e 为上界。 -/ theorem distLeCard_30 {𝔭 : valSr} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s → dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ
/-- 以 Fintype.card σ * e 为上界。 -/ theorem distLeCard_21 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    (hz : ∀ α, TowerConstsAux R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise C A) z)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.z2A)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K C (elimAux_19 o fun α => k α))) ≤ Fintype.card σ * e := by
  refine distLeCard_30 W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine distLePow_34 W hP hg hz o k (h s) h' ?_ hValueNonneg (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (powLeCard_7 W (.famAux_2 (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := valueNonneg_79 W
    gcongr
    exact hk α
/-- 选取 δ 使 0 ≤ δ。 -/ theorem powBoundAux_263 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have valueNeZero_6 : 0 < θ := by positivity
  have hEMem2 : θ ≤ 1 := min_le_left _ _
  have hPowEqLeDivIff_2 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring
end APF.Ultralimits.ILeSqLe
end

section -- P.M26283
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 证明与Z₃有关的存在性结论。 -/ theorem existsRealZMODCondPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) : ∃ Z₃ : σ → smVarieties, (∀ α, R.RealZMODCond (Q α) (Z α) (Z₃ α) ∧ R.RealZMODCond (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise Z₃ Z) z ∧ R.LocMeasureCond_2 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ILeSqLe.locSubsetPiecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨mvPolyBound α, ILeSqLe.realZMODCondV (ILeSqLe.realZMODCond (hc α)) (mvPolyBound α)⟩,
    fun s => ⟨hZImpl s s.subset_univ, hZNotMemLattice s s.subset_univ⟩⟩
end UFTopUnif
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 以 ε * r 为上界。 -/ theorem realZMODCondLeMul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → smVarieties}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH 𝔖 P → (∀ α, TowerConstsAux R 𝔖 (z α)) → R.LocMeasureCond_2 Z z →
      R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (elimAux_19 o fun α => k α))) ≤ ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [ILeSqLe.powBoundAux_263 (32 * R.n * T * W.z2A) (64 * R.n ^ 2 * W.z2A)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.z2A))) hη] with r ⟨δ, hValueNonneg, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, mvPolyBound, hC⟩ := UFTopUnif.existsRealZMODCondPiecewise h h₂ _ (fun α => ProbabilityTheoryMeasurableIdTheory.oneLeExp hP (h.2.1 α) (k α)) hc
  have hLe_2 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.z2A)) = √(Fintype.card σ * (T ^ 2 * W.z2A)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := ILeSqLe.distLeCard_21 W hP hg hz o k (fun s => (hC s).1) (fun α => (mvPolyBound α).1) hk hValueNonneg hLe_2 (by positivity) he
  have right := ILeSqLe.distLeCard_21 W hP hg hz o k (fun s => (hC s).2) (fun α => (mvPolyBound α).2) hk hValueNonneg hLe_2 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp
end LimitGeometry
end APF.Ultralimits
end

section -- P.M81763
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
/-- 给出 sqrtBd 的逐点定义。 -/ noncomputable def sqrtBd (R : UFTopUnif) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
omit [Fintype σ] in
/-- 证明关于TowerConstsAux的断言。 -/
theorem towerConstantsSqrtBound (z : σ → ℕ → ℝ) (α : σ) : LimitGeometry.TowerConstsAux R (sqrtBd R z) (z α) := fun k => ⟨(α, k), rfl⟩
/-- 要求以 e 为上界。 -/ def DerMid (W : LimitGeometry R) (Z : σ → smVarieties) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → smVarieties), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH (sqrtBd R z) P →
    R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) → dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e
/-- 逐步推得与乘方有关的存在性结论。 -/ theorem mulLeCard2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have hkjA := fun α => tendstoGtLog_15 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hkjA
  refine projectiveVarietiesMemReal h.1 (fun b α i => u b i ^ k α) ?_
    (h.detNeMap (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => filterUpwardsEventually (hkjA α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _), fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((UFTopUnif.limsupReal (hkjA α)).trans_lt (ht α))
/-- 选取 p 使 (∀ g ∈ G, g • p = p)。 -/
theorem mvPId10 (W : LimitGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : DerMid W Z z k a e) {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subA i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValH (sqrtBd R z) P)
    (ok : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (G : Subgroup ProjVarsAux)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCond (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjVarsAux)⟩
  obtain ⟨p, fix, opTgt⟩ := CAT0.distLeR (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) (h.smul g) fun α => ?_
      exact realZMODCond_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, opTgt⟩
/-- 构造满足距离条件的 u。 -/
theorem unionEqNumField {a' b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a' b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : DerMid W.toLimitGeometry Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtE, hgood⟩ := W.good (sqrtBd R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hTendstoGtLog⟩ :=
    R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtE 1 (UFTopUnif.cGt 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hk ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLimitGeometry h st
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finAux_6 hw (hTendstoGtLog β)) G fun g hg α => hcongrA β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix opTgt using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finAux_6 hw (hTendstoGtLog β), UFTopUnif.limsupReal (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, opTgt⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
end APF.Ultralimits.DepthAsymptoticsTheory
end

section -- P.M96906
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
/-- 选取 C 使 dist (W.K Z a) (W.K Z a') ≤ C。 -/ theorem distBd82 (W : LimitGeometry R) {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.distEqMin h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.hValuePos_7.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)
omit [Fintype σ] in
/-- 以 1 为上界。 -/ theorem elimSmulApply (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(elimAux_19 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • elimAux_19 o t) p| ≤ 1 := by
  simp only [elimAux_19, elim7, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp
/-- 选取 r 使 0 < r。 -/ theorem distStrictBd (W : LimitGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) : ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      DerMid W Z z k (elimAux_19 o fun α => k α) (e * r) ∧ dist (W.K Z (elimAux_19 o fun α => k α)) ((r : ℝ≥0) • W.K Z (elimAux_19 o t)) ≤ e * r := by
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 h
  obtain ⟨C, hC⟩ := distBd82 W evalEqZero_3
  have facBd : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, signE, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    facBd (NNReal.coe_pos.2 (ht α)) 1).and ((facBd he C).and (W.realZMODCondLeMul (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (towerConstantsSqrtBound z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.combEqFamEq evalEqZero_3, mul_comm e]
    exact (hC _ _ (elimSmulApply o t r)).trans signE
/-- 选取 τ 使 τ.m * v ≤ 1。 -/ theorem tNeZMod {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α)) {e v : ℝ} (he : 0 < e) (hvAux : 0 < v) :
    ∃ τ : W.toLimitGeometry.CharZeroInj, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (idealEqLog (W.K Z (elimAux_19 o t)) + 2 * e) ∧
      ∀ x, matA x (W.K Z (elimAux_19 o t)) - (v * idealEqLog (W.K Z (elimAux_19 o t)) + 2 * e) * idealEqLog x ≤ τ.mvP4 x := by
  set ω := W.K Z (elimAux_19 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := distStrictBd W.toLimitGeometry h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := expBound_23 one_pos hvAux
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hkjA : ∀ α, m * (k α * (v / r)) < R.logLeRk2 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.logLeRk2 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, fixed, opTgt⟩ := unionEqNumField W h st (fun α => (hk α).1) m (div_pos hvAux hr') hkjA
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (opTgt β) ((W.hDistBound _ _ _ (ok β).1).trans close))
    linarith
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (idealEqLog ω + 2 * e) := fun β => by
    have h₁ := distLeAdd_21 W.toLimitGeometry (ok β).1 _ _ (valuationIff_2 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩, hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (matA x ω - 2 * e * idealEqLog x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLimitGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * matA x ω ≤ v * (idealEqLog x * idealEqLog ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (MetricCone.matLeMul x ω) (abs_nonneg _) hvAux.le
  have tail : m * v * (2 * e * idealEqLog x) ≤ 2 * e * idealEqLog x := mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith
/-- 选取 v 使 0 < v。 -/ theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
/-- 改写后证明 m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ)。 -/
theorem powBoundAux_174 {m v : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))
end APF.Ultralimits.DepthAsymptoticsTheory
end

section -- P.M01155
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {σ : Type} [Fintype σ]
/-- 选取 τ 使 τ.bound ≤ ε。 -/
theorem boundLeMvPoly {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLimitGeometry.CharZeroInj, τ.bound ≤ ε ∧ ∀ x, matA x (W.K Z (elimAux_19 o t)) - ε * idealEqLog x ≤ τ.mvP4 x := by
  set M := idealEqLog (W.K Z (elimAux_19 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := DepthAsymptoticsTheory.powPos_3 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hValBd, mvP4⟩ := DepthAsymptoticsTheory.tNeZMod W h o ht (e := ε / 4) (by positivity) hvAux
  refine ⟨τ, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [LimitGeometry.CharZeroInj.bound, hValBd]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact DepthAsymptoticsTheory.powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · gcongr
    linarith
/-- 利用单调性证明 matA x (W.K Z (elimAux_19 o t)) ≤ W.D x。 -/
theorem distNonnegLeOfForallPosLeAddLe {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    (x : W.X) : matA x (W.K Z (elimAux_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, mvP4⟩ := W.boundLeMvPoly h o ht (ε := δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end

section -- P.M16581
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.PPM.FramesWeightsTheory
open Ultralimits Ultralimits.UFTopUnif
section Frames
variable {n : ℕ}
/-- 逐点验证 rkE (0 : Pt unifOnA) Z = Z。 -/ theorem zEq_14 (Z : mat2 n → smVarieties) : rkE (0 : Pt unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [rkE]
/-- 用mat2定义 isTranscendenceBasisElim_2。 -/ def isTranscendenceBasisElim_2 (s : Finset (InrD n)) (y : Pt unifOnA) (Z : mat2 n → smVarieties) : mat2 n → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y β.submatId • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
/-- 逐点验证 isTranscendenceBasisElim_2 ∅ y Z = Z。 -/ theorem emptyEqZ (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2]
/-- 求出 isTranscendenceBasisElim_2 Finset.univ y Z 的等价表达式。 -/
theorem univEqFinrankEq_2 (y : Pt unifOnA) (Z : mat2 n → smVarieties) : isTranscendenceBasisElim_2 Finset.univ y Z = rkE y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [isTranscendenceBasisElim_2, rkE]
/-- 求出 isTranscendenceBasisElim_2 (insert β s) y Z 的等价表达式。 -/
theorem insertEq_6 {s : Finset (InrD n)} {β : InrD n} (hβ : β ∉ s) (y : Pt unifOnA) (Z : mat2 n → smVarieties) :
    isTranscendenceBasisElim_2 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) (isTranscendenceBasisElim_2 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ, hβ]
    · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ]
  · simp [isTranscendenceBasisElim_2, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
/-- 用归纳法证明 P (rkE y Z)。 -/ theorem finrankEqDep_3 {P : (mat2 n → smVarieties) → Prop} {y : Pt unifOnA} {Z : mat2 n → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y β.submatId) V)) : P (rkE y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD n)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
/-- 用toFun定义 matrixAux_388。 -/ def matrixAux_388 {A : Type} [CommRing A] (y : Pt A) : (mat2 n → A) →+ (mat2 n → A) where
  toFun := rkE y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [rkE]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [rkE, Pi.add_apply, smul_eq_mul]
      ring
    · rfl
/-- 逐点验证Function.Surjective的等式。 -/ theorem surjectiveDep {A : Type} [CommRing A] (y : Pt A) : Function.Surjective (matrixAux_388 (n := n) y) := fun v =>
  ⟨rkE (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [matrixAux_388, rkE]⟩
end Frames
section Weights
variable {n : ℕ}
/-- 化简后得到 β.submatId = 6 ↔ β = none。 -/ theorem iffCastSuccLtLast {β : InrD n} : β.submatId = 6 ↔ β = none := by
  rcases β with _ | ⟨l, j⟩
  · simp [InrD.submatId]
  · simpa [InrD.submatId] using (Fin.castSucc_lt_last l).ne
/-- 证明 β.matDep < n。 -/ theorem nBd2 (hn : 0 < n) (β : InrD n) : β.matDep < n := by
  rcases β with _ | ⟨l, j⟩
  exacts [hn, j.2]
/-- 以 ⟨β.matDep, nBd2 hn β⟩ 定义此量。 -/ def valIdL (hn : 0 < n) (β : InrD n) : Fin n := ⟨β.matDep, nBd2 hn β⟩
/-- 以 if α.2 then t α.1 else s α.1 定义此量。 -/ def comapEqVal (s t : InrD n → ℝ≥0) (α : mat2 n) : ℝ≥0 := if α.2 then t α.1 else s α.1
/-- 求出 wt s t 的等价表达式。 -/ theorem depAux_40 (hn : 0 < n) (s t : InrD n → ℝ≥0) : wt s t = elimAux_19 (fun α => valIdL hn α.1) (comapEqVal s t) := by
  funext q
  simp [wt, elimAux_19, elim7, valIdL, comapEqVal, Fin.ext_iff]
/-- 求出 wt s t ((β, false), j) 的等价表达式。 -/ theorem depEqElim (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, false), j) = elim7 (valIdL hn β) (s β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 求出 wt s t ((β, true), j) 的等价表达式。 -/ theorem depEqElim_2 (hn : 0 < n) (s t : InrD n → ℝ≥0) (β : InrD n) (j : Fin n) :
    wt s t ((β, true), j) = elim7 (valIdL hn β) (t β) j := by
  simp [depAux_40 hn, elimAux_19, comapEqVal]
/-- 分情况证明 wt (s + s') (t + t') = wt s t + wt s' t'。 -/ theorem depAux_22 (s s' t t' : InrD n → ℝ≥0) : wt (s + s') (t + t') = wt s t + wt s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
/-- 分情况证明 wt (ξ • s) (ξ • t) = ξ • wt s t。 -/ theorem depAux_36 (ξ : ℝ≥0) (s t : InrD n → ℝ≥0) : wt (ξ • s) (ξ • t) = ξ • wt s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证 wt s t = 0 ↔ s = 0 等条件。 -/ theorem depAux_38 (hn : 0 < n) {s t : InrD n → ℝ≥0} : wt s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hn, elim7] using congrFun h ((β, false), valIdL hn β)
  · simpa [depEqElim_2 hn, elim7] using congrFun h ((β, true), valIdL hn β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
/-- 分情况证明wt的等式。 -/ theorem elimEq_20 (hn : 0 < n) {s : InrD n → ℝ≥0} (hs : ∀ β, s β = if InrD.submatId β = 6 then 1 else 0) :
    wt s 0 = fun p => if p.1 = (none, false) then elim7 (valIdL hn none) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = none <;> simp [depEqElim hn, hs, iffCastSuccLtLast, hβ, elim7]
  · simp [wt]
end Weights
/-- 逐点验证 a = 0。 -/ theorem aEqZero_7 {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z)
    {a : σ × Fin R.n → ℝ≥0} (e : W.K Z a = 0) : a = 0 := by
  have sum := W.matrixEqMin h a a
  rw [e, MetricCone.matrixEqZero_37, eq_comm] at sum
  have κ := W.hValuePos_7
  funext ⟨α, j⟩
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 sum α (Finset.mem_univ _)
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₁ j (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h₂ j (Finset.mem_univ _)
  have h₄ := (mul_eq_zero.1 h₃).resolve_right (by positivity)
  simpa using h₄
variable {R : UFTopUnif}
/-- 证明极限的等式。 -/ theorem tendstoGtLog_26 : Tendsto (fun i => R.logA17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter
/-- 改写后证明极限的等式。 -/ theorem tendstoGtFilter_4 (t : ℝ) : Tendsto (fun i => t * R.J i / R.J i) (R.U : Filter ℕ) (𝓝 t) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hJA
  rw [mul_div_cancel_right₀ _ hJA.ne']
/-- 证明 R.FilterLogCond R.logA17 等条件。 -/ theorem logEqZero : R.FilterLogCond R.logA17 ∧ R.logLeRk2 R.logA17 = 0 :=
  tEq_2 (Eventually.of_forall fun _ => le_rfl) two_pos tendstoGtLog_26
/-- 改写后证明 R.FilterLogCond (fun i => t * R.J i) 等条件。 -/ theorem mulEqT {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    R.FilterLogCond (fun i => t * R.J i) ∧ R.logLeRk2 (fun i => t * R.J i) = t := by
  refine tEq_2 ?_ h2 (tendstoGtFilter_4 t)
  filter_upwards [tendstoGtLog_26.eventually_le_const h0, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rwa [div_le_iff₀ hJA] at hi
/-- 改写后证明对数的等式。 -/ theorem tendstoGtLog_4 {u : unifOnA} (h : R.FilterExp2 u) : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.logLeRk2 fun i => Real.log (max 1 |(u i : ℝ)|))) := by
  have e : ∀ i, Real.log (max 1 |(u i : ℝ)|) = Real.log ((u i).natAbs : ℕ) := fun i => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rcases (u i).natAbs.eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [max_eq_right (by exact_mod_cast h0)]
  simp only [e]
  obtain ⟨C, hC⟩ := h
  exact (FilterExp2.filterGtLog ⟨C, hC.mono fun i hi => by simpa using hi⟩).1
/-- 证明对数的等式。 -/ theorem tendstoGtLog_5 (c : ℤ) :
    Tendsto (fun i => Real.log (max 1 |(c : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendstoFilter
/-- 以 Real.exp (t * R.J i) 为上界。 -/ theorem expBound_21 {u : unifOnA} {r t : ℝ}
    (h : Tendsto (fun i => Real.log (max 1 |(u i : ℝ)|) / R.J i) (R.U : Filter ℕ) (𝓝 r)) (ht : r < t) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (R.logA17 i) ≤ Real.exp (t * R.J i) := by
  have lim := (OfDiscreteIco.tendstoGtLog_8.add h).add tendstoGtLog_26
  rw [zero_add, add_zero] at lim
  filter_upwards [lim.eventually_le_const ht, tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  rw [← add_div, ← add_div, div_le_iff₀ hJA] at hi
  refine le_trans ?_ (Real.exp_le_exp.2 hi)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hJA, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
  gcongr
  exact le_max_right _ _
/-- 改写后证明 R.MatDer ((c : unifOnA) • X)。 -/
theorem filterUpwardsExpBound {X : smVarieties} (h : R.MesUnif X R.logA17) (c : ℤ) : R.MatDer ((c : unifOnA) • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 h.finEqRk _ ?_
  filter_upwards [expBound_21 (u := c) (tendstoGtLog_5 c) hε, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
/-- 证明R.FilterRealCond的等式。 -/ theorem prodGt_11 {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ} (hNeA : γ ≠ α)
    (u : unifOnA) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z α i ω, (u • Z γ) i ω))
      ((prodMes.map (Z α i)).prod (prodMes.map ((u • Z γ) i))) :=
  ProbabilityTheoryMeasurableIdTheory.expGt_4 (V := fun _ : Unit => u • Z γ) (h.1 α) (fun _ i => (h.1 γ i).comp (u i * ·))
    ((h.measureGtMono α (fun _ : Unit => γ) fun _ => hNeA).comp (h.1 α) (fun _ => h.1 γ) fun _ i x => u i * x ()) ()
end APF.PPM.FramesWeightsTheory
end

section -- P.M17587
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐点验证 rkE dep (0 : ι → unifOnA) Z = Z。 -/ theorem zEq_14 (Z : mat2 dep → smVarieties) : rkE dep (0 : ι → unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [rkE]
/-- 用mat2定义 matrixDep_16。 -/ def matrixDep_16 (s : Finset (InrD dep)) (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : mat2 dep → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y (InrD.submatId β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
/-- 逐点验证 matrixDep_16 ∅ y Z = Z。 -/ theorem emptyEqZ (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : matrixDep_16 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16]
/-- 逐点验证 matrixDep_16 Finset.univ y Z = rkE dep y Z。 -/
theorem univEqFinrankEq_2 (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : matrixDep_16 Finset.univ y Z = rkE dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16, rkE]
/-- 求出 matrixDep_16 (insert β s) y Z 的等价表达式。 -/
theorem insertEq_6 {s : Finset (InrD dep)} {β : InrD dep} (hβ : β ∉ s) (y : ι → unifOnA) (Z : mat2 dep → smVarieties) :
    matrixDep_16 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) (matrixDep_16 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ, hβ]
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ]
  · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
/-- 用归纳法证明 P (rkE dep y Z)。 -/ theorem finrankEqDep_3 {P : (mat2 dep → smVarieties) → Prop} {y : ι → unifOnA} {Z : mat2 dep → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) V)) : P (rkE dep y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD dep)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
end Frames
section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
/-- 以 ⟨InrD.matDep β, nBd2 hd β⟩ 定义此量。 -/ def arithmeticAux_12 (hd : ∀ l, dep l ≤ n) (β : InrD dep) : Fin n := ⟨InrD.matDep β, nBd2 hd β⟩
/-- 以 if α.2 then t α.1 else s α.1 定义此量。 -/ def arithmeticAux_216 (s t : InrD dep → ℝ≥0) (α : mat2 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1
/-- 逐点验证wt的等式。 -/ theorem depAux_40 (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) :
    wt dep (n := n) s t = elimAux_19 (fun α => arithmeticAux_12 hd α.1) (arithmeticAux_216 s t) := by
  funext q
  simp [wt, elimAux_19, elim7, arithmeticAux_12, arithmeticAux_216, Fin.ext_iff]
/-- 求出 wt dep s t ((β, false), j) 的等价表达式。 -/ theorem depEqElim (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) (β : InrD dep) (j : Fin n) :
    wt dep s t ((β, false), j) = elim7 (arithmeticAux_12 hd β) (s β) j := by
  simp [depAux_40 hd, elimAux_19, arithmeticAux_216]
/-- 求出 wt dep s t ((β, true), j) 的等价表达式。 -/ theorem depEqElim_2 (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) (β : InrD dep) (j : Fin n) :
    wt dep s t ((β, true), j) = elim7 (arithmeticAux_12 hd β) (t β) j := by
  simp [depAux_40 hd, elimAux_19, arithmeticAux_216]
/-- 分情况证明和的等式。 -/ theorem depAux_22 (s s' t t' : InrD dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
/-- 分情况证明wt的等式。 -/ theorem depAux_36 (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
/-- 逐点验证 wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0。 -/
theorem depAux_38 (hd : ∀ l, dep l ≤ n) {s t : InrD dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hd, elim7] using congrFun h ((β, false), arithmeticAux_12 hd β)
  · simpa [depEqElim_2 hd, elim7] using congrFun h ((β, true), arithmeticAux_12 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
/-- 以 ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩ 定义此量。 -/ def depAux_95 (ϖ : ι) (h1 : dep ϖ = 1) : InrD dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩
/-- 借助整数运算证明 InrD.submatId β = ϖ ↔ β = depAux_95 ϖ h1。 -/
theorem depIff_9 {ϖ : ι} (h1 : dep ϖ = 1) {β : InrD dep} : InrD.submatId β = ϖ ↔ β = depAux_95 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : InrD dep => b.1.1) e
/-- 分情况证明wt的等式。 -/ theorem singleEqInr (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : InrD dep → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (depAux_95 ϖ h1, false) then elim7 (arithmeticAux_12 hd (depAux_95 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = depAux_95 ϖ h1 <;> simp [depEqElim hd, hs, depIff_9 h1, hβ, elim7]
  · simp [wt]
end Weights
/-- 改写后证明 R.MatDer (u • X)。 -/ theorem valuationLtR {R : UFTopUnif} {X : smVarieties} (h : R.MesUnif X R.logA17) {u : unifOnA} (hu : R.FilterExp2 u)
    (h0 : R.logLeRk2 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.MatDer (u • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 h.finEqRk _ ?_
  filter_upwards [PPM.FramesWeightsTheory.expBound_21 (PPM.FramesWeightsTheory.tendstoGtLog_4 hu) (h0.trans_lt hε),
    UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
end Arithmetic.G
end
end

section -- P.M99558
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
/-- 要求存在满足模整数环条件的 s。 -/ def DepSubmodCond (X : mat7) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
      (ζ : Ultralimits.BotCases W n) (σ : ℝ) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p → v₀ ≤ relDep s ζ E σ ∧ ∀ q ∈ 𝒲,
        |RLat.rel (sub4 s ζ E σ y q.1) (sub4 s ζ E σ y q.2) - relDep s ζ E σ * comapA p dep (s.N * σ) y q.1 q.2|
          ≤ η * relDep s ζ E σ
/-- 要求 (MatrixDepTightData dep X R τ) 的非空性。 -/ def DepMatrixCond_7 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (MatrixDepTightData dep X R τ)
/-- 要求满足 DepMatrixCond_7 X。 -/ def ArithCond_154 (X : mat7) : Prop := (∀ R : UFTopUnif, 0 < R.n → Nonempty (PPM.FSF X R)) → DepMatrixCond_7 X
/-- 用存在条件刻画与矩阵有关的性质。 -/ def DepSubmodCond_2 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → unifOnA) (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, NatAbsMin R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η → ∃ s : UFRep, ∀ᶠ p in R.filterPrimes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |RLat.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * comapA (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
/-- 要求满足 DepSubmodCond_2 X。 -/ def ArithCond_145 (X : mat7) : Prop := DepSubmodCond X → DepSubmodCond_2 X
/-- 以 fun i => (Y z ϖ i).toNat 定义此量。 -/ def toNatAux_3 {ι V : Type} (Y : V → ι → unifOnA) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat
/-- 规定矩阵所需满足的全称条件。 -/ def DepSmallCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (s : UFRep)
    (k : ℕ) {V : Type} (Y : V → ι → unifOnA) (o : V) (small : Set V) (r : SmRules ι V), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, NatAbsMin R τ (Y v)) → Y o = 0 → (∀ v ∈ small, LogMaxCond R (Y v)) →
    r.S.ForAllA (IhCases.SrLam k) → (r.K o).ForAllA (fun a => a.SrLam k ∧ a.saA small) → (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (valSr.fin (toNatAux_3 Y r.z f.ϖ)).SrLam R ∧
      0 < (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R ∧ 2 * (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).LinearIndependentCond_2 R (.fin (toNatAux_3 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) * RLat.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g * (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum
/-- 要求存在 p 使 ¬ (p : ℤ) ∣ M。 -/ def PrimeValCond (T : FinRules) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧ T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
/-- 要求存在 i 使 PrimeValCond T (J i) (y i) (M i)。 -/ def ValCond_31 (T : FinRules) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ intHt (M i) ≤ T.k * J i) → ∃ i, PrimeValCond T (J i) (y i) (M i)
/-- 要求满足 ValCond_31 T。 -/ def ValCondCond_2 (X : mat7) : Prop := DepMatrixCond_7 X → DepSubmodCond_2 X → DepSmallCond X → ∀ T : FinRules, T.ArBd → ValCond_31 T
end Arithmetic.G
end
end

section -- P.M60705
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
/-- 构造满足乘方条件的 σ₁。 -/ private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
/-- 用线性估计证明与D有关的存在性结论。 -/ private theorem equivFinE (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D} (h : WittDualLift p (dep := dep) m.a.T D P.N)
/-- 用p定义 depAux_50。 -/ abbrev depAux_50 : SrCan dep := ⟨p, W.M, κ, d.midMem, P, ok, D, m, hCutEqMin, h⟩
/-- 改写后证明子域的等式。 -/ private theorem depGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime
/-- 逐步推得 DepSubmodCond PPM.matrixAux_219。 -/ theorem depHne (hB : DepNeZeroDep) : DepSubmodCond PPM.matrixAux_219 := by
  intro ι _ _ dep n k V 𝒲 η _hne hDepPos_3 hok hη
  have hne' : Nonempty (InrD dep) := ⟨⟨(_hne.some, 0), (hDepPos_3 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair dep
  set kw : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with complexAux_8
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff dep) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := depGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, εpos⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) q.1 q.2
      ((hok q hq).1.mono fun a ha => pr a ha) ((hok q hq).2.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end Arithmetic.G
end
end

section -- P.M72762
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
namespace FixPairwiseIffGetElemTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 要求 x.y = 0 等条件。 -/ def DistH {A : Type} [Zero A] (x : DepTight dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.ElimInr2
section Fix
variable (s : UFRep) {A : Type} [Zero A]
/-- 化简后得到关于DistH的断言。 -/ theorem distCondIntegralEq (β : InrD dep) (α : ℝ) : DistH (UFRep.intE dep β α : DepTight dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [UFRep.intE])⟩
/-- 化简后得到关于UFRep.dep7的断言。 -/ theorem depSubmod_6 (β : InrD dep) : (UFRep.dep7 dep s β : sm6 (DepTight dep A)).ForAllA DistH :=
  ⟨distCondIntegralEq .., rfl, by simp [Pi.le_def], .inr (by simp)⟩
/-- 化简后得到关于DistH的断言。 -/ theorem distCondDep {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    DistH (UFRep.evRange dep s ω γ : DepTight dep A) := by
  exact ⟨rfl, by simp [UFRep.evRange, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩
/-- 改写后证明关于UFRep.M的断言。 -/ theorem depSubmod_5 (β₀ : InrD dep) : (UFRep.M dep s : sm6 (DepTight dep A)).ForAllA DistH := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold Arithmetic.G.UFRep.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (sm6.smIffAll ..).2 ⟨depSubmod_6 .., List.forall_mem_map.2 fun _ _ => depSubmod_6 ..⟩
/-- 化简后得到关于UFRep.psIdl的断言。 -/ theorem depSubmod_4 (β₀ : InrD dep) : (UFRep.psIdl dep s : sm6 (DepTight dep A)).ForAllA DistH :=
  ⟨depSubmod_5 s β₀, (sm6.forAllD ..).2 ⟨distCondDep s (l := InrD.submatId β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => distCondIntegralEq ..⟩⟩
end Fix
/-- 证明关于valSr.fin的断言。 -/
theorem valuationSubringFin_2 {R : UFTopUnif} {u v : ℕ → ℕ} (h : (valSr.fin u).LinearIndependentCond_2 R (.fin v)) : (valSr.fin v).LinearIndependentCond_2 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm
/-- 证明和式的等式。 -/ theorem sumEq_561 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sumEq_561 F l]; simp
section PairUpper
variable {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep)
/-- 证明W.eval的等式。 -/ theorem optionEquivLeftEqAeval {V : Type} (Y : V → ι → unifOnA) (x : sm6 (IhCases ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := sm6.evalId8 _ _ _
/-- 由定义直接得到下确界的等式。 -/ theorem evalEqDep {V : Type} (Y : V → ι → unifOnA) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (UFRep.M dep s (V := ι → unifOnA)).eval W.val ⊓
      W.val (UFRep.opTgt dep s (Y z) T θ) ⊔ (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val := rfl
/-- 用归纳法证明W.eval的比较关系。 -/ theorem evalLeDep_2 {V : Type} (Y : V → ι → unifOnA) (x : sm6 (IhCases ι V)) :
    W.eval s Y x ≤ (UFRep.M dep s (V := ι → unifOnA)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
/-- 逐步推得UFRep.M的比较关系。 -/ theorem depAux_96 (β : InrD dep) :
    (UFRep.M dep s (V := ι → unifOnA)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold Arithmetic.G.UFRep.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (sm6.smIffEval2 W.val).1
      (le_refl ((sm6.sm118 (UFRep.dep7 dep s β') (l.map (UFRep.dep7 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right
/-- 证明UFRep.M的比较关系。 -/ theorem depAux_85 (t : InrD dep → ℝ≥0) : (UFRep.M dep s (V := ι → unifOnA)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => depAux_96 W s β
/-- 改写后证明 x.eval W.val ∈ W.Tight z。 -/ theorem evalMemTight {z} (hz : NatAbsMin R τ z) {x : sm6 (DepTight dep (ι → unifOnA))} (hx : x.ForAllA DistH) :
    x.eval W.val ∈ W.Tight z := by
  refine sm6.ForAllA.evalBd2 _ (W.hTightMembership_2 z hz) (W.hTightMembership z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.valuationPrimesMembership ⟨z, σ, t, β⟩ hz hp
/-- 改写后证明 (UFRep.opTgt dep s z T θ).ElimInr2。 -/ theorem depAux_125 {z : ι → unifOnA} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (UFRep.opTgt dep s z T θ).ElimInr2 := .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1
/-- 改写后证明左端元素属于 W.Tight z。 -/ theorem depMemTight {z : ι → unifOnA} (hz : NatAbsMin R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (UFRep.opTgt dep s z T θ) ∈ W.Tight z := by
    have bind := W.valuationPrimesMembership (UFRep.opTgt dep s z T θ)
    have hy : (UFRep.opTgt dep s z T θ).y = z := rfl
    rw [hy] at bind
    exact bind hz (depAux_125 (z := z) s hl hd θ)
section toLexA
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g)
include hu hg
/-- 化简后得到 W.ixA u g S S' ≤ 0。 -/ theorem valueNonpos_22 {S S' : W.𝔏} (h : S ≤ S') : W.ixA u g S S' ≤ 0 := by
  simpa only [RLat.relEqZero h, mul_zero] using W.finBd2 u g S S' hu hg
/-- 用线性估计证明 W.ixA u g S₁ S' ≤ W.ixA u g S₂ S'。 -/ theorem addBoundValueNonposLe {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.ixA u g S₁ S' ≤ W.ixA u g S₂ S' := by
  linarith [W.addBd25 u g S₁ S₂ S' hu hg, valueNonpos_22 hu hg h]
/-- 用线性估计证明 W.ixA u g S S₂ ≤ W.ixA u g S S₁。 -/ theorem addBoundValueNonposLe_2 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.ixA u g S S₂ ≤ W.ixA u g S S₁ := by
  linarith [W.addBd25 u g S S₁ S₂ hu hg, valueNonpos_22 hu hg h]
end toLexA
/-- 用线性估计证明和非正。 -/ theorem evalNonpos {V : Type} (Y : V → ι → unifOnA) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : InrD dep)
    (h0 : NatAbsMin R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMin R τ (Y z))
    (e : Y z ϖ = coeffEqSupp u) : W.ixA u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valPos7.le
  have hϖ : 0 < dep ϖ := by omega
  have hMemSingletonSelfEq_3 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.ixA u (g * s.N) (W.val (UFRep.opTgt dep s (Y z) {ϖ} θ))
      (W.val (UFRep.opTgt dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if InrD.submatId β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((sgEval dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ hDepPos_3 hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (sgEval dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = sgEval dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [evalEqDep W s, evalEqDep W s, ho]
  have lamGt_4 : ∀ {w}, NatAbsMin R τ w → (UFRep.M dep s (V := ι → unifOnA)).eval W.val ∈ W.Tight w := fun hw => evalMemTight W hw (depSubmod_5 s β₀)
  have evalAtomAux : ∀ {w}, NatAbsMin R τ w → (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val ∈ W.Tight w := fun hw => evalMemTight W hw (depSubmod_4 s β₀)
  set M := (UFRep.M dep s (V := ι → unifOnA)).eval W.val
  set O := (UFRep.psIdl dep s (V := ι → unifOnA)).eval W.val
  set depAux_176 := W.val (UFRep.opTgt dep s (Y z) {ϖ} θ)
  set Y' := W.val (UFRep.opTgt dep s 0 {ϖ} (g + θ))
  have split := W.valLeAdd2 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ depAux_176)
    (W.hTightMembership _ hz _ (lamGt_4 hz) _ (depMemTight W s hz hMemSingletonSelfEq_3 hϖ θ)) O (evalAtomAux hz)
  have meet := W.valLeAdd u _ 0 (M ⊓ depAux_176) hu hG h0 M (lamGt_4 h0) Y' (depMemTight W s h0 hMemSingletonSelfEq_3 hϖ _)
  linarith [valueNonpos_22 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), valueNonpos_22 hu hG (inf_le_left : M ⊓ depAux_176 ≤ M),
    addBoundValueNonposLe_2 hu hG (M ⊓ depAux_176) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    addBoundValueNonposLe hu hG (inf_le_right : M ⊓ depAux_176 ≤ depAux_176) Y']
/-- 给出 W.ixA u (g * s.N) S K 的上界。 -/ theorem surjIffVal {V : Type} (Y : V → ι → unifOnA) (z o : V) {ϖ : ι} (hDepPos_3 : dep ϖ = 1) (β₀ : InrD dep)
    (h0 : NatAbsMin R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (valSr.fin u).SrLam R)
    (hd : 0 < (valSr.fin u).depth R) (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : NatAbsMin R τ (Y z))
    (e : Y z ϖ = coeffEqSupp u) {S P K : W.𝔏} (evalIff_6 : P ∈ W.Tight 0)
    (evalAtomAux : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (ConeCond : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) : W.ixA u (g * s.N) S K ≤
      (valSr.fin u).depth R * (g * s.N) * (RLat.rel S P + RLat.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.valPos7.le
  have con := evalNonpos W s Y z o hDepPos_3 β₀ h0 ho θ hu hd h2 hg hz e
  linarith [addBoundValueNonposLe_2 hu hG S ConeCond, W.valLeAdd u _ 0 S hu hG h0 P evalIff_6 _ evalAtomAux, W.finBd2 u _ S P hu hG,
    W.addBd25 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG, W.finBd2 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end PairUpper
end FixPairwiseIffGetElemTheory
/-- 逐点验证 DepSmallCond X。 -/ theorem depSmall (X : mat7) : DepSmallCond X := by
  intro R ι _ _ dep τ W s k V Y o small r hNeA hDepPos_3 hτ hadm hY0Aux finsuppSingle_53 hS hK hω hplAux hAevalEqPow
  have hDependsOnE : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  obtain ⟨l₀⟩ := hNeA
  have β₀ : InrD dep := ⟨(l₀, 0), hDependsOnE l₀⟩
  have h0 : NatAbsMin R τ 0 := by rw [← hY0Aux]; exact hadm o
  have hN := s.valPos7
  have hEvalEqBy : ∀ a : IhCases ι V, a.SrLam k → a.saA small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok hinAux
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
      exact W.hTightMembership_2 0 h0 _ (W.hTightMembership 0 h0 _ (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmod_5 s β₀)) _
        (W.valuationPrimesMembership_2 (UFRep.opTgt dep s (Y v) T θ) (finsuppSingle_53 v hinAux) (FixPairwiseIffGetElemTheory.depAux_125 s hl (hDependsOnE l) θ))) _
        (FixPairwiseIffGetElemTheory.evalMemTight W h0 (FixPairwiseIffGetElemTheory.depSubmod_4 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hAlgNeZero : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact FixPairwiseIffGetElemTheory.evalMemTight W h0 (x := UFRep.S dep s (ptA Y (.c ω γ)))
        ⟨⟨FixPairwiseIffGetElemTheory.depSubmod_5 s β₀, FixPairwiseIffGetElemTheory.distCondDep s hAlgNeZero (hDependsOnE l) γ⟩, FixPairwiseIffGetElemTheory.depSubmod_4 s β₀⟩
  have rangeEq_4 : ∀ x : sm6 (IhCases ι V), x.ForAllA (fun a => a.SrLam k ∧ a.saA small) → W.eval s Y x ∈ W.Tight 0 := fun x hx => by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y x]
      exact sm6.ForAllA.evalBd2 _ (W.hTightMembership_2 0 h0) (W.hTightMembership 0 h0) (hx.mono fun a ha => hEvalEqBy a ha.1 ha.2)
  obtain ⟨hKc, hKLeL⟩ := (sm6.forAllD _ _ _).1 hK
  obtain ⟨-, ⟨hTight, hPiTensor⟩, hValueNonneg_24, -⟩ := hKc.1
  have hSubringEqDistinct : r.ω ≠ 0 := fun e => by rw [e] at hPiTensor; norm_num at hPiTensor
  obtain ⟨⟨locAux_64, hLogBound_42⟩, -, -⟩ := hS
  have hz := hadm r.z
  have mvPowerSeries_4 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [FixPairwiseIffGetElemTheory.evalEqDep W s]
    exact W.hTightMembership_2 _ hz _ (W.hTightMembership _ hz _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmod_5 s β₀)) _
      (FixPairwiseIffGetElemTheory.depMemTight W s hz hLogBound_42 (hDependsOnE locAux_64) _)) _ (FixPairwiseIffGetElemTheory.evalMemTight W hz (FixPairwiseIffGetElemTheory.depSubmod_4 s β₀))
  have hsup := (sm6.smIffEval (fun a => W.eval s Y (.atom a)) (x₀ := sm6.atom (IhCases.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
    exact hsup.1
  have hEvalBound_2 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (InrD.submatId β), r.γ * s.N⟩ ≤ W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _) (FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disjointSpan : Pairwise fun f f' : Fin r.pl.length =>
      (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).LinearIndependentCond_2 R (.fin (toNatAux_3 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hAevalEqPow i j i.2 j.2 h
    · exact FixPairwiseIffGetElemTheory.valuationSubringFin_2 (List.pairwise_iff_getElem.1 hAevalEqPow j i j.2 i.2 h)
  have L := W.finLeSum (κ := Fin r.pl.length) (fun f => toNatAux_3 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(hplAux _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (hplAux _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disjointSpan hz hω hSubringEqDistinct (mul_nonneg hValueNonneg_24 hN.le) mvPowerSeries_4 (rangeEq_4 _ hK)
    ((FixPairwiseIffGetElemTheory.evalLeDep_2 W s Y _).trans (FixPairwiseIffGetElemTheory.depAux_85 W s _)) hEvalBound_2
  have maximalEqLog : ∀ f : Fin r.pl.length, W.ixA (toNatAux_3 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) * (RLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨hd1Aux, hg, hpos, hok, hTendstoEq_8, h2⟩ := hplAux _ mem
    have hMulEq_11 := hKLeL _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = coeffEqSupp (toNatAux_3 Y r.z r.pl[f].ϖ) := funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have ConeCond : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y r.pl[f].P, FixPairwiseIffGetElemTheory.optionEquivLeftEqAeval W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact FixPairwiseIffGetElemTheory.surjIffVal W s Y r.z o hd1Aux β₀ h0 hY0Aux r.θ hok hTendstoEq_8 h2 hg hz e (rangeEq_4 _ hMulEq_11.1) (rangeEq_4 _ hMulEq_11.2) ConeCond
  have L2 := L.trans (Finset.sum_le_sum fun f _ => maximalEqLog f)
  have e1 : ∑ f : Fin r.pl.length, (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumEq_561 (fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (valSr.fin (toNatAux_3 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) * (RLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) = (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) + RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← FixPairwiseIffGetElemTheory.sumEq_561 (fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g * (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith
end Arithmetic.G
end
end

section -- P.M04007
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (CardSubMemH smZMod57 smZMod56 fractionSr fIff degNeEval morGt srA eval3 evalEqZero3 BindD MatZeroLocus msMorGt)
namespace AtomsInter
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}
variable [Fintype B]
end Finite
section SubgroupCoreConditionCondition
variable {B : Type} [Fintype B] [DecidableEq B] (β : B) (ω : srA B)
/-- 化简后得到 degNeEval 0 1 ω = ∑ β, (ω β).2。 -/ theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreConditionCondition
section Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 证明 (InrD dep) 的非空性。 -/ theorem depAux_104 (hι : Nonempty ι) (hDepPos_3 : ∀ l, 0 < dep l) : Nonempty (InrD dep) :=
  ⟨⟨(hι.some, 0), hDepPos_3 hι.some⟩⟩
end Blocks
section Atoms
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
variable {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) (σ : ℝ)
variable {σ} {s : UFRep} {P : BindD} (hB : Nonempty (InrD dep)) (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hB hA hN hΔ
end Atoms
section Mirror
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {n : ℕ}
variable (p dep) {V : Type} (N : ℝ)
/-- 证明左端表达式等于 submodSubfield_11 p dep N y a。 -/ theorem depEq_87 (hDepPos_3 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (a : IhCases ι V) :
    submodSubfield_11 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) a = submodSubfield_11 p dep N y a := by
  cases a with
  | t z T θ =>
    exact congrArg (PPM.WCP.natEqPoly p dep _ N)
      (PPM.WCP.depE11 fun l _ =>
        PPM.WCP.wittVecE5 (zModZMOD (hDepPos_3 l) _))
  | c ω γ => rfl
/-- 逐点验证左端表达式等于 comapA p dep N y x x'。 -/ theorem depEq_100 (hDepPos_3 : ∀ l, dep l ≤ n) (y : V → ι → ℤ) (x x' : sm6 (IhCases ι V)) :
    comapA p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) x x' = comapA p dep N y x x' := by
  have e : submodSubfield_11 p dep N (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) = submodSubfield_11 p dep N y := funext (depEq_87 p dep N hDepPos_3 y)
  rw [comapA, comapA, e]
end Mirror
end AtomsInter
end Arithmetic.G
end
end

section -- P.M25011
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
namespace AllMapTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 选取 β 使 InrD.submatId β = l。 -/ theorem rangeE {l : ι} (hl : 0 < dep l) : ∃ β : InrD dep, InrD.submatId β = l := ⟨⟨(l, 0), hl⟩, rfl⟩
/-- 化简后得到(Pi.single β 1 : InrD dep → ℝ≥0) 非零。 -/ theorem valueNeZero_336 (β : InrD dep) : (Pi.single β 1 : InrD dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this
/-- 改写后证明β的不等关系。 -/ theorem depNeZero (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : InrD dep => ω (InrD.submatId β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := rangeE (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this
/-- 改写后证明Finset.univ的不等关系。 -/ theorem univDistinct_3 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (InrD dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := rangeE (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (InrD dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this
/-- 逐点验证 NatAbsMin R τ 0。 -/ theorem depthAux_9 {R : UFTopUnif} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : NatAbsMin R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → unifOnA) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.logLeRk2 (fun _ => (0 : ℝ)) = 0 := by
    simp only [UFTopUnif.logLeRk2, UFTopUnif.mvPIffHyperfilter, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l
section All
variable (s : UFRep) {R : UFTopUnif} {τ : ι → ℝ≥0}
/-- 证明UFRep.M的等式。 -/ theorem depAux_64 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) :
    (UFRep.M dep s (V := ι → unifOnA)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  have hNeA := univDistinct_3 (dep := dep) hd
  unfold UFRep.M
  split
  · rename_i h
    exact absurd h hNeA
  · rename_i β l h
    refine (sm6.smIffAll _ _ _).2 ⟨⟨⟨h0, Or.inl (valueNeZero_336 _)⟩, h0, Or.inr (valueNeZero_336 _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (valueNeZero_336 β')⟩, h0, Or.inr (valueNeZero_336 β')⟩
/-- 证明UFRep.psIdl的等式。 -/ theorem depAux_57 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) :
    (UFRep.psIdl dep s (V := ι → unifOnA)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨depAux_64 s hd h0, (sm6.forAllD _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact depNeZero (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (valueNeZero_336 β)⟩
/-- 化简后得到UFRep.S的等式。 -/ theorem depGt_7 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) {V : Type} {Y : V → ι → unifOnA}
    (hY : ∀ v, NatAbsMin R τ (Y v)) {k : ℕ} {a : IhCases ι V} (ha : a.SrLam k) : (UFRep.S dep s (ptA Y a)).ForAllA fun a => NatAbsMin R τ a.y ∧ a.ElimInr2 := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depAux_64 s hd h0, hY z, Or.inl ?_⟩, depAux_57 s hd h0⟩
    exact depNeZero (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨depAux_64 s hd h0, h0, Or.inr ?_⟩, depAux_57 s hd h0⟩
    exact depNeZero (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'
end All
section Map
variable (s : UFRep) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf
/-- 化简后得到UFRep.M的等式。 -/ theorem depAux_66 : (UFRep.M dep s (V := V)).map (DepTight.map f) = UFRep.M dep s := by
  unfold UFRep.M
  generalize (Finset.univ : Finset (InrD dep)).toList = L
  cases L with
  | nil => simp only [sm6.map, sm6.atomE2, DepTight.map, hf]
  | cons β l =>
    simp only [sm6.map, sm6.submodEq_52, List.map_map, Function.comp_def, sm6.accCardE2, sm6.atomE2, DepTight.map, UFRep.dep7, UFRep.intE, hf]
    rfl
/-- 化简后得到UFRep.psIdl的等式。 -/ theorem depAux_71 : (UFRep.psIdl dep s (V := V)).map (DepTight.map f) = UFRep.psIdl dep s := by
  have hM := depAux_66 (dep := dep) s f hf
  simp only [sm6.map] at hM
  simp only [UFRep.psIdl, sm6.map, sm6.accCardE2, hM]
  simp only [sm6.smId34, List.map_map, Function.comp_def, sm6.atomE2, DepTight.map, UFRep.intE, UFRep.evRange, hf]
/-- 求出 (UFRep.S dep s b).map (DepTight.map f) 的等价表达式。 -/
theorem depEq_55 (b : IhCases ι V) : (UFRep.S dep s b).map (DepTight.map f) = UFRep.S dep s (ptA f b) := by
  have hM := depAux_66 (dep := dep) s f hf
  have hO := depAux_71 (dep := dep) s f hf
  simp only [sm6.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [UFRep.S, ptA, sm6.map, sm6.accCard3, sm6.accCardE2, hM, hO]
    rfl
  | c ω γ =>
    simp only [UFRep.S, ptA, sm6.map, sm6.accCard3, sm6.accCardE2, hM, hO]
    simp only [sm6.atomE2, DepTight.map, UFRep.evRange, hf]
end Map
/-- 逐点验证x.accCard的等式。 -/ theorem depEq_84 (s : UFRep) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : sm6 (IhCases ι U)) : (x.accCard fun a => UFRep.S dep s (ptA Y a)).map (DepTight.map f) =
      x.accCard fun a => UFRep.S dep s (ptA (fun v => f (Y v)) a) := by
  rw [sm6.map, sm6.accCardE]
  refine congrArg (sm6.accCard · x) (funext fun a => ?_)
  have e : ptA (fun v => f (Y v)) a = ptA f (ptA Y a) := by cases a <;> rfl
  rw [e, ← depEq_55 s f hf]
  rfl
/-- 逐点验证residueFieldValSubring的等式。 -/ theorem isLocalRingIffVal_3 (i m : ℕ) : residueFieldValSubring i m (0 : ι → unifOnA) = 0 := by
  funext l
  simp [residueFieldValSubring]
/-- 以 δ 为上界。 -/ theorem relBound_88 {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : NatAbsMin R τ 0) {V : Type} {Y : V → ι → unifOnA} (hY : ∀ v, NatAbsMin R τ (Y v)) {k : ℕ}
    {q : sm6 (IhCases ι V) × sm6 (IhCases ι V)} (hq : q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ p in R.filterPrimes, |RLat.rel (W.eval s Y q.1) (W.eval s Y q.2) - RLat.rel (sub4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (sub4 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have hred := W.red (q.1.accCard fun a => UFRep.S dep s (ptA Y a)) (q.2.accCard fun a => UFRep.S dep s (ptA Y a))
    (hq.1.accCard fun _ ha => depGt_7 s hd h0 hY ha) (hq.2.accCard fun _ ha => depGt_7 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 hred δ hδ] with p hp
  rw [depEq_84 s _ (isLocalRingIffVal_3 _ _), depEq_84 s _ (isLocalRingIffVal_3 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le
end AllMapTheory
open AllMapTheory in
/-- 逐步推得 ArithCond_145 X。 -/ theorem depHalfPos (X : mat7) : ArithCond_145 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η hNeA hDepPos_3 hτ hY default2 hη
  have hd : ∀ l, 0 < dep l := fun l => (hDepPos_3 l).1
  have h0 : NatAbsMin R τ 0 := depthAux_9 hτ
  obtain ⟨s, v₀, σ₀, hv₀, hDepHalfPos⟩ := hD dep R.n k 𝒲 (η / 2) hNeA hDepPos_3 default2 (half_pos hη)
  refine ⟨s, ?_⟩
  have hred := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    relBound_88 W s hd h0 hY (default2 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [hred, W.ex, W.facBd.eventually_ge_atTop σ₀, W.small 1] with p hp hex hbig finsuppSingle_53
  obtain ⟨hℓ, aevalAux_80⟩ := hDepHalfPos p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 hbig
    (by simpa using finsuppSingle_53)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (aevalAux_80 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
end Arithmetic.G
end
end

section -- P.M27366
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
/-- 用反证法证明条件 ComputableMonotoneCond。 -/ theorem keyVal_3 (h : ∀ T : FinRules, T.ArBd → ValCond_31 T) : ComputableMonotoneCond := by
  intro T hT
  by_contra hNeA
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ), ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ intHt M ≤ T.k * J ∧ ¬ PrimeValCond T J y M := by
    intro i
    have hi : ¬ T.ValConj i i := fun hh => hNeA ⟨i, i, hh⟩
    simp only [FinRules.ValConj, not_forall, exists_prop] at hi
    obtain ⟨J, hJA, y, hy, M, hM, hlpAux, hc⟩ := hi
    exact ⟨J, y, M, hJA, hy, hM, hlpAux, hc⟩
  choose J y M hJA using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(hJA i).1, (hJA i).2.1, (hJA i).2.2.1, (hJA i).2.2.2.1⟩
  exact (hJA i).2.2.2.2 hi
/-- 由 keyVal_3 推出 ComputableMonotoneCond。 -/
theorem keyVal_2 (hD : DepSubmodCond PPM.matrixAux_219) (hL : DepMatrixCond_7 PPM.matrixAux_219) (hA : ArithCond_145 PPM.matrixAux_219)
    (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond := keyVal_3 (hB hL (hA hD) hR)
/-- 由 keyVal_2 推出 ComputableMonotoneCond。 -/ theorem keyVal (hP : ∀ R : UFTopUnif, 0 < R.n → Nonempty (PPM.FSF PPM.matrixAux_219 R))
    (hD : DepSubmodCond PPM.matrixAux_219) (hW : ArithCond_154 PPM.matrixAux_219) (hA : ArithCond_145 PPM.matrixAux_219)
    (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond := keyVal_2 hD (hW hP) hA hR hB
end Arithmetic.G
end
end

section -- P.M23734
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.B
open APF APF.Ultralimits Arithmetic.G
open APF.PPM (sm6 mat7 UFRep)
/-- 给出 |(l.map F).sum - (l.map G).sum| 的上界。 -/ theorem sumNil {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum = (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring
/-- 改写后证明 |(l.map F).sum| ≤ l.length * e。 -/ theorem sumSumNil {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sumNil l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this
/-- 求出 (l.map fun f => F f / c).sum 的等价表达式。 -/ theorem sumEq_516 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
/-- 逐步推得 |x * y| ≤ X * Y。 -/ theorem mulBoundAux_496 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
/-- 证明 |x * y * z| ≤ X * Y * Z。 -/ theorem mulBoundAux_341 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  mulBoundAux_496 (mulBoundAux_496 hx hy) hz
/-- 改写后证明 |D - L / ℓ| ≤ δ。 -/ theorem subBound_55 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h
/-- 给出 A * (SubgroupZModCond / ℓ) 的上界。 -/
theorem mulLeSum_7 {α : Type} (l : List α) (c SubMembershipMemPtsCond LT : α → ℝ) (A SubgroupZModCond ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * SubgroupZModCond ≤ (l.map fun f => c f * (SubMembershipMemPtsCond f + LT f)).sum) :
    A * (SubgroupZModCond / ℓ) ≤ (l.map fun f => c f * (SubMembershipMemPtsCond f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (SubMembershipMemPtsCond f / ℓ + LT f / ℓ)) = l.map fun f => c f * (SubMembershipMemPtsCond f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sumEq_516, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le
/-- 用归纳法证明 F a ≤ (l.map F).sum。 -/ theorem sumBound_207 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega
/-- 逐步推得和的比较关系。 -/
theorem sumBound_76 {α : Type} (l : List α) (a a' g mvPolyGt_4 sqrtAux_3 MvPolyDerivationCarrier DualCarrier : α → ℝ) (γ algebraMapRatFunc algebraicClosureAux_4 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |MvPolyDerivationCarrier f - mvPolyGt_4 f| ≤ η) (hT : ∀ f ∈ l, |DualCarrier f - sqrtAux_3 f| ≤ η)
    (hP1 : ∀ f ∈ l, |MvPolyDerivationCarrier f| ≤ 1) (cofNorm : ∀ f ∈ l, |DualCarrier f| ≤ 1) (hK1 : |algebraicClosureAux_4| ≤ 1) (hK : |algebraicClosureAux_4 - algebraMapRatFunc| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc ≤ (l.map fun f => a f * g f * (mvPolyGt_4 f + sqrtAux_3 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureAux_4 ≤ (l.map fun f => a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η + (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) := sumNil l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) := sumSumNil l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have e4 := sumNil l (fun f => a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f)) (fun f => a f * g f * (mvPolyGt_4 f + sqrtAux_3 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have eeImpl : a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f) - a f * g f * (mvPolyGt_4 f + sqrtAux_3 f) =
          (a' f - a f) * g f * (MvPolyDerivationCarrier f + DualCarrier f) + a f * g f * ((MvPolyDerivationCarrier f - mvPolyGt_4 f) + (DualCarrier f - sqrtAux_3 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have ha2Aux : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |MvPolyDerivationCarrier f + DualCarrier f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, cofNorm f hf])
      have hd : |(MvPolyDerivationCarrier f - mvPolyGt_4 f) + (DualCarrier f - sqrtAux_3 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [eeImpl]
      exact (abs_add_le _ _).trans (add_le_add (mulBoundAux_341 (ha' f hf) hg' hs) (mulBoundAux_341 ha2Aux hg' hd))
  have inlEq_61 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureAux_4| ≤ l.length * (ε * k) * 1 := mulBoundAux_496 e1 hK1
  have hSumEqBy_4 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have inlEqInr_2 := mulBoundAux_496 hSumEqBy_4 hK
  have hSumEq_46 : ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureAux_4 - ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureAux_4 +
        ((l.map fun f => a f * g f).sum - γ) * (algebraicClosureAux_4 - algebraMapRatFunc) := by ring
  rw [abs_le] at inlEq_61 inlEqInr_2 e4
  nlinarith [inlEq_61.1, inlEq_61.2, inlEqInr_2.1, inlEqInr_2.2, e4.1, e4.2]
/-- 用hyperfilter定义 hyperfilterCofiniteEqAtTop。 -/ def hyperfilterCofiniteEqAtTop (J : ℕ → ℝ) (hJA : Tendsto J atTop atTop) (n : ℕ) : UFTopUnif :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, hJA, n⟩
/-- 以 fun v l i => y i v l 定义此量。 -/ def uniformOnAux_2 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → unifOnA := fun v l i => y i v l
/-- 逐步推得极限的比较关系。 -/ theorem tendstoBound_28 {R : UFTopUnif} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) ∧ b ≤ R.logLeRk2 z ∧ R.logLeRk2 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (UFTopUnif.tendstoFilter (R := R)).eventually_gt_atTop 0] with i hi hJA
    exact ⟨(le_div_iff₀ hJA).2 hi.1, (div_le_iff₀ hJA).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
    UFTopUnif.tendstoFilter_2 (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩
/-- 逐步推得 R.logLeRk2 z = 0。 -/ theorem valueEqZero_1116 {R : UFTopUnif} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (hJA : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.logLeRk2 z = 0 := by
  unfold UFTopUnif.logLeRk2
  refine UFTopUnif.limsupReal ?_
  have extAux : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [extAux] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (hJA i))
  · filter_upwards [extAux] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (hJA i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]
/-- 改写后证明 |(x : ℝ)| ≤ Real.exp (intHt x)。 -/ theorem expBound_31 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (intHt x) := by
  rw [intHt, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _
/-- 逐步推得 R.FilterExp2 u。 -/ theorem eventuallyOfForall_3 {R : UFTopUnif} (u : unifOnA) (C : ℝ) (h : ∀ i, intHt (u i) ≤ C * R.J i) : R.FilterExp2 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (expBound_31 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩
/-- 用线性估计证明 Real.log ((x.toNat : ℕ) : ℝ) = intHt x。 -/ theorem logEq_231 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = intHt x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h1Impl : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h1Impl
  rw [h1, intHt, abs_of_pos (by linarith), max_eq_right h2]
/-- 用线性估计证明 |comapA p dep N y x x'| ≤ 1。 -/ theorem comapLeOne {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : sm6 (IhCases ι V)) : |comapA p dep N y x x'| ≤ 1 := by
  unfold comapA
  generalize x.eval (submodSubfield_11 p dep N y) = A
  generalize x'.eval (submodSubfield_11 p dep N y) = B
  have h1 : Module.finrank (ResGeo.PFC p) B ≤ Module.finrank (ResGeo.PFC p) ↥(A ⊔ B) := Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h1Impl := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (ResGeo.PFC p) B)
  rw [abs_le, PPM.relativeFinrank]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)
/-- 在给定条件下推出 P a x。 -/ theorem nilEventuallyMem {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]
/-- 用归纳法证明 l.Pairwise (fun x x' => ∀ b, P b x x')。 -/ theorem pairwiseGt {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx, ih fun b => (List.pairwise_cons.1 (h b)).2⟩
/-- 给出 mvPLeCard 的逐点定义。 -/ def mvPLeCard (T : FinRules) : List (sm6 (IhCases T.ι T.V) × sm6 (IhCases T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]
/-- 证明 (r.S, r.K T.o) ∈ mvPLeCard T。 -/ theorem memFlatMapMemConsSelfMem {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ mvPLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
/-- 证明 (r.S, f.P) ∈ mvPLeCard T。 -/
theorem memFlatMapMemConsOfMemMem {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) : (r.S, f.P) ∈ mvPLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
/-- 证明左端元素属于 mvPLeCard T。 -/ theorem submodMembership_156 {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, sm6.atom (IhCases.t r.z {f.ϖ} r.θ)) ∈ mvPLeCard T := List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
/-- 证明和的比较关系。 -/ theorem forAllDataLeAdd {T : FinRules} (hT : T.ArBd) {r : SmRules T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.ForAllA (IhCases.SrLam T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (sm6.forAllD _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩
/-- 改写后证明 q.1.ForAllA (IhCases.SrLam T.k) 等条件。 -/ theorem forAllData_5 {T : FinRules} (hT : T.ArBd) :
    ∀ q ∈ mvPLeCard T, q.1.ForAllA (IhCases.SrLam T.k) ∧ q.2.ForAllA (IhCases.SrLam T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((forAllDataLeAdd hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩
section MvPolyAevalCond
variable {T : FinRules} (hT : T.ArBd) {J : ℕ → ℝ} (hJA : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ} (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV
/-- 逐步推得 intHt (y i v l) ≤ 2 * J i。 -/ theorem mulBoundAux_123 (i : ℕ) (v : T.V) (l : T.ι) : intHt (y i v l) ≤ 2 * J i := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hJ0Aux : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) hJ0Aux)
/-- 用线性估计证明关于NatAbsMin的断言。 -/ theorem cardOneDivPos_2 (v : T.V) : NatAbsMin (hyperfilterCofiniteEqAtTop J hJA T.n) T.τ (uniformOnAux_2 y v) := by
  intro l
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  refine ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundAux_123 hT hV i v l, ?_⟩
  have := (tendstoBound_28 (R := hyperfilterCofiniteEqAtTop J hJA T.n) (z := fun i => intHt (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _), (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)
/-- 证明关于G.LogMaxCond的断言。 -/
theorem mulBoundLogNonneg (v : T.V) (hvAux : v ∈ T.small) : G.LogMaxCond (hyperfilterCofiniteEqAtTop J hJA T.n) (uniformOnAux_2 y v) := fun l =>
  ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundAux_123 hT hV i v l,
    valueEqZero_1116 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v hvAux l) fun i => (hV i).1⟩
/-- 逐点验证 uniformOnAux_2 y T.o = 0。 -/ theorem uniformOnEqZero : uniformOnAux_2 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl
/-- 分情况证明 r.ω l = T.τ l ∨ r.ω l = 0 等条件。 -/ theorem inlInrEq_5 {r : SmRules T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ uniformOnAux_2 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1, funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩
/-- 证明 y i r.z f.ϖ 为正。 -/ theorem valuePos_249 {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ := (((hV i).2.mvPIffVal r hr).1 f hf).1
/-- 逐点验证极限的比较关系。 -/ theorem tendstoLeValSubring {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => intHt (y i r.z f.ϖ) / J i) ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ)
        (𝓝 ((valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n))) ∧
      1 / (T.k : ℝ) ≤ (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) ∧
      (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) = (hyperfilterCofiniteEqAtTop J hJA T.n).logLeRk2 fun i => intHt (y i r.z f.ϖ) := by
    unfold valSr.depth
    congr 1
    funext i
    exact logEq_231 (valuePos_249 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (hyperfilterCofiniteEqAtTop J hJA T.n).J i ≤ intHt (y i r.z f.ϖ) ∧
      intHt (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (hyperfilterCofiniteEqAtTop J hJA T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.mvPIffVal r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendstoBound_28 (Eventually.of_forall hb) (one_div_pos.2 hk0Aux).le
/-- 用反证法证明关于valSr.fin的断言。 -/ theorem valuationSubringFin {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).SrLam (hyperfilterCofiniteEqAtTop J hJA T.n) := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (hyperfilterCofiniteEqAtTop J hJA T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := valuePos_249 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.mvPIffVal r hr).1 f hf
    by_contra hlt
    have h1Impl : y i r.z f.ϖ = 1 := by omega
    rw [h1Impl] at h1
    have e1 : intHt 1 = 0 := by simp [intHt]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) hk0Aux
    linarith
  · refine eventuallyOfForall_3 _ 2 fun i => ?_
    show intHt (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le]
    exact mulBoundAux_123 hT hV i _ _
/-- 改写后证明r.pl.Pairwise的等式。 -/ theorem pairwiseGtValSubring {r : SmRules T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).LinearIndependentCond_2 (hyperfilterCofiniteEqAtTop J hJA T.n) (.fin (toNatAux_3 (uniformOnAux_2 y) r.z f'.ϖ))) := by
  have hAevalEqPow := pairwiseGt (fun i => ((hV i).2.mvPIffVal r hr).2)
  refine hAevalEqPow.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ), Nat.Coprime (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ i) (toNatAux_3 (uniformOnAux_2 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le, Int.toNat_of_nonneg (valuePos_249 hT hV hr hf' i).le]
  exact h i
end MvPolyAevalCond
set_option maxHeartbeats 500000 in
/-- 清除分母后证明商的比较关系。 -/ theorem sumLeAtom {T : FinRules} (hT : T.ArBd) {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CRL 𝔏]
    (ev : sm6 (IhCases T.ι T.V) → 𝔏) (D : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : MatAct T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ mvPLeCard T, |RLat.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (hrule : ((r.pl.map fun f => a f * f.g).sum - r.γ) * RLat.rel (ev r.S) (ev (r.K T.o)) ≤ (r.pl.map fun f => a f * f.g *
        (RLat.rel (ev r.S) (ev f.P) + RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (hAddEq_8 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  have hδ : 0 < δ := by rw [hAddEq_8]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast sumBound_207 T.rules (fun r => r.pl.length) r hr
  have hKpAux := forAllDataLeAdd hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ x y, (x, y) ∈ mvPLeCard T → |D x y - RLat.rel (ev x) (ev y) / ℓ| ≤ δ := by
    intro x y hxy
    have h := hp (x, y) hxy
    dsimp only at h
    exact subBound_55 hℓ h
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := sumBound_76 r.pl a a' (fun f => f.g) (fun f => RLat.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith only [((hKpAux.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨hk1Aux.le.trans (ha f hf).1, by linarith only [(ha f hf).2, hτ2 f.ϖ, hk1Aux]⟩)
    hd (fun f hf => ap _ _ (memFlatMapMemConsOfMemMem hr hf)) (fun f hf => ap _ _ (submodMembership_156 hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ _ (memFlatMapMemConsSelfMem hr)) hKpAux.1 hδ.le hδ.le
    (mulLeSum_7 r.pl (fun f => a f * f.g)
      (fun f => RLat.rel (ev r.S) (ev f.P))
      (fun f => RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))
      ((r.pl.map fun f => a f * f.g).sum - r.γ) (RLat.rel (ev r.S) (ev (r.K T.o))) ℓ hℓ hrule)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [hAddEq_8]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hlen, Nat.cast_nonneg (α := ℝ) r.pl.length]) hk0Aux.le) hδ.le
/-- 逐步推得 ValCondCond_2 X。 -/ theorem cardOneDivPos (X : mat7) : ValCondCond_2 X := by
  intro hL hA hR T hT J y M hV
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have hJA : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast (lt_of_lt_of_le (by positivity) (hT.tau l).1 : (0:ℝ) < (T.τ l : ℝ)), by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, hAddEq_8⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hAddEq_8]; positivity
  obtain ⟨s, hs⟩ := hA (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ W T.k (uniformOnAux_2 y) (mvPLeCard T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (cardOneDivPos_2 hT hJA hV') (forAllData_5 hT) hδ
  have hrlImpl := fun r (hr : r ∈ T.rules) => hR (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ W s T.k (uniformOnAux_2 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (cardOneDivPos_2 hT hJA hV') (uniformOnEqZero hT hV') (mulBoundLogNonneg hT hJA hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (inlInrEq_5 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, valuePos_249 hT hV' hr hf,
      valuationSubringFin hT hJA hV' hr hf, lt_of_lt_of_le hk1Aux (tendstoLeValSubring hT hJA hV' hr hf).2.1,
      by linarith [(tendstoLeValSubring hT hJA hV' hr hf).2.2]⟩) (pairwiseGtValSubring hT hJA hV' hr)
  have hU : ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ := by
    refine nilEventuallyMem T.rules (P := fun r i => ∀ f ∈ r.pl,
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ) fun r hr => ?_
    refine nilEventuallyMem r.pl (P := fun f i =>
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (tendstoLeValSubring hT hJA hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have hDerivativeEqEvalEval := (hyperfilterCofiniteEqAtTop J hJA T.n).tendstoFilterPrimes.eventually hU
  have hnd := (hyperfilterCofiniteEqAtTop J hJA T.n).filterPrimes_2 M (eventuallyOfForall_3 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have hbig := (W.facBd.const_mul_atTop s.valPos7).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, hInjectiveDistinct_2, hsmImpl, hbg⟩ := (hs.and (hDerivativeEqEvalEval.and (hnd.and ((W.small s.N).and hbig)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans hsmImpl)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, hInjectiveDistinct_2, ?_, by linarith, hsmImpl, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact sumLeAtom hT hr (W.eval s (uniformOnAux_2 y)) (comapA (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => comapLeOne _ _ _ _ _ _)
    (fun f => (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)) (fun f => intHt (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (hrlImpl r hr) (fun f hf => hd r hr f hf) (fun f hf => (tendstoLeValSubring hT hJA hV' hr hf).2) hAddEq_8 hm
end Arithmetic.B
end
end

section -- P.M67647
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 化简后得到代入值的等式。 -/ theorem grpOverEqAeval_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (LtA r) ℤ) : grpOver p (arithmeticAux_2 r m) K (map (Int.castRingHom K) f) =
      ((aeval (aevalId p (arithmeticAux_2 r m) K) f).coeff 0) ^ p ^ m := by
  haveI : CharP (psIdl K (arithmeticAux_2 r m)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (psIdl K (arithmeticAux_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticAux_2 r m) K).toRingHom.comp (map (Int.castRingHom K)) = (iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (arithmeticAux_2 r m) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (arithmeticAux_2 r m) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (psIdl K (arithmeticAux_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (arithmeticAux_2 r m) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver, arithmeticAux_2, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this
/-- 以 ⟨(j, 0), Nat.succ_pos m⟩ 定义此量。 -/ def subAux_38 (m : ℕ) (j : Fin 7) : inrE (fun _ : Fin 7 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
/-- 清除分母后证明乘方的等式。 -/ theorem finsuppEqOne_5 (p : ℕ) [Fact p.Prime] (m : ℕ) (j : Fin 7) :
    idlEqP p (1 : Fin 7 → ℝ) (Finsupp.single (subAux_38 m j) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, subAux_38, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
/-- 改写后证明条件 PrimeCharPCond_15。 -/ theorem haveICharP : PrimeCharPCond_15 := by
  intro p _ r m k j hk
  haveI : CharP (APF.ResGeo.PFC p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (APF.ResGeo.PFC p)).injective p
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
