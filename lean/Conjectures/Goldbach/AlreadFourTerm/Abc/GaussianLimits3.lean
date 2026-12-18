import Conjectures.Goldbach.AlreadFourTerm.Abc.RankComparison
import Conjectures.Goldbach.AlreadFourTerm.Abc.DistributionLimits
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M01207 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open OptionMap
theorem exactsLeRflLe_2 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : subMemL (elim7 o t) l ≤ subMemL (elim7 o t') l := by
  rw [subMem16, subMem16]
  split_ifs
  exacts [h, le_rfl]
namespace LimitGeometry
open UFTopUnif
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] {o : Fin R.n}
theorem mulEq_332 {X z} (h : R.MesUnif X z) (s t : ℝ≥0) : W.elimAux_26 o (s * t) X = s • W.elimAux_26 o t X := by
  rw [elimAux_26, elimAux_26, ← W.combEqFamEq (FamA.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [elim7]
theorem powEq_73 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.elimAux_26 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricCone.powEqRk, elimAux_26, W.matrixEqMin (FamA.famAux_2 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, elimEqMul, min_self]
  ring
theorem mulBoundAux_40 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.elimAux_26 o t X) ≤ t * √W.z2A := by
  have hκ := W.hValuePos_7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.powEq_73 h, mul_pow, Real.sq_sqrt (by unfold z2A; positivity), z2A]
  gcongr
theorem rangeMembership_4 {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) : W.elimAux_26 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.iteEqRightIteEqLeftGt h α (elim7 o t)⟩
theorem sumEqZeroGt [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = elim7 o t j) :
    W.K Z a = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (Z α)) (W.K Z (fun p => if p.1 = α then 0 else a p))) ∧
      matA (W.elimAux_26 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then elim7 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [elimAux_26, ← W.iteEqRightIteEqLeftGt h α (elim7 o t), ← W.addEq_24 h, ← split, W.matrixEqMin h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]
private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux (infA o) r)) (W.elimAux_26 o r X) ≤ (o : ℕ) * √W.z2A := by
  have hF := FamA.famAux_2 h
  have hζ : W.elimAux_26 o r X = W.K ![X, Y] fun p => elim7 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (elim7 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [elim7]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2A; positivity)]
  simp only [ofDiscreteAux, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => elimLePow o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, z2A]
  ring
theorem distLeMul_68 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.z2A := by
  obtain ⟨h', e⟩ := finInfEq (leLtOrGe o) hWeightedHomogComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 (o := o) h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux (infA o) r)))]
theorem distLeMul_23 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.z2A := by
  have small : R.BelowA ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 hb _ ?_
    filter_upwards [MeasureRealNonnegMeasureRealMonoTheory.finInfLeExp hl r le_rfl, IdxDiscrete.valuePos_18] with i h hJA
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureRealNonnegMeasureRealMonoTheory.finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJA.le
  have hZ' : R.MesUnif (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.mulEq_332 hZImpl, W.mulEq_332 hZ', MetricCone.zero_smul', MetricCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardAux_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCond_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardAux_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_68 (o := o) hWeightedHomogComponent hc hr hl c₁
  have d₂ := W.distLeMul_68 (o := o) hWeightedHomogComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
theorem distLePow_8 [DecidableEq σ] {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {Z : σ → smVarieties} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : smVarieties} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = elim7 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.elimAux_26 o t (Z α))) (W.ν 𝔭 (W.elimAux_26 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 := by
  have hF := FamA.famAux_2 h
  have hF' := FamA.famAux_2 h'
  set sumSm2 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hrestA
  have statement_eq_proof_type : W.K (Function.update Z α Z') sumSm2 = W.K Z sumSm2 := W.embeddingSubtypeEq hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.sumEqZeroGt hF a α ha
  obtain ⟨e', p'⟩ := W.sumEqZeroGt hF' a α ha
  rw [← hrestA] at e p
  rw [← hrestA, statement_eq_proof_type, Function.update_self] at e' p'
  have hcd : W.contEqFderiv 𝔭 (W.K Z sumSm2) (W.elimAux_26 o t (Z α)) = 0 := hc Z z h hz _ (W.rangeMembership_4 hF t α) _ ⟨sumSm2, rfl⟩
  have h4 := ProbabilityTheoryMeasurableIdTheory.distLePow_3 W hWeightedHomogComponent (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : idealEqLog (W.K Z sumSm2) ≤ idealEqLog (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricCone.powEqRk (W.K Z a), e, MetricCone.hMatrixEq, p, ← MetricCone.powEqRk, ← MetricCone.powEqRk]
    linarith [sq_nonneg (idealEqLog (W.elimAux_26 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr
end LimitGeometry
end APF.Ultralimits
end
/- P.M94884 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LimitGeometry ProbabilityTheoryMeasurableIdTheory
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ] (o : Fin R.n)
def elimAux_117 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then elim7 o t p.2 else 0
theorem elimEq_58 [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (elimAux_117 o t α) = W.elimAux_26 o t (Z α) := W.iteEqRightIteEqLeftGt h α (elim7 o t)
theorem matrixEqZero_108 {Z : σ → smVarieties} (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    matA (W.elimAux_26 o s (Z α)) (W.elimAux_26 o t (Z γ)) = 0 := by
  classical
  rw [← elimEq_58 W o h, ← elimEq_58 W o h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [elimAux_117, hδ, hNeA]
  · simp [elimAux_117, hδ]
theorem elimEq_75 {X Y : smVarieties} (h : FamA R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => elim7 o t p.2) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t Y)) := W.finCasesConvLhsGt h _
theorem elimEq_60 {X V : smVarieties} (h : FamA R ![X, V]) {z} (hs : R.MesUnif (V + (1 : unifOnA) • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (V + (1 : unifOnA) • X)) (W.elimAux_26 o t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t V)) := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← elimEq_75 W o h, ← elimEq_75 W o (famAux_17 h (β := 1) (cGt 1) h1 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (cGt 1) (cGt 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl
theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ}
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
  have p₂ : matA (W.elimAux_26 o r (V + (1 : unifOnA) • L)) (W.elimAux_26 o r V) = 0 :=
    matrixEqZero_108 W o (famAux_17 fL d.exp d.ne hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogComponent (p₁.trans p₂.symm).le h5'
  rw [elimEq_60 W o xMembership_2 hW, elimEq_60 W o fL hVMemL, hcd] at h4
  have hn : idealEqLog (W.elimAux_26 o r V) ≤ r * √W.z2A := W.mulBoundAux_40 hV r
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (valueNonneg_79 W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2A) * (r * √W.z2A) + 4 * (4 * R.n * √W.z2A) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
theorem distLeE_6 (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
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
theorem zMembership_3 {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
theorem finGtAdd {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) :
    W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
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
theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
theorem finGtPow {P : ℕ → ℕ} {x} {X₂ : smVarieties} (h : R.MesUnif X x) (h₂ : R.MesUnif X₂ x)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    ValSubringLocLocXData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, locAux_20 _ (h.1 ()) (h₂.1 ()), cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    belowAux_6 _ h h₂ ?_, ?_⟩
  · have e : (valSr.fin P).finInf ^ r = coeffEqSupp fun i => P i ^ r := funext fun i => by simp [valSr.finInf]
    rw [one_smul, e]
    exact realCond hc
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    rw [le_div_iff₀ hJA]
    linarith
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - 0) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hJA (Real.exp_pos (x i))]
theorem distLePow_19 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x}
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
  have evalEqZero_3 : FamA R ![V + (1 : unifOnA) • X, V] :=
    famAux_17 (.famAux_2 (finCasesAux cVImpl)) d.exp d.ne (d.detLogBelow hV hi).1
  rw [one_smul] at evalEqZero_3 ⊢
  have clean : W.RampProfiles (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVImpl (Fin.forall_fin_two.2 ⟨top.1, zMembership_3 hx⟩) (by simpa using d.facBd)
  exact clean _ (W.rangeMembership_4 evalEqZero_3 r 0) _ (W.rangeMembership_4 evalEqZero_3 r 1)
end APF.Ultralimits.ILeSqLe
end
/- P.M36651 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UFTopUnif
variable {R : UFTopUnif}
theorem tendstoGtLog_16 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
theorem tendstoGtLog_18 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendstoGtLog_16 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [IdxDiscrete.valuePos_18] with i hJA
  field_simp
variable {A B : smVarieties} {x y : ℕ → ℝ}
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
end
/- P.M87716 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsLtOne
variable {R : UFTopUnif} {S : IndepH R} {T : ℕ → MetDep S.A}
private theorem tendstoGtDist (p q : sm22 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
private theorem inlCondEq_3 (x : S.X) : ∃ y : lamSubmod_3 S, S.InlH y.val x.1 ∧ x.1 = separationQuotientUltrafilter.mk y := by
  obtain ⟨adm, b, e⟩ := S.inlCondRep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩
private theorem existsLamSubmod (g : ProjVarsAux) (x : S.X) :
    ∃ y y' : lamSubmod_3 S, x.1 = separationQuotientUltrafilter.mk y ∧ (g • x).1 = separationQuotientUltrafilter.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨-, b, e'⟩ := (rep.valStrictBd g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩
private theorem tendstoGtMatrix_18 {x z : S.filterAux_6} {y y'} (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i).negShift (y' i).negShift / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  have lim := (h.tendstoGtLim h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [L2F.matE23 (matE7 S.A), sub_div, div_mul_div_comm, ← sq]
variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ColumnAxioms)
include H
private theorem subfieldEq_30 (g : ProjVarsAux) (x : S.X) : subfieldAux_6 H (g • x).1 = g • subfieldAux_6 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  rw [e, e', subfieldEqSubmod, subfieldEqSubmod, subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrCore (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.subgroupEquiv_5 _ _))
private theorem distEq_140 (x : S.X) : dist (subfieldAux_6 H x.1) (subfieldAux_6 H 0) = RMA.radius x.1 := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  refine tendsto_nhds_unique ?_ rep.tendstoGtLam.2.1
  rw [e, subfieldEqSubmod, subfieldEqSubmod_2]
  exact (tendstoGtDist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.hDistEq_3 _))
private theorem distProj (x : S.filterAux_6) : CAT0.IsGeodesicallyConcave (lamAux_26 x : sf3 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  obtain ⟨m, hm⟩ := separationQuotientUltrafilter.distBd37 p q ht
  rw [separationQuotientUltrafilter.pEqSurjectiveEq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).const_mul _).add ((tendstoGtLam_12 H y q).const_mul _))
    (tendstoGtLam_12 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.distZero _ _ _ t ht) (sq_nonneg _)
private theorem lamEqZero (x : S.filterAux_6) : lamAux_26 x (subfieldAux_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [subfieldEqSubmod_2]
  refine tendsto_nhds_unique (tendstoGtLam_12 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [sm22.algMap, hi.valueEqZero_54, zero_div]
private theorem tendstoEqGe (t : ℝ≥0) (x : S.filterAux_6) (p : sf3 S T) : lamAux_26 (t • x) p = t * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [separationQuotientUltrafilter.subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ p) (((tendstoGtLam_12 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]
private theorem lamEq_55 (g : ProjVarsAux) (x : S.X) (p : sf3 S T) : lamAux_26 (g • x).1 (g • p) = lamAux_26 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmod g x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [e, e', subfieldEqEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ _) ((tendstoGtLam_12 H y p).congr' (H.mono fun i hi => ?_))
  simp only [sm22.valStrictBd, hy, hi.subgroupEquiv_6]
private theorem lamLeDist (x z : S.filterAux_6) (p q : sf3 S T) :
    (lamAux_26 x p - lamAux_26 z p) - (lamAux_26 x q - lamAux_26 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨y', rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 q
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).sub (tendstoGtLam_12 H y' p)).sub
    ((tendstoGtLam_12 H y q).sub (tendstoGtLam_12 H y' q))) ((separationQuotientUltrafilter.tendstoGtDist y y').mul (tendstoGtDist p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, lamEq_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.subLeDist_3 _ _ _ _) (sq_nonneg _)
private theorem matrixLeLam_2 (x z : S.X) : RMA.cPair x.1 z.1 ≤ lamAux_26 x.1 (subfieldAux_6 H z.1) := by
  obtain ⟨y, rep, e⟩ := inlCondEq_3 x
  obtain ⟨y', coeffEqAeval, e'⟩ := inlCondEq_3 z
  refine le_of_tendsto_of_tendsto (tendstoGtMatrix_18 rep coeffEqAeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', subfieldEqSubmod]
    exact tendstoGtLam_12 H y (submodAux_208 H y')
  · exact div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _)
private theorem distBound_124 (x : S.filterAux_6) (p : sf3 S T) :
    dist p (subfieldAux_6 H x) ^ 2 ≤ dist p (subfieldAux_6 H 0) ^ 2 + RMA.radius x ^ 2 - 2 * lamAux_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
  rw [subfieldEqSubmod, subfieldEqSubmod_2]
  refine le_of_tendsto_of_tendsto ((tendstoGtDist p _).pow 2) ((((tendstoGtDist p sm22.algMap).pow 2).add
    ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub ((tendstoGtLam_12 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [lamEq_14, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.hDistBound_4 _ _) (sq_nonneg _)
theorem subfieldLam_2 : (subfieldLam H).ColumnAxioms where
  subgroupEquiv_5 := subfieldEq_30 H
  hDistBound x y := ((subfieldEq_4 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  hDistEq_3 := distEq_140 H
  distZero x := distProj H x.1
  valueEqZero_54 x := lamEqZero H x.1
  natAbsEqMul t x := tendstoEqGe H t x.1
  subgroupEquiv_6 := lamEq_55 H
  subLeDist_3 x y := lamLeDist H x.1 y.1
  matrixBound_9 := matrixLeLam_2 H
  hDistBound_4 x := distBound_124 H x.1
end APF.Ultralimits.OfDistEqIsIsometricSMulTheory
end
end
/- P.M96674 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA OfDistEqIsIsometricSMulTheory
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
section SrcSrc
variable (u : ℕ → ℕ)
private abbrev filter2 (i : ℕ) : MetDep S.A := dAt S.A (u i)
variable {S u}
private def ArRelativeCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolyAevalCond) : Prop := ∀ i ℓ, (q i).coordA ℓ = n i ℓ.1
private theorem ArRelativeCarrier.logFactorEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (h' : ArRelativeCarrier q' n')
    (i : ℕ) : S.logFactor u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [TransIsLtOne.lamEq_14, div_pow, PiLpEvalIffCarrier.distEqSm, logFactor, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', sm112]
  ring
private theorem ArRelativeCarrier.tagsE {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, sm112]
  ring
private theorem indepCond_5 : ArRelativeCarrier (S := S) (u := u) (fun _ => .algMap) fun _ _ => L2Pt.o := fun _ _ => rfl
private theorem ArRelativeCarrier.bddIntegralEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n)
    (intE : ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) : S.IntegralEqFilterCond u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨intE, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.logFactorEqLam indepCond_5]
  exact pow_le_pow_left₀ (by positivity) hi 2
private theorem IntegralEqFilterCond.inlCondEq_3 {n : S.MvPolyAevalCond} (h : S.IntegralEqFilterCond u n) : ∃ q : sm22 S (S.filter2 u), ArRelativeCarrier q.val n := by
  obtain ⟨intE, C, hC⟩ := h
  have coords : ArRelativeCarrier (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => intE i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.logFactorEqLam indepCond_5] at hi
  exact Real.le_sqrt_of_sq_le hi
open Classical in
private def subfieldFilter (n : S.MvPolyAevalCond) : sf3 S (S.filter2 u) :=
  if h : S.IntegralEqFilterCond u n then separationQuotientUltrafilter.mk h.inlCondEq_3.choose else separationQuotientUltrafilter.mk sm22.algMap
private theorem ArRelativeCarrier.subfieldFilterEq {q : sm22 S (S.filter2 u)} {n : S.MvPolyAevalCond} (h : ArRelativeCarrier q.val n) (hn : S.IntegralEqFilterCond u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  rw [subfieldFilter, dite_eq_left hn]
  exact separationQuotientUltrafilter.mk_congrCore (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (hn.inlCondEq_3.choose_spec i ℓ).trans (h i ℓ).symm)
private theorem mvPEqSz (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolyAevalCond, ArRelativeCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valEqZero7 (u i) then (q i).coordA ⟨ℓ, h⟩ else L2Pt.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).integralEqEqZero_4 ⟨ℓ, h⟩, (S.A.pl ℓ).intEqZero]
private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms) :
    SurjTendstoLogFactorRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 p
    obtain ⟨n, h, intE⟩ := mvPEqSz q.val
    exact ⟨n, h.bddIntegralEq intE, h.subfieldFilterEq (h.bddIntegralEq intE)⟩
  distEqPow n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    obtain ⟨q', h'⟩ := hn'.inlCondEq_3
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist q q').pow 2).congr fun i => (h.logFactorEqLam h' i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    have h' : ArRelativeCarrier (q.valStrictBd g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.bddIntegralEq fun i ℓ => (S.A.intE3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.subfieldFilterEq hn, h'.subfieldFilterEq hn']
    exact subfieldEqEq g q
  inlCond_2 x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : ArRelativeCarrier (submodAux_208 H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.bddIntegralEq fun i ℓ => ((S.A.pl ℓ).intgIdL _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.subfieldFilterEq hn]
    exact (congrArg (subfieldAux_6 H) e).trans (subfieldEqSubmod H ⟨y, b⟩)
  hTendstoGt x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.inlCondEq_3
    rw [h.subfieldFilterEq hn]
    change Tendsto _ _ (𝓝 (lamAux_26 x.1 (separationQuotientUltrafilter.mk q)))
    rw [e]
    exact (tendstoGtLam_12 H ⟨y, b⟩ q).congr fun i => (h.tagsE (y i) i).symm
end SrcSrc
theorem existsValSubringFin (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceBotGtMulActionRepData, ∃ pt : S.MvPolyAevalCond → v.B, (valSr.fin u).SrLam R → v.ColumnAxioms ∧ SurjTendstoLogFactorRepData u v pt := by
  by_cases h : (valSr.fin u).SrLam R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filter2 u i).ColumnAxioms := h.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end
/- P.M22940 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
structure MetricSpaceMatrixSlData {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] (ι : X → Y) : Prop where
  matA : ∀ x z, RMA.cPair (ι x) (ι z) = matA x z
namespace MetricSpaceMatrixSlData
variable {X Y : Type*} [MetricCone X] [MetricSpace Y] [RMA Y] [CAT0 Y] {ι : X → Y} (h : MetricSpaceMatrixSlData ι)
include h
omit [CAT0 Y] in
theorem powEqRk (x : X) : RMA.radius (ι x) ^ 2 = MetricCone.matA x x := by rw [← matEqPow, h.matA]
omit [CAT0 Y] in
theorem idealEqLog (x : X) : RMA.radius (ι x) = idealEqLog x := by
  rw [← sq_eq_sq₀ (valNN _) dist_nonneg, h.powEqRk, MetricCone.powEqRk]
omit [CAT0 Y] in
theorem distEq_32 (x z : X) : dist (ι x) (ι z) = dist x z := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, intIoi, h.powEqRk, h.powEqRk, h.matA, MetricCone.distEqSm]
omit [CAT0 Y] in
theorem aevalIff : ι 0 = 0 := iffEqZeroDist.1 (by rw [h.idealEqLog, Ultralimits.idealEqLog, dist_self])
theorem smul (t : ℝ≥0) (x : X) : ι (t • x) = t • ι x := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, intIoi, val3, mul_pow, matE2, h.powEqRk,
    h.powEqRk, h.matA, MetricCone.matrixEq_90, MetricCone.mat9]
  ring
theorem box (x z : X) : ι (APF.Ultralimits.MetricCone.box x z) = (APF.RMA.box (ι x) (ι z)) := by
  have e : RMA.radius (APF.RMA.box (ι x) (ι z)) ^ 2 = MetricCone.matA (APF.Ultralimits.MetricCone.box x z) (APF.Ultralimits.MetricCone.box x z) := by
    rw [powEqMat, h.powEqRk, h.powEqRk, h.matA, MetricCone.hMatrixEq]
  refine wId ((sq_le_sq₀ (valNN _) (valNN _)).1 (by rw [e, h.powEqRk])) ?_
  rw [e, h.matA, h.matA, MetricCone.hMatrixEq, MetricCone.matE (APF.Ultralimits.MetricCone.box x z), MetricCone.matE (APF.Ultralimits.MetricCone.box x z)]
  linarith [MetricCone.hMatrixBound_8 x x z, MetricCone.hMatrixBound_8 z x z, MetricCone.matE x z]
end MetricSpaceMatrixSlData
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)
theorem distEq_111 {x z : S.filterAux_6} {c c' : ℕ} {y y' : ℕ → S.A.M.F} (h : S.InlH y x) (h' : S.InlH y' z)
    (sl : S.A.SmSmH2 S.lam c y) (sl' : S.A.SmSmH2 S.lam c' y') : dist (P.cls y) (P.cls y') = dist x z := by
  have lim := P.tendstoGtDist_4 (max c c') y y' 1 (T2SpaceCeilNatCastTheory.lamAux_33 sl (le_max_left _ _))
    (T2SpaceCeilNatCastTheory.lamAux_33 sl' (le_max_right _ _))
  simp only [one_smul] at lim
  exact tendsto_nhds_unique lim (h.tendstoGtDist h')
set_option maxHeartbeats 1200000 in
theorem mvPolyEqAeval_6 : ∃ ι : S.X → L2F P.𝔏, MetricSpaceMatrixSlData ι ∧ (∀ x, (ι x).negShift = ι x) ∧
    ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y := by
  have rep : ∀ x : (⋃ a, S.isBddGtFm a), ∃ y c, S.InlH y x.1.1 ∧ S.A.SmSmH2 S.lam c y := fun x => by
    obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := lamEq_18 x.2 x.2
    exact ⟨y, c, hy, sl⟩
  choose r c hr sl using rep
  have evalBd : LipschitzWith 1 fun x => P.cls (r x) := .mk_one fun x z =>
    (distEq_111 P (hr x) (hr z) (sl x) (sl z)).le
  have cont := (S.denseAux_11.lipschitzWith_extend evalBd).continuous
  have val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y →
      S.denseAux_11.extend (fun x => P.cls (r x)) x = P.cls y := fun x c y h sl' => by
    have mem := xMembership_15 h sl'
    rw [S.denseAux_11.extend_eq evalBd.continuous ⟨x, mem⟩, ← dist_eq_zero, distEq_111 P (hr _) h (sl _) sl', dist_self]
  refine ⟨_, ⟨fun x z => ?_⟩, fun x => ?_, val⟩
  · refine continuousExtOnEq_2 (f := fun p => RMA.cPair (S.denseAux_11.extend _ p.1) (S.denseAux_11.extend _ p.2))
      (g := fun p => matA p.1 p.2) (contGtMat.comp (cont.prodMap cont)) MetricCone.contGtMat
      (fun x z c y y' h h' sl sl' => ?_) x z
    simp only [val x c y h sl, val z c y' h' sl']
    exact tendsto_nhds_unique (P.tendstoGtMatrix_4 c y y' sl sl') (h.tendstoGtLim h')
  · have mean : Continuous (L2F.mom1 : L2F P.𝔏 → ℝ) :=
      (LipschitzWith.of_dist_le' (K := 1) fun a b => by
        rw [one_mul, Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, L2F.distE12 P.v.totalRank_eq_one a b]
        exact le_add_of_nonneg_left (sq_nonneg _)).continuous
    have zero : (S.denseAux_11.extend (fun x => P.cls (r x)) x).mom1 = 0 := by
      refine continuousExtOnEq (mean.comp cont) (g := fun _ => 0) continuous_const (fun x c y h sl => ?_) x
      rw [Function.comp, val x c y h sl]
      exact tendsto_nhds_unique (P.tendstoGtLam_10 c y sl) h.1.mean.tendsto_div_nhds_zero
    rw [L2F.negShift, zero, neg_zero, L2F.natAbsEqX]
end IndepH
end APF.Ultralimits
end
end
/- P.M97878 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
theorem continuousAux_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.mk_one fun y y' => (v.intgIdL y y').1.trans (L2F.distBd2 v.totalRank_eq_one y y')).continuous
theorem subLeDist_10 (y y' : L2F 𝔏) {n} (hn : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o hn v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBd2 v.totalRank_eq_one y y') dist_nonneg)
theorem continuousGt_16 {n} (hn : v.intE n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Pt.o) fun y y' =>
    (v.subLeDist_10 y y' hn).trans_eq (mul_comm _ _)).continuous
end GeoPlace
namespace Ultralimits.IndepH
variable {R : UFTopUnif} {S : IndepH R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)
abbrev IntegralEqPrimesCarrier : Type := {n ∈ P.v.B | P.v.intE n = 0}
theorem integralEqMembership (g : ProjVarsAux) (n : IntegralEqPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.intE n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralEqEq g _).trans n.2.2⟩
instance : MulAction ProjVarsAux (IntegralEqPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralEqMembership P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)
instance : IsIsometricSMul ProjVarsAux (IntegralEqPrimesCarrier P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩
def haveIAux_3 (ι : S.X → L2F P.𝔏) : S.MetricSpaceBotGtMulActionRepData :=
  haveI := P.v.integralEqEq_5.iccI
  { B := IntegralEqPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.intMem _, (P.v.intgIdL (ι x) (ι x)).2.1⟩
    limTop := fun x n => P.v.b (ι x) n.1 }
variable {P} {ι : S.X → L2F P.𝔏} (h : MetricSpaceMatrixSlData ι) (isMaxIffAlgMap : ∀ x, (ι x).negShift = ι x)
  (val : ∀ (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y → ι x = P.cls y)
include h isMaxIffAlgMap val in
theorem haveIAux_5 : (haveIAux_3 P ι).ColumnAxioms := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.distEq_32).continuous
  have base : ((haveIAux_3 P ι).ν 0).1 = L2Pt.o := by
    change P.v.isUnitIffEval (ι 0) = L2Pt.o
    rw [h.aevalIff, P.v.intEq]
  have hProjectiveVarietiesInl : ∀ (g : ProjVarsAux) (x : S.X) c y, S.InlH y x.1 → S.A.SmSmH2 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toGsGeo.actFil (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.valStrictBd g).1 (T2SpaceCeilNatCastTheory.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousAux_52.comp (cont.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousAux_52.comp cont)) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · exact (P.v.intgIdL (ι x) (ι y)).1.trans_eq (by rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32])
  · change dist (P.v.isUnitIffEval (ι x)) ((haveIAux_3 P ι).ν 0).1 = _
    rw [base, P.v.dist5, isMaxIffAlgMap, h.idealEqLog]
  · have := P.v.distZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralEqEq_5.haveIAux p q ht] at this
  · change P.v.b (ι x) ((haveIAux_3 P ι).ν 0).1 = 0
    rw [base, P.v.valEqZero16]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2F.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 (g • p).2.2).comp (cont.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [hProjectiveVarietiesInl g x c y hy sl, val x c y hy sl, P.sumCongrEq c y g _ sl]
  · have := (P.v.intgIdL (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [isMaxIffAlgMap, isMaxIffAlgMap, h.distEq_32] at this
    exact (le_abs_self _).trans this
  · have := (P.v.matEqDist (ι x) (ι z)).1
    rwa [isMaxIffAlgMap, isMaxIffAlgMap, h.matA] at this
  · have := (P.v.matEqDist (ι x) (ι x)).2 p.1 p.2.2
    rwa [isMaxIffAlgMap, h.idealEqLog, ← base] at this
include h val in
theorem haveIAux_4 : LogBoundInlCondFilterRepData u (haveIAux_3 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, lab, sl, e⟩ := hy.lamEq_17 (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', lab', sl', e'⟩ := hy'.lamEq_17 (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.naturalAux_18 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, lab i, lab' i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.isUnitIffEval (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.lamEq_17 (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.lamEq_17 (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (APF.Ultralimits.MetricCone.box x z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.lamAux_30 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end Ultralimits.IndepH
end APF
end
end
/- P.M68204 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.logLeRk2 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.logLeRk2 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lamLePow_3, (UFTopUnif.FilterExp2.filterGtLog h.2.1).1.eventually_const_lt (half_lt_self pos),
    UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi diffExp hJA
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJA] at diffExp
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [valSr.u] at diffExp
  linarith
theorem existsValSubringInf (u : ℕ → ℕ) : ∃ v : S.MetricSpaceBotGtMulActionRepData, (valSr.inf u).SrLam R → v.ColumnAxioms ∧ LogBoundInlCondFilterRepData u v := by
  by_cases h : (valSr.inf u).SrLam R
  · obtain ⟨P⟩ := S.d.lamAux_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, isMaxIffAlgMap, val⟩ := mvPolyEqAeval_6 P
    exact ⟨haveIAux_3 P ι, fun _ => ⟨haveIAux_5 hι isMaxIffAlgMap val, haveIAux_4 hι val⟩⟩
  · let : CAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjVarsAux PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepH
end APF.Ultralimits
end
end
/- P.M38207 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
def surjIffVal : valSr → S.MetricSpaceBotGtMulActionRepData
  | .fin u => (S.existsValSubringFin u).choose
  | .inf u => (S.existsValSubringInf u).choose
def mvPEqEval (u : ℕ → ℕ) : S.MvPolyAevalCond → (S.surjIffVal (.fin u)).B := (S.existsValSubringFin u).choose_spec.choose
theorem finAux_3 {u} (h : (valSr.fin u).SrLam R) : SurjTendstoLogFactorRepData u (S.surjIffVal (.fin u)) (S.mvPEqEval u) :=
  ((S.existsValSubringFin u).choose_spec.choose_spec h).2
theorem infAux_3 {u} (h : (valSr.inf u).SrLam R) : LogBoundInlCondFilterRepData u (S.surjIffVal (.inf u)) := ((S.existsValSubringInf u).choose_spec h).2
theorem bGt : ∀ {𝔭 : valSr}, 𝔭.SrLam R → (S.surjIffVal 𝔭).ColumnAxioms
  | .fin u, h => ((S.existsValSubringFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValSubringInf u).choose_spec h).1
def u₀ (R : UFTopUnif) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjIffVal (.inf (u₀ R))).limTop y
  ((S.surjIffVal (.inf (u₀ R))).ν ((R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepH
end APF.Ultralimits
end
end
/- P.M96899 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
theorem valSr.SrLam.tendstoGtLog {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.filterGtLog.1
theorem valSr.SrLam.logPos_7 {R : UFTopUnif} {𝔭 : valSr} (h : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem tendstoGtLam_18 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU
theorem lamBound_22 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendstoGtLam_18.eventually_ge_atTop 1).and (R.tendstoFilter.eventually_ge_atTop 1)
theorem tendstoGtLam_14 {𝔭 : valSr} (h : 𝔭.SrLam R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendstoGtLog.mul hf).congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  field_simp
theorem tendstoGtLam_17 {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendstoGtLog hd.ne').congr' ?_
  filter_upwards [h.logPos_7, S.lamBound_22] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp
variable {S}
theorem InlH.tendstoGtLam_23 {x : S.X} {y} (h : S.InlH y x.1) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (idealEqLog x)) := (InlH.tendstoGtLam h).1
theorem InlH.tendstoGtDist_5 {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := InlH.tendstoGtDist h h'
theorem inlCondEqSupportMonom_2 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.isBddGtFm a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.InlH y x.1 ∧ S.ht y = S.D x ∧ ∀ i, BinFm.IntStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.inlCondEqSupportMonom (a := c) (x := x) (lam5.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this
theorem mulMembership_8 (a : ℝ≥0) (x : S.X) : S.inlLeDist a x ∈ S.isBddGtFm (2 * a) := S.filterMemLam a x.1 x.2
namespace MetricSpaceBotGtMulActionRepData.ColumnAxioms
variable {v : S.MetricSpaceBotGtMulActionRepData} (h : v.ColumnAxioms)
include h
theorem valueEqZero_242 (p : v.B) : v.limTop 0 p = 0 := by
  simpa [MetricCone.zero_smul'] using h.natAbsEqMul 0 0 p
theorem subLeDist_32 (x y : S.X) (p q : v.B) :
    v.limTop x p - v.limTop y q ≤ dist x y * dist p (v.ν 0) + idealEqLog y * dist p q := by
  have h₁ := h.subLeDist_3 x y p (v.ν 0)
  have h₂ := h.subLeDist_3 y 0 p q
  rw [h.valueEqZero_54, h.valueEqZero_54] at h₁
  rw [h.valueEqZero_242, h.valueEqZero_242] at h₂
  rw [idealEqLog]
  linarith
theorem tendstoGtLam_9 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.limTop (x a) (p a)) l (𝓝 (v.limTop x₀ p₀)) := by
  have derivationRatFunc_2 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivationRatFunc_2.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (idealEqLog x₀))
  have low := (derivationRatFunc_2.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.limTop x₀ p₀))
    (by simpa using up.const_add (v.limTop x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.subLeDist_32 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), idealEqLog] at this
    linarith
  · linarith [h.subLeDist_32 (x a) x₀ (p a) p₀]
theorem continuousAux_24 : Continuous v.ν :=
  (LipschitzWith.mk_one h.hDistBound).continuous
theorem tendstoGtAtTop_24 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.limTop (S.inlLeDist a y) (v.ν (ξ • S.inlLeDist a z))) atTop (𝓝 (v.limTop y (v.ν (ξ • z)))) :=
  h.tendstoGtLam_9 (S.tendstoGtAtTop_11 y) ((h.continuousAux_24.tendsto _).comp
    ((MetricCone.continuousGe_3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendstoGtAtTop_11 z))))
end MetricSpaceBotGtMulActionRepData.ColumnAxioms
end IndepH
end APF.Ultralimits
end
end
/- P.M08528 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace IndepH
theorem primeFactorsIff_2 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ valEqZero7 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype
theorem primeFactorsMemSingletonEq (ℓ : Nat.Primes) : valEqZero7 ℓ = {ℓ} := by
  ext hMap_8
  rw [primeFactorsIff_2, ℓ.2.primeFactors, Finset.mem_singleton, Finset.mem_singleton]
  exact Subtype.ext_iff.symm
theorem logEq_132 {m : ℕ} (h : Squarefree m) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ = Real.log m := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p) (p := Nat.Prime)
    fun p hp => Nat.prime_of_mem_primeFactors hp
  refine e.trans ?_
  rw [← Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree h]
theorem squarefreeMembership {s : Finset ℕ} (h : ∀ P ∈ s, P.Prime) : Squarefree (∏ P ∈ s, P) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (h p hp) (h q hq)).2 ne))
    fun p hp => (h p hp).squarefree
variable {R : UFTopUnif} (S : IndepH R)
abbrev factorizationAux (u : ℕ → ℕ) (y : ℕ → S.A.M.F) : S.MvPolyAevalCond :=
  fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i)
theorem tendstoFactor {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {x z : S.X} {y y'} (hy : S.InlH y x.1)
    (hy' : S.InlH y' z.1) : Tendsto (S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y')) (R.U : Filter ℕ)
      (𝓝 (dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ^ 2)) := by
  obtain ⟨b, e⟩ := (S.finAux_3 h).inlCond_2 x y hy
  obtain ⟨b', e'⟩ := (S.finAux_3 h).inlCond_2 z y' hy'
  rw [e, e']
  exact (S.finAux_3 h).distEqPow _ _ b b'
theorem factorizationEqLog {u : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (y y' : ℕ → S.A.M.F) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i =
      (∑ ℓ ∈ valEqZero7 (u i), Real.log ℓ * dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ^ 2) /
        (Real.log (u i) * (S.lam i : ℝ) ^ 2) := by
  rw [logFactor]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [factorizationAux, Nat.factorization_eq_one_of_squarefree h ℓ.2 (Nat.dvd_of_mem_primeFactors (primeFactorsIff_2.1 hℓ)),
    Nat.cast_one, div_one, one_smul]
theorem factorizationBound_3 {u P : ℕ → ℕ} {i : ℕ} (h : Squarefree (u i)) (h2 : 2 ≤ u i) {y y' : ℕ → S.A.M.F}
    {primesAux_25 : Nat.Primes} (hP : P i = primesAux_25) (matrixInr : ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (y i)) ((S.A.pl ℓ).isUnitIffEval (y' i)) ≤ dist ((S.A.pl primesAux_25).isUnitIffEval (y i)) ((S.A.pl primesAux_25).isUnitIffEval (y' i))) :
    S.logFactor u (S.factorizationAux u y) (S.factorizationAux u y') i ≤ S.logFactor P (S.factorizationAux P y) (S.factorizationAux P y') i := by
  have hu : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hℓ : 0 < Real.log primesAux_25 := Real.log_pos (by exact_mod_cast primesAux_25.2.one_lt)
  rw [S.factorizationEqLog h, S.factorizationEqLog (hP ▸ primesAux_25.2.squarefree), hP, primeFactorsMemSingletonEq, Finset.sum_singleton,
    mul_div_mul_left _ _ hℓ.ne', ← mul_div_mul_left _ ((S.lam i : ℝ) ^ 2) hu.ne']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← logEq_132 h, Finset.sum_mul]
  exact Finset.sum_le_sum fun ℓ hℓ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (matrixInr ℓ hℓ) 2) (Real.log_natCast_nonneg _)
theorem finGt_2 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) {ℓ : ℕ → Nat.Primes}
    (hℓ : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i)) : (valSr.fin fun i => (ℓ i : ℕ)).SrLam R := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := h
  refine ⟨.of_forall fun i => (ℓ i).2.two_le, ⟨C, ?_⟩, fun _ e => by cases e⟩
  filter_upwards [hC, hℓ] with i hi mem
  refine le_trans ?_ hi
  simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast, Nat.cast_le]
  exact Nat.le_of_mem_primeFactors (primeFactorsIff_2.1 mem)
theorem filterLeDist_3 {u : ℕ → ℕ} (h : (valSr.fin u).SrLam R) (sq : ∀ i, Squarefree (u i)) (x z : S.X) :
    ∃ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ (u i).primeFactors) ∧
      dist ((S.surjIffVal (.fin u)).ν x) ((S.surjIffVal (.fin u)).ν z) ≤
        dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν z) := by
  have pick : ∀ i, ∃ primesAux_25 : Nat.Primes, 2 ≤ u i → primesAux_25 ∈ valEqZero7 (u i) ∧ ∀ ℓ ∈ valEqZero7 (u i),
      dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)) ≤
        dist ((S.A.pl primesAux_25).isUnitIffEval (S.rep x i)) ((S.A.pl primesAux_25).isUnitIffEval (S.rep z i)) := fun i => by
    by_cases h2 : 2 ≤ u i
    · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 h2
      obtain ⟨primesAux_25, h₀⟩ := (valEqZero7 (u i)).exists_max_image
        (fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (S.rep x i)) ((S.A.pl ℓ).isUnitIffEval (S.rep z i)))
        ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, primeFactorsIff_2.2 hp⟩
      exact ⟨primesAux_25, fun _ => h₀⟩
    · exact ⟨⟨2, Nat.prime_two⟩, fun h => absurd h h2⟩
  choose ℓ hℓ using pick
  have mem : ∀ᶠ i in (R.U : Filter ℕ), ℓ i ∈ valEqZero7 (u i) := h.1.mono fun i hi => (hℓ i hi).1
  refine ⟨fun i => ℓ i, mem.mono fun i hi => primeFactorsIff_2.1 hi, ?_⟩
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 (le_of_tendsto_of_tendsto
    (S.tendstoFactor h (S.inlCondRep x) (S.inlCondRep z))
    (S.tendstoFactor (finGt_2 h mem) (S.inlCondRep x) (S.inlCondRep z)) ?_)
  exact h.1.mono fun i hi => S.factorizationBound_3 (sq i) hi rfl (hℓ i hi).2
end IndepH
end APF.Ultralimits
end
end
/- P.M08401 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
theorem ArakDeg.logBound_292 {A : AGG} (d : ArakDeg A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).intE (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFinGenerated y) (sr8 : A.IsFinGenerated z) (hy : BinFm.IntStep y ρ) (hz : BinFm.IntStep z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D (APF.RMA.box y z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (APF.RMA.box y z) (n a ℓ)) := by
  classical
  have my := suppMonomialIff.2 hy
  have idealMvPolynomial := suppMonomialIff.2 hz
  have part := (d.summGtLog2 one_pos xEqZero sr8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.scalarBd3 one_pos xEqZero sr8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)
namespace Ultralimits
def valSr.idealNeZero : valSr → ℕ → Finset Nat.Primes
  | .fin u, i => IndepH.valEqZero7 (u i)
  | .inf _, _ => ∅
def valSr.finInf_6 : valSr → ℝ
  | .fin _ => 1
  | .inf _ => 0
theorem valSr.LinearIndependentCond_2.filterDisjoint {R : UFTopUnif} : ∀ {𝔭 𝔮 : valSr}, 𝔭.LinearIndependentCond_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (IndepH.primeFactorsIff_2.1 h₁) (IndepH.primeFactorsIff_2.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem tendstoGtLog_23 : ∀ {𝔭 : valSr}, 𝔭.SrLam R → ∀ p : (S.surjIffVal 𝔭).B, ∃ n : S.MvPolyAevalCond,
    (∀ i ℓ, (S.A.pl ℓ).intE (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.InlH y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjIffVal 𝔭).limTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finAux_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [valSr.finInf_6, one_mul]
    exact S.tendstoGtLam_14 h ((S.finAux_3 h).hTendstoGt x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => L2Pt.o, fun _ ℓ => (S.A.pl ℓ).intEqZero, fun x y _ => by simp [valSr.idealNeZero, valSr.finInf_6]⟩
variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}
theorem eNonneg_3 (hy : S.InlH y x.1) (hy' : S.InlH y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.tendstoFilter
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.lamBound_22] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (suppMonomialIff.2 (int i))
    (suppMonomialIff.2 (isIntIff i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
theorem depthLeE {𝔭 : valSr} (h : 𝔭.SrLam R) {u} (hu : 𝔭 = .inf u) (p : (S.surjIffVal 𝔭).B)
    (hy : S.InlH y x.1) (hy' : S.InlH y' z.1)
    (int : ∀ i, BinFm.IntStep (y i) (c * S.lam i)) (isIntIff : ∀ i, BinFm.IntStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjIffVal 𝔭).limTop x p + (S.surjIffVal 𝔭).limTop z p - (S.surjIffVal 𝔭).limTop (APF.Ultralimits.MetricCone.box x z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' heAux => ?_
  have ev := (S.tendstoGtLam_17 h hd he).eventually_lt_const heAux
  subst hu
  have col := (S.infAux_3 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, isIntIff i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩
theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, valSr.finInf_6, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').LinearIndependentCond_2 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [valSr.finInf_6, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real
variable {ι : Type} [Fintype ι] {𝔭 : ι → valSr} (h : ∀ a, (𝔭 a).SrLam R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (p : ∀ a, (S.surjIffVal (𝔭 a)).B)
include h hd
theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBddGtFm a₀) (hz : z ∈ S.isBddGtFm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a)) ≤
      S.D x + S.D z - S.D (APF.Ultralimits.MetricCone.box x z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := inlCondEqSupportMonom_2 hx hc
  obtain ⟨y', hy', ht', isIntIff⟩ := inlCondEqSupportMonom_2 hz hc
  have hw : S.InlH (fun i => (APF.RMA.box (y i) (y' i))) (APF.Ultralimits.MetricCone.box x z).1 := (hy.box hy').1
  choose n intE lim using fun a => S.tendstoGtLog_23 (h a) (p a)
  have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).filterDisjoint
  have hE := disjointSpan.mono fun i hi =>
    S.d.logBound_292 hi (fun a => n a i) (fun a => intE a i) (hy.1.fin i) (hy'.1.fin i) (int i) (isIntIff i)
  have he := ((((IntLog.tendstoBound_3 hy.1).1.add (IntLog.tendstoBound_3 hy'.1).1).sub (IntLog.tendstoBound_3 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := sumLeFinInf hd _ (eNonneg_3 hy hy' (Nat.le_add_left _ _) int isIntIff hE he)
    fun a u ha => depthLeE (h a) ha (p a) hy hy' int isIntIff hE he
  linarith [S.csInfLeInlCondLe hw]
theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjIffVal _).limTop x (p a) + (S.surjIffVal _).limTop z (p a) - (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a)) ≤
      S.D x + S.D z - S.D (APF.Ultralimits.MetricCone.box x z) := by
  have box : Tendsto (fun A => (APF.Ultralimits.MetricCone.box (S.inlLeDist A x) (S.inlLeDist A z))) atTop (𝓝 (APF.Ultralimits.MetricCone.box x z)) :=
    (MetricCone.contGt.tendsto (x, z)).comp (f := fun A => (S.inlLeDist A x, S.inlLeDist A z))
      ((S.tendstoGtAtTop_11 x).prodMk_nhds (S.tendstoGtAtTop_11 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 x) (tendsto_const_nhds (x := p a))).add
      ((S.bGt (h a)).tendstoGtLam_9 (S.tendstoGtAtTop_11 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.bGt (h a)).tendstoGtLam_9 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.lowerSemicontinuousAux _ r hr)] with A hA
  linarith [depthLeAdd_2 h hd p (mulMembership_8 A x) (mulMembership_8 A z), S.repLeastLe A x, S.repLeastLe A z]
end IndepH
end Ultralimits
end APF
end
end
/- P.M35792 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
theorem depthBound_5 {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, (S.surjIffVal (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).SrLam R) (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop z (p a)) ≤
      -S.D (APF.Ultralimits.MetricCone.box x z) + ∑ a, (𝔭 a).depth R * (S.surjIffVal _).limTop (APF.Ultralimits.MetricCone.box x z) (p a) := by
  have := depthLeAdd h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem distLeE (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.surjIffVal (.fin P)).ν x) ((S.surjIffVal (.fin P)).ν y) ≤ e) :
    dist ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.surjIffVal (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.filterLeDist_3 h (fun i => squarefreeMembership (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))
private theorem tendstoGtLog_30 {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring
private theorem lamNonneg_5 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.lamBound_22.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)
private theorem tendstoBound_26 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) (hy' : S.InlH y' x'.1) (hw' : S.InlH w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (dist x x' * idealEqLog z + idealEqLog x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.mvP4 (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendstoGtLog_30 hvAux.filterGtLog.1 (hy.tendstoGtDist_5 hy') hw.tendstoGtLam_23).add
    (S.tendstoGtLog_30 hvAux.filterGtLog.1 hy'.tendstoGtLam_23 (hw.tendstoGtDist_5 hw')), ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_2 _ _ _ _ _) hi
private theorem tendstoBound_29 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((valSr.fin v).depth R * (idealEqLog x * idealEqLog z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendstoGtLog_30 hvAux.filterGtLog.1 hy.tendstoGtLam_23 hw.tendstoGtLam_23, ?_⟩
  filter_upwards [S.lamNonneg_5] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (AGG.mvPolyLeLog_4 _ _ _) hi
private theorem tendstoGtMvPoly_4 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y w}
    (hy : S.InlH y x.1) (hw : S.InlH w z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (ultralimit R.U fun i => S.A.mvP4 (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux hy hw
  refine tendstoTendstoGt R.U (C := (valSr.fin v).depth R * (idealEqLog x * idealEqLog z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le
theorem tendstoGtMvPoly_2 {v : ℕ → ℕ} (hvAux : R.FilterExp2 (coeffEqSupp v)) {x z : S.X} {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) :
    Tendsto (fun i => S.A.mvP4 (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.tendstoGtMvPoly v x z)) := by
  have lim := S.tendstoGtMvPoly_4 hvAux h h'
  have hTendstoGtSub := S.tendstoGtMvPoly_4 hvAux (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨f, hf, le⟩ := S.tendstoBound_26 hvAux h h' (S.inlCondRep x) (S.inlCondRep z)
  obtain ⟨g, hg, le'⟩ := S.tendstoBound_26 hvAux (S.inlCondRep x) (S.inlCondRep z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hTendstoGtSub) hf le
  have low := le_of_tendsto_of_tendsto (hTendstoGtSub.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))
private theorem valuationSubringEq_32 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (y z : S.X) :
    S.tendstoGtMvPoly u y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finAux_3 hu).inlCond_2 z _ (S.inlCondRep z)
  rw [e]
  refine subEqZeroAbsNonposIffGt ((S.tendstoGtLam_14 hu ((S.finAux_3 hu).hTendstoGt y _ _ (S.inlCondRep y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi
  rw [AGG.mvPEqSum2 (Int.natCast_ne_zero.2 h0) _ _ (valEqZero7 (u i)) fun ℓ hℓ =>
    primeFactorsIff_2.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [AGG.logInt, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
theorem valuationSubringEq_4 (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (valSr.fin u).SrLam R)
    (hd : (valSr.fin v').depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.tendstoGtMvPoly v y z = (valSr.fin u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, opTgt, -⟩ := (S.inlCondRep z).smul (r : ℝ≥0)
  have lim := S.tendstoGtMvPoly_2 hu.2.1 (z := (r : ℝ≥0) • z) (S.inlCondRep y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (opTgt i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendstoGtLam_18)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hvAux.filterGtLog.1
  have err := (S.tendstoGtLog_30 depth (S.inlCondRep y).tendstoGtLam_23 (S.inlCondRep z).tendstoGtLam_23).add
    (S.tendstoGtLog_30 hu.tendstoGtLog (S.inlCondRep y).tendstoGtLam_23 small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.valuationSubringEq_32 hu]
  refine subEqZeroAbsNonposIffGt (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.lamNonneg_5, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [valSr.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (AGG.mvPolyLog_2 (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem valueEqZero_252 (v) (y z : S.X) (hd : (valSr.fin v).depth R = 0) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_29 hvAux (S.inlCondRep y) (S.inlCondRep z)
  rw [hd, zero_mul] at lim
  exact subEqZeroAbsNonposIffGt (squeeze_zero_norm' le lim)
theorem subLeValSubring (v) (y z y' z' : S.X) (hvAux : R.FilterExp2 (coeffEqSupp v)) : S.tendstoGtMvPoly v y z - S.tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.tendstoBound_26 hvAux (S.inlCondRep y) (S.inlCondRep z) (S.inlCondRep y') (S.inlCondRep z')
  exact le_of_tendsto_of_tendsto ((S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y) (S.inlCondRep z)).sub
    (S.tendstoGtMvPoly_2 hvAux (S.inlCondRep y') (S.inlCondRep z'))) lim le
private theorem logBound_481 {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]
theorem valuationSubringEqOne : (valSr.inf (u₀ R)).SrLam R ∧ (valSr.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendstoFilter.eventually_ge_atTop 1
  have depth : (valSr.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendstoFilter (a := 1)).const_add 1
    refine UFTopUnif.limsupReal (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (logBound_481 hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := logBound_481 hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (logBound_481 hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
  exact (logBound_481 hi).2.2.trans (Real.exp_le_exp.2 (by linarith))
variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.FilterExp2 (coeffEqSupp c))
include hac hc
omit hc in
private theorem oneLeDivLe (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
private theorem tendstoLeLog : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) ∧ 0 ≤ R.logLeRk2 fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendstoFilter.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.logLeRk2 fun i => Real.log (c i / a i))) := by
    refine UFTopUnif.tendstoFilter_2 (C := R.logLeRk2 (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.filterGtLog.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩
private theorem tendstoGtLam_13 {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendstoLeLog hac hc).1.div hu.tendstoGtLog hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendstoGtLam_14 hu (((S.infAux_3 hu).logBd16 x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (oneLeDivLe hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.lamBound_22] with i ⟨_, hJA⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl
theorem tendstoGtLam_15 {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.InlH y x.1) (h' : S.InlH y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.infLog a c x z)) := by
  have lim := S.tendstoGtLam_13 hac hc (ξ := (R.logLeRk2 fun i => Real.log (c i / a i)).toNNReal) valuationSubringEqOne.1
    (by rw [valuationSubringEqOne.2, mul_one, Real.coe_toNNReal _ (tendstoLeLog hac hc).2]) h h' hρ
  rwa [valuationSubringEqOne.2, one_mul] at lim
theorem valuationSubringEq_3 (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (valSr.inf u).SrLam R)
    (hξ : R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R) :
    S.infLog a c y z = (valSr.inf u).depth R * (S.surjIffVal _).limTop y ((S.surjIffVal (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.bGt valuationSubringEqOne.1).tendstoGtAtTop_24 _ y z)
    ((((S.bGt hu).tendstoGtAtTop_24 ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := inlCondEqSupportMonom_2 (mulMembership_8 A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, isIntIff⟩ := inlCondEqSupportMonom_2 (mulMembership_8 A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (isIntIff i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendstoGtLam_13 hac hc hu hξ hw hw' hρ) (S.tendstoGtLam_15 hac hc hw hw' hρ)
end IndepH
end APF.Ultralimits
end
end
/- P.M56830 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev TorH := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def SuccH (w w' : S.TorH) : Prop := (fun p => dist (w p) (w' p)) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.TorH}
private theorem tendstoGtLam_33 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.filterPrimes atTop := (TransIsLtOne.tendstoGtLam_2 S).comp R.tendstoFilterPrimes
private theorem filterPrimesEq_3 (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendstoGtLam_33))
private theorem tendstoGtDist_6 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ e p) : S.SuccH w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendstoGtLam_25 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.filterPrimes (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)
theorem SuccH.symm (h : S.SuccH w w') : S.SuccH w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem SuccH.trans (h : S.SuccH w w') (h' : S.SuccH w' w'') : S.SuccH w w'' :=
  tendstoGtDist_6 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem isLittleOZeroMono (h : ∀ᶠ p in R.filterPrimes, w p = w' p) : S.SuccH w w' :=
  tendstoGtDist_6 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem resGt {y} (h : S.InlH y x.1) : S.KillingSm x fun p => S.A.reduceFil p.2 (y p.1) :=
  ⟨y, h, isLittleOZeroMono (.of_forall fun _ => rfl)⟩
private theorem KillingSm.resGt_4 {y} (h : S.KillingSm x w) (hy : S.InlH y x.1) : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := TransIsLtOne.fEqFilter S (dist_self x.1 ▸ InlH.tendstoGtDist hy hy')
  refine SuccH.trans (tendstoGtDist_6 (close.comp_tendsto R.tendstoFilterPrimes) (.of_forall fun p => ?_)) e
  simpa using (AGG.distBd3 p.2).dist_le_mul (y p.1) (y' p.1)
theorem KillingSm.opTgt (h : S.KillingSm x w) (h' : S.KillingSm x w') : S.SuccH w w' :=
  (h.resGt_4 (S.inlCondRep x)).symm.trans (h'.resGt_4 (S.inlCondRep x))
theorem KillingSm.congr (h : S.KillingSm x w) (e : S.SuccH w w') : S.KillingSm x w' :=
  h.imp fun _ hy => ⟨hy.1, SuccH.trans hy.2 e⟩
private theorem rangeLeDet {y y' : S.A.M.F} {ρ : ℕ} (xEqZero : S.A.IsFinGenerated y) (closeA : S.A.IsFinGenerated y') (hy : BinFm.IntStep y ρ)
    (hy' : BinFm.IntStep y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.scalarIm P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have cellA := suppMonomialIff.2 hy
  have hHyEq_7 := suppMonomialIff.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one xEqZero closeA cellA hHyEq_7
  have part := (S.d.summGtLog2 one_pos xEqZero closeA cellA hHyEq_7).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (AGG.scalarNonneg ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have powLeAdd := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ArakDeg.primesLog, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.valNonneg4 (xEqZero.box closeA)]
theorem scalarColumnImageLeDist {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.filterPrimes, S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.reduceFil p.2 (APF.RMA.box (y p.1) (y' p.1))) (APF.RMA.box (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1))) ≤ 1 := by
  have top := R.hJA.mono_left R.hU
  have small := R.powBoundAux_58 (fun i P => S.A.scalarIm P (y i) (y' i))
    (.of_forall fun i P => AGG.scalarNonneg P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨xEqZero, closeA, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := rangeLeDet xEqZero closeA hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendstoFilterPrimes.eventually h, R.tendstoFilterPrimes.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ facBd
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact AGG.scalarNonneg _ _ _
    _ = 1 := by field_simp
private theorem filterAux_37 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.hJA.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, TransIsLtOne.oneBound_6 R] with i hi facBd one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right facBd pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem IntLog.exceptionalLeHt {y} (h : S.IntLog y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, filterAux_37 (TransIsLtOne.lamEqFilter S), filterAux_37 ((TransIsLtOne.lamEqFilter S).const_mul_left C),
    TransIsLtOne.oneBound_6 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem IntLog.filterLePow {y y'} (h : S.IntLog y) (h' : S.IntLog y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y i) (ρ i) ∧ BinFm.IntStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [filterAux_37 ((hρ.add hLamBd4).add (TransIsLtOne.filterEq_5 R 1)), h.exceptionalLeHt, h'.exceptionalLeHt] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (lab i).mono (by omega), (lab' i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩
theorem KillingSm.box (h : S.KillingSm x w) (h' : S.KillingSm z w') : S.KillingSm (APF.Ultralimits.MetricCone.box x z) fun p => (APF.RMA.box (w p) (w' p)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow hy.1 hy'.1
  refine ⟨_, (InlH.box hy hy').1, tendstoGtDist_6 ((filterPrimesEq_3 1).add (e.add e')) ?_⟩
  exact (scalarColumnImageLeDist hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (distBd _ _ _ _))
theorem KillingSm.smul (h : S.KillingSm x w) (t : ℝ≥0) : S.KillingSm (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := InlH.smul hy t
  refine ⟨y', hy', tendstoGtDist_6 ((filterPrimesEq_3 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (AGG.distBd3 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, AGG.resE] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (RMA.distE t _ _).le)
theorem KillingSm.valStrictBd (h : S.KillingSm x w) (g : ProjVarsAux) : S.KillingSm (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (InlH.valStrictBd hy g).1, e.congr_left fun p => ?_⟩
  rw [GsGeo.arLeftMat, AGG.res5]
  exact (((S.A.res p.2).isoAux2 (g p.1)).dist_eq _ _).symm
theorem polynomialEqEqZero : S.KillingSm 0 fun _ => 0 :=
  (resGt (x := 0) repEqZero_2).congr (isLittleOZeroMono (.of_forall fun p =>
    iffEqZeroDist.1 ((AGG.res3 p.2 0).trans valEqZero8)))
private theorem InlH.tendstoGtMatrix_30 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    RMA.cPair (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  obtain ⟨ρ, hρ⟩ := IntLog.filterLePow h.1 h'.1
  have low := (InlH.tendstoGtLim h h').comp R.tendstoFilterPrimes
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendstoGtLam_33 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (AGG.matBd4 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [scalarColumnImageLeDist hρ, R.tendstoFilterPrimes.eventually hρ, R.tendstoFilterPrimes.eventually (TransIsLtOne.oneBound_6 R)]
    with p hp ⟨xEqZero, closeA, hy, hy', _, range, _⟩ one
  have gp := (S.d.distLeIm one_pos xEqZero closeA (suppMonomialIff.2 hy) (suppMonomialIff.2 hy') p.2).2
  have small : ρ p.1 * S.A.scalarIm p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (AGG.scalarNonneg _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem InlH.tendstoGtRes_3 {y} (h : S.InlH y x.1) :
    Tendsto (fun p => RMA.radius (S.A.reduceFil p.2 (y p.1)) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  ((InlH.tendstoGtLam h).1.comp R.tendstoFilterPrimes).congr fun p => by rw [AGG.res3]; rfl
private theorem InlH.tendstoGtDist_14 {y y'} (h : S.InlH y x.1) (h' : S.InlH y' z.1) : Tendsto (fun p =>
    dist (S.A.reduceFil p.2 (y p.1)) (S.A.reduceFil p.2 (y' p.1)) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  have sq := (((h.tendstoGtRes_3.pow 2).add (h'.tendstoGtRes_3.pow 2)).sub
    ((h.tendstoGtMatrix_30 h').const_mul 2)).sqrt
  rw [MetricCone.powEqRk, MetricCone.powEqRk, ← MetricCone.distEqSm, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), intIoi]
  congr 1
  ring
theorem KillingSm.tendstoGtDist (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.filterPrimes (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendstoGtLam_25 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (InlH.tendstoGtDist_14 hy hy')
theorem KillingSm.tendstoGtLam (h : S.KillingSm x w) : Tendsto (fun p => RMA.radius (w p) / S.lam p.1) R.filterPrimes (𝓝 (idealEqLog x)) :=
  h.tendstoGtDist polynomialEqEqZero
theorem KillingSm.tendstoGtLim (h : S.KillingSm x w) (h' : S.KillingSm z w') :
    Tendsto (fun p => RMA.cPair (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes (𝓝 (matA x z)) := by
  rw [MetricCone.lowE]
  refine ((((h.tendstoGtLam.pow 2).add (h'.tendstoGtLam.pow 2)).sub ((h.tendstoGtDist h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [RMA.cPair]
  ring
theorem KillingSm.isomorphicA (h : S.KillingSm x w) (h' : S.KillingSm z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendstoGtDist h') (by simp))
end IndepH
end APF.Ultralimits
end
end
/- P.M94976 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem mat149 {w₁ w₂ v₁ v₂ : S.TorH} (h : S.SuccH w₁ w₂) (h' : S.SuccH v₁ v₂) :
    S.SuccH (fun p => (APF.RMA.box (w₁ p) (v₁ p))) fun p => (APF.RMA.box (w₂ p) (v₂ p)) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((RMA.distBd _ _ _ _).trans (le_abs_self _)))) (h.add h')
theorem rootFilterPrimesGt {Z : Unit → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(ResGeo.H fun ω => E p () ω - E' p () ω)) =o[R.filterPrimes] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendstoGtFilterPrimes h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.filterPrimes).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.lam3, h.1, h'.1] with p hζ hE hEImpl
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (singleSumEqSingleGt hE) (singleSumEqSingleGt hEImpl)).trans_eq ?_
  push_cast
  ring
variable {E : ∀ p : ℕ × Nat.Primes, σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)}
theorem tendstoGtMatrix_12 (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a b) :
    Tendsto (fun p => RMA.cPair (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.filterPrimes
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, ofApplyEqRange σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.hTendstoGtLam.comp R.tendstoFilterPrimes).const_mul _).congr' ?_
  filter_upwards [S.lam3, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.mvPolynomialIff p.1), mul_div_assoc, Function.comp_apply]
theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  (R.tendstoFilterPrimes.eventually (TransIsLtOne.lamBound_3 S)).mono fun _ h => one_pos.trans_le h
theorem filterPrimesLeLam (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.filterPrimes, RMA.radius (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * cardEqT σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendstoGtMatrix_12 hE a a).eventually_le_const (lt_add_one _), lamStrictBd (S := S)] with p hp pos
  rw [RMA.matEqPow, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)
theorem filterE2 {y : ℕ → S.A.M.F} (adm : S.IntLog y) (hE : ∀ᶠ p in R.filterPrimes, LocU fun ω α => E p α ω) {a}
    (opTgt : S.SuccH (fun p => S.A.reduceFil p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.InlH y x.1 := by
  obtain ⟨c, hc⟩ := filterPrimesLeLam (S := S) hE a
  obtain ⟨x, rep⟩ := adm.idealBd2 ⟨1 + c, by
    filter_upwards [primeLtOne (hc.and (opTgt.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← AGG.res3 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [primeLtOne ((S.lam3.and hE).and
    ((hc.and (opTgt.def (show 0 < ε / 3 by positivity))).and (lamStrictBd (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := distLePow_20 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := distBound_109 (S.A.reduceFil P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [L2F.dist58 (AGG.resEq_20 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
end
/- P.M42804 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA IsBigAsymptotics
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
variable {σ τ : Type} [Fintype σ] [Fintype τ]
theorem bothLamGt [DecidableEq σ] {Z : σ → smVarieties} {E E'} (h : R.FilterPrimesPrimes Z E) (h' : R.FilterPrimesPrimes Z E') (a) :
    S.SuccH (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have both := S.lam3.and (h.1.and h'.1)
  induction a using Pi.single_induction with
  | zero =>
    exact isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2.1).trans (valEqZero87 hp.1 hp.2.2).symm)
  | add a b ha hb =>
    exact ((isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2.1)).trans (mat149 ha hb)).trans
      (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2.2).symm))
  | single q t =>
    exact ((isLittleOZeroMono (both.mono fun p hp => single23 hp.1 hp.2.1 q t)).trans
      (rootFilterPrimesGt (h.comp (only q.1)) (h'.comp (only q.1)) _)).trans
      (isLittleOZeroMono (both.mono fun p hp => (single23 hp.1 hp.2.2 q t).symm))
private theorem polynomialEqEqRes [DecidableEq σ] {Z : σ → smVarieties} {E} (hE : R.FilterPrimesPrimes Z E) {x : S.X} {a}
    (h : S.KillingSm x fun p => S.ζ p (E p) a) (g : ProjVarsAux) :
    S.KillingSm (g • x) fun p => S.ζ p (fun α => moveVar (g p.1) (E p α)) a :=
  (h.valStrictBd g).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp => hp.1.zMod_5 _ a (g p.1) hp.2))
theorem singleGt_2 {Z : smVarieties} {z} (h : R.MesUnif Z z) (j : Fin R.n) : ∃ x : S.X, S.D x ≤ (j + 1) * S.κ * R.logLeRk2 z ∧
    ∀ E, R.FilterPrimesPrimes (fun _ : Unit => Z) E → S.KillingSm x fun p => S.ζ p (E p) (Pi.single ((), j) 1) := by
  obtain ⟨L, y, E₀, hL, adm, height, hat, opTgt⟩ := S.lift z (h.2.1 ()) j
  obtain ⟨x, rep⟩ := filterE2 adm hat.1 opTgt
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal hL.1 h.1 (UFTopUnif.LocMeasureCond_2.monoNonneg hL h)
  refine ⟨g • x, (S.antisymmInvSmulSmulEq g x).trans_le ((S.csInfLeInlCondLe rep).trans height), fun E hE => ?_⟩
  exact (S.polynomialEqEqRes hat ⟨y, rep, opTgt⟩ g).congr (S.bothLamGt ((hat.smul hL.1 g).fEqIsBigO hg) hE _)
private theorem overEq [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.MesUnif (Z α) (z α)) {E} (hE : R.FilterPrimesPrimes Z E) (a : σ × Fin R.n → ℝ≥0) :
    ∃ x : S.X, S.D x ≤ ∑ q, a q * ((q.2 + 1) * S.κ * R.logLeRk2 (z q.1)) ∧ S.KillingSm x fun p => S.ζ p (E p) a := by
  have both := S.lam3.and hE.1
  induction a using Pi.single_induction with
  | zero =>
    refine ⟨0, ?_, polynomialEqEqZero.congr (isLittleOZeroMono (both.mono fun p hp => (valEqZero87 hp.1 hp.2).symm))⟩
    simpa using (S.natAbsEqMul2 0 0).le
  | add a b ha hb =>
    obtain ⟨x, hx, submatAux⟩ := ha
    obtain ⟨y, hy, ry⟩ := hb
    refine ⟨(APF.Ultralimits.MetricCone.box x y), (S.addBound_47 x y).trans ((add_le_add hx hy).trans_eq ?_),
      (submatAux.box ry).congr (isLittleOZeroMono (both.mono fun p hp => (hp.1.add _ a b hp.2).symm))⟩
    simp only [Pi.add_apply, NNReal.coe_add, add_mul (a _ : ℝ), Finset.sum_add_distrib]
  | single q t =>
    obtain ⟨x, hx, submatAux⟩ := S.singleGt_2 (h q.1) q.2
    refine ⟨t • x, ?_, ((submatAux _ (hE.comp (only q.1))).smul t).congr (isLittleOZeroMono (both.mono fun p hp => ?_))⟩
    · rw [S.natAbsEqMul2, Finset.sum_eq_single q (fun r _ hr => by simp [hr]) (by simp), Pi.single_eq_same]
      exact mul_le_mul_of_nonneg_left hx t.coe_nonneg
    · rw [← single23 hp.1 hp.2 q 1, ← hp.1.smul _ t _ hp.2, ← Pi.single_smul, smul_eq_mul, mul_one]
omit [Fintype σ] in
private theorem locAux_43 {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (α : σ) (i : ℕ) : Loc (Z α i) :=
  (h α).choose_spec.1 () i
theorem overEqUnfoldGt [DecidableEq σ] {Z : σ → smVarieties} (h : ∀ α, ∃ z, R.MesUnif (Z α) z) {E} (hE : R.FilterPrimesPrimes Z E) (a) :
    S.KillingSm (S.K Z a) fun p => S.ζ p (E p) a := by
  obtain ⟨x, -, hx⟩ := S.overEq (fun α => (h α).choose_spec) hE a
  unfold K
  split_ifs with good
  · obtain ⟨E', hEImpl, red⟩ := good.2.choose_spec
    exact red.congr (S.bothLamGt (subsingletonElimAux_3 _ _ hEImpl) hE a)
  · exact absurd ⟨locAux_43 h, x, E, subsingletonElimAux_3 _ _ hE, hx⟩ good
private theorem aEqZero_7 {Z : σ → smVarieties} (hi : ¬ R.MeasureUniformOnCond_2 Z) (a) : S.K Z a = 0 :=
  dite_eq_right fun ⟨l, _, _, hE, _⟩ => hi (@UFTopUnif.FilterPrimesPrimes.primesIffFEq _ _ _ (_) _ _ hE l)
theorem combEq_2 [DecidableEq σ] (Z : σ → smVarieties) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) :
    ∃ c : CombAddEqMatrixCombData S.X (σ × Fin R.n) (cardEqT σ R.n S.κ), c.comb = S.K Z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have both := S.lam3.and hE.1
  have red := S.overEqUnfoldGt h hE
  refine ⟨⟨S.K Z, fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, rfl⟩
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.add _ a b hp.2))).isomorphicA
      ((red a).box (red b))
  · exact ((red _).congr (isLittleOZeroMono (both.mono fun p hp => hp.1.smul _ t a hp.2))).isomorphicA ((red a).smul t)
  · exact tendsto_nhds_unique ((red a).tendstoGtLim (red b)) (tendstoGtMatrix_12 hE.1 a b)
theorem locLamGt (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0) (h : ∀ α, ∃ z, R.MesUnif (Z α) z)
    (hi : R.MeasureUniformOnCond_2 Z) (ha : ∀ p, p.1 ∉ Set.range e → a p = 0) :
    S.K Z a = S.K (Z ∘ e) fun p => a (e p.1, p.2) := by
  classical
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  exact ((S.overEqUnfoldGt h hE a).congr (isLittleOZeroMono ((S.lam3.and hE.1).mono fun p hp =>
    hp.1.sub _ e a hp.2 ha))).isomorphicA (S.overEqUnfoldGt (fun β => h (e β)) (hE.comp e) _)
theorem impSmulGt (Z : σ → smVarieties) (g : ProjVarsAux) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) :
    g • S.K Z a = S.K (fun α => g • Z α) a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (g • Z α) z := fun α => (h α).imp fun z hz => UFTopUnif.LocMeasureCond_2.smul hz g
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.polynomialEqEqRes hE (S.overEqUnfoldGt h hE a) g).isomorphicA (S.overEqUnfoldGt h' (hE.smul (locAux_43 h) g) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 (locAux_43 h') (locAux_43 h) (UFTopUnif.zeroGtCongrGt (locAux_43 h) g))]
    have zero : S.filterAux_13 g 0 = 0 := by simpa only [RMA.zero_smul'] using S.filterEq_7 g 0 0
    exact Subtype.ext zero
theorem impLocEq (Z Z' : σ → smVarieties) (a) (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (l : ∀ α i, Loc (Z' α i))
    (e : ∀ α, R.RealCond_2 (Z α) (Z' α)) : S.K Z a = S.K Z' a := by
  classical
  have h' : ∀ α, ∃ z, R.MesUnif (Z' α) z := fun α => (h α).imp fun z hz =>
    UFTopUnif.LocMeasureCond_2.monoValueNonneg_2 hz (fun _ => l α) (UFTopUnif.monoValueNonneg_3 hz.1 (fun _ => l α) fun _ => e α)
  by_cases hi : R.MeasureUniformOnCond_2 Z
  · obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
    exact (S.overEqUnfoldGt h hE a).isomorphicA (S.overEqUnfoldGt h' (hE.fEqIsBigO e) a)
  · rw [S.aEqZero_7 hi, S.aEqZero_7 fun hi' => hi
      (hi'.monoValueNonneg_2 l (locAux_43 h) (UFTopUnif.monoValueNonneg_3 (locAux_43 h) l e).symm)]
theorem updateEq_2 [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) (a) (hNeA : α ≠ γ)
    (h : ∀ α, ∃ z, R.MesUnif (Z α) z) (hi : R.MeasureUniformOnCond_2 Z) (hβ : R.FilterExp2 β) (bothAux_3 : R.FilterExp2 χ)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z)
    (hl : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) :
    S.K (Function.update Z α (β • Z α + χ • Z γ)) a = S.K Z a := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow (locAux_43 h) hi
  have h' : ∀ δ, ∃ z, R.MesUnif (Function.update Z α (β • Z α + χ • Z γ) δ) z := fun δ => by
    by_cases hδ : δ = α
    · rwa [hδ, Function.update_self]
    · rw [Function.update_of_ne hδ]
      exact h δ
  refine ((S.overEqUnfoldGt h' (hE.mvPDvdEval hNeA hβ h0) a).congr (isLittleOZeroMono ?_)).isomorphicA (S.overEqUnfoldGt h hE a)
  filter_upwards [S.lam3, hE.1, IdxDiscrete.filterPrimesIsUnit hβ h0] with p hζ hu unit using hζ.mvPDvdEval _ a α γ _ _ hNeA unit hu hl
theorem mulBoundAux_50 (Z : smVarieties) (z) (a : Fin R.n → ℝ≥0) (h : R.MesUnif Z z) :
    S.D (S.K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n S.κ a * R.logLeRk2 z := by
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow h.1 (UFTopUnif.LocMeasureCond_2.cardCompTendsto h)
  obtain ⟨x, hx, red⟩ := S.overEq (z := fun _ => z) (fun _ => h) hE fun p => a p.2
  rw [(S.overEqUnfoldGt (fun _ => ⟨z, h⟩) hE _).isomorphicA red]
  refine hx.trans_eq ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, eNNRealLeMetric, Finset.sum_mul, mul_assoc]
end IndepH
end APF.Ultralimits
end
end
/- P.M45997 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev valLePow3 : LimitGeometry R where
  X := S.X
  isoWithEq g x y := Subtype.ext (S.filterEq_18 g x.1 y.1)
  projectiveVarieties_8 g t x := Subtype.ext (S.filterEq_7 g t x.1)
  mat11 g x y := S.matrixEq_389 g x.1 y.1
  D := S.D
  valNonneg4 := S.valNonneg4
  natAbsEqMul2 := S.natAbsEqMul2
  antisymmInvSmulSmulEq := S.antisymmInvSmulSmulEq
  lowerSemicontinuousAux := S.lowerSemicontinuousAux
  bdd := S.isBddGtFm
  clip := S.inlLeDist
  hClipMemBdd a x := S.filterMemLam a x.1 x.2
  repLeastLe := S.repLeastLe
  shortLipschitzWithLe := S.shortLipschitzWithLe
  tendstoGtAtTop_11 := S.tendstoGtAtTop_11
  bdd_smul _ t _ h := lam5.smul h t
  κ := S.κ
  hValuePos_7 := S.hValuePos_7
  K := S.K
  combEq_2 := S.combEq_2
  locLamGt := S.locLamGt
  impSmulGt := S.impSmulGt
  impLocEq := S.impLocEq
  updateEq_2 := S.updateEq_2
  mulBoundAux_50 := S.mulBoundAux_50
  B 𝔭 := (S.surjIffVal 𝔭).B
  ν 𝔭 := (S.surjIffVal 𝔭).ν
  limTop 𝔭 := (S.surjIffVal 𝔭).limTop
  subgroupEquiv_5 _ g x h := (S.bGt h).subgroupEquiv_5 g x
  hDistBound _ x y h := (S.bGt h).hDistBound x y
  hDistEq_3 _ x h := (S.bGt h).hDistEq_3 x
  distZero _ x h := (S.bGt h).distZero x
  valueEqZero_54 _ x h := (S.bGt h).valueEqZero_54 x
  natAbsEqMul _ t x p h := (S.bGt h).natAbsEqMul t x p
  subgroupEquiv_6 _ g x p h := (S.bGt h).subgroupEquiv_6 g x p
  subLeDist_3 _ x y p q h := (S.bGt h).subLeDist_3 x y p q
  matrixBound_9 _ x z h := (S.bGt h).matrixBound_9 x z
  hDistBound_4 _ x p h := (S.bGt h).hDistBound_4 x p
  col := S.depthBound_5
  distLeE := S.distLeE
end IndepH
end APF.Ultralimits
end
end
/- P.M31496 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
abbrev sa3 : Type := ℕ → S.A.M.Sub Unit
theorem subGt : ∃ (N : Type) (_ : CRL N), Nonempty (CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) N) :=
  CRL.subGt R.U _ 1 fun _ => S.A.mass.le
def SubGtCarrier : Type := S.subGt.choose
instance : CRL S.SubGtCarrier := S.subGt.choose_spec.choose
def hyperfilterNeMul : CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some
abbrev idlInc : LatticeHom S.sa3 S.SubGtCarrier := S.hyperfilterNeMul.cls
theorem idealInc (T T' : S.sa3) : S.idlInc (T ⊔ T') = S.idlInc T ⊔ S.idlInc T' := S.idlInc.map_sup' _ _
theorem idealInc2 (T T' : S.sa3) : S.idlInc (T ⊓ T') = S.idlInc T ⊓ S.idlInc T' := S.idlInc.map_inf' _ _
def matAckMem (T : S.SubGtCarrier) : S.sa3 := (S.hyperfilterNeMul.surj T).choose
theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idlInc (S.matAckMem T) = T := (S.hyperfilterNeMul.surj T).choose_spec
def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i
def supId (x : S.X) : L2F S.SubGtCarrier := S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem (S.rep x))
structure mat24 (T : S.sa3) : Prop where
  word : ∀ i, S.A.StepGen (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)
def lamAbs (T : S.sa3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2F.ofLatEl (T i)).shift (-(⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ))
open Classical in
def isAlgIsRing (T : S.sa3) : S.X := if h : ∃ x : S.X, S.InlH (S.lamAbs T) x.1 then h.choose else 0
def rHEqSupp (T : S.sa3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)
abbrev P₀ (R : UFTopUnif) : valSr := .inf (u₀ R)
def indepCond (x z : S.X) : ℝ := S.valLePow3.limTop (P₀ R) x (S.valLePow3.ν (P₀ R) z)
def matrixPowerSeries (z : S.X) (T : S.sa3) : ℝ := S.rHEqSupp T + S.indepCond (S.isAlgIsRing T) z
def valPrimes (z : S.X) (T : S.sa3) : Prop := S.mat24 T ∧ S.matrixPowerSeries z T = 0
def withZeroMultiplicative (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)
def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subA (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal
def lengthA (u : ℕ → ℕ) (g : ℝ) (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)
abbrev arithmeticActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit
structure SubalgebraMatrixTendstoLamData (T : S.sa3) (V : S.arithmeticActionSubring) : Prop where
  tm : S.mat24 T
  opTgt : Tendsto (fun p : ℕ × Nat.Primes => RLat.rkDist (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)
end IndepH
def StepCond_4 {L : Type*} [CRL L] (y y' : L2F L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a
end APF.Ultralimits
end
end
/- P.M59742 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LimitGeometry ProbabilityTheoryMeasurableIdTheory
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ]
theorem powLeCard_7 {Z : σ → smVarieties} (h : FamA R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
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
theorem distLePow_34 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) (hz : ∀ α, TowerConstsAux R 𝔖 (z α))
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
theorem distLeCard_30 {𝔭 : valSr} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ
theorem distLeCard_21 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    (hz : ∀ α, TowerConstsAux R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise C A) z)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.z2A)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K C (elimAux_19 o fun α => k α))) ≤
      Fintype.card σ * e := by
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
theorem powBoundAux_263 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have valueNeZero_6 : 0 < θ := by positivity
  have hEMem2 : θ ≤ 1 := min_le_left _ _
  have hPowEqLeDivIff_2 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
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
/- P.M26283 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem existsRealZMODCondPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → smVarieties, (∀ α, R.RealZMODCond (Q α) (Z α) (Z₃ α) ∧ R.RealZMODCond (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise Z₃ Z) z ∧ R.LocMeasureCond_2 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ILeSqLe.locSubsetPiecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨mvPolyBound α, ILeSqLe.realZMODCondV (ILeSqLe.realZMODCond (hc α)) (mvPolyBound α)⟩,
    fun s => ⟨hZImpl s s.subset_univ, hZNotMemLattice s s.subset_univ⟩⟩
end UFTopUnif
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
theorem realZMODCondLeMul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → smVarieties}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH 𝔖 P → (∀ α, TowerConstsAux R 𝔖 (z α)) → R.LocMeasureCond_2 Z z →
      R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (elimAux_19 o fun α => k α))) ≤
        ε * r := by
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
